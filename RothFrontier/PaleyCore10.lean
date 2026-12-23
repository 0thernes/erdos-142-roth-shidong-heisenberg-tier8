/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Pillar 7 Support Core (`PaleyCore10.lean`):
Zero-Mathlib depth-10 `BoolTree` (`p ≤ 1024`) + greedy independent-set peeling
clique engine (`peelIndep` / `hasCliquePeel`) for exact Paley–Sárközy clique
number closures strictly past `p = 541` through `p = 701`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

namespace RothFrontier.PaleyCore10

def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsQR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsQNR (p r : Nat) : Prop :=
  r % p ≠ 0 ∧ ¬ ∃ x : Nat, x < p ∧ (x * x) % p = r % p

def IsModSet (p : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ a ∈ A, a < p

def IsSqDiffFree (p : Nat) (A : List Nat) : Prop :=
  IsModSet p A ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ¬ IsQR p ((a + p - b) % p)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {l1 l2 : List α}, l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length := by
  intro l1; induction l1 with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l2 hnd hsub
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

private theorem nodup_map_of_injOn {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
  intro l; induction l with
  | nil => intro _ _; simp
  | cons a t ih =>
    intro hnd hinj
    rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy ▸ hy)

private theorem ne_of_mem_erase_nodup {α : Type} [DecidableEq α] :
    ∀ {l : List α} {x b : α}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l; induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem; rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; rw [List.erase_cons_head] at hmem; intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

private theorem prime_dvd_mul {p a b : Nat} (hp : IsPrimeNat p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hcop : Nat.Coprime p a := by
      unfold Nat.Coprime
      rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
      · exact h1
      · exfalso; exact ha (hp' ▸ Nat.gcd_dvd_right p a)
    exact hcop.dvd_of_dvd_mul_left h

private theorem prime_mul_mod_eq_zero {p a b : Nat} (hp : IsPrimeNat p)
    (h : (a * b) % p = 0) : a % p = 0 ∨ b % p = 0 := by
  rcases prime_dvd_mul hp (Nat.dvd_of_mod_eq_zero h) with h1 | h2
  · exact Or.inl (Nat.mod_eq_zero_of_dvd h1)
  · exact Or.inr (Nat.mod_eq_zero_of_dvd h2)

private theorem mod_add_cancel_right {p x y z : Nat} (hp : 0 < p) (hx : x < p) (hy : y < p)
    (h : (x + z) % p = (y + z) % p) : x = y := by
  have h1 : (x + z % p) % p = (y + z % p) % p := by
    calc (x + z % p) % p = (x % p + (z % p) % p) % p := Nat.add_mod x (z % p) p
      _ = (x % p + z % p) % p := by rw [Nat.mod_mod]
      _ = (x + z) % p := (Nat.add_mod x z p).symm
      _ = (y + z) % p := h
      _ = (y % p + z % p) % p := Nat.add_mod y z p
      _ = (y % p + (z % p) % p) % p := by rw [Nat.mod_mod]
      _ = (y + z % p) % p := (Nat.add_mod y (z % p) p).symm
  have hz : z % p < p := Nat.mod_lt z hp
  by_cases c1 : x + z % p < p <;> by_cases c2 : y + z % p < p
  · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2 : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt c1, h2] at h1; omega
  · have h2 : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2, Nat.mod_eq_of_lt c2] at h1; omega
  · have h2a : (x + z % p) % p = x + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h2b : (y + z % p) % p = y + z % p - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2a, h2b] at h1; omega

private theorem prime_mul_cancel_left {p a b c : Nat} (hp : IsPrimeNat p)
    (ha : a % p ≠ 0) (hb : b < p) (hc : c < p) (h : (a * b) % p = (a * c) % p) : b = c := by
  have haux : ∀ x y : Nat, x < p → y < p → y ≤ x → (a * x) % p = (a * y) % p → x = y := by
    intro x y hx hy hle heq
    have hsub : (a * (x - y)) % p = 0 := by
      have hmul : a * (x - y) + a * y = a * x := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      have h1 : (a * (x - y) + a * y) % p = (a * y) % p := by rw [hmul, heq]
      have h2 : (((a * (x - y)) % p) + a * y) % p = (0 + a * y) % p := by
        rw [Nat.add_mod ((a * (x - y)) % p), Nat.mod_mod, ← Nat.add_mod, h1, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega)
        (Nat.mod_lt _ (by have := hp.1; omega)) (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hsub with h0 | hxy
    · exact False.elim (ha h0)
    · rw [Nat.mod_eq_of_lt (by omega)] at hxy; omega
  rcases Nat.le_total b c with hbc | hcb
  · exact (haux c b hc hb hbc h.symm).symm
  · exact haux b c hb hc hcb h

private theorem prime_exists_inv {p a : Nat} (hp : IsPrimeNat p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  let M := (List.range p).map (fun b => (a * b) % p)
  have hMnd : M.Nodup := nodup_map_of_injOn List.nodup_range (fun x hx y hy hxy =>
    prime_mul_cancel_left hp ha (List.mem_range.mp hx) (List.mem_range.mp hy) hxy)
  by_cases h1 : 1 ∈ M
  · rcases List.mem_map.mp h1 with ⟨b, hb, hfb⟩; exact ⟨b, List.mem_range.mp hb, hfb⟩
  · exfalso
    have hsub : ∀ x ∈ M, x ∈ (List.range p).erase 1 := fun x hx => by
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ (by have := hp.1; omega)))
    have hle := nodup_length_le_of_subset hMnd hsub
    have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by have := hp.1; omega)
    rw [List.length_map, List.length_range, List.length_erase_of_mem h1mem, List.length_range] at hle
    have := hp.1; omega

private theorem sq_mod_eq_iff {p x y : Nat} (hp : IsPrimeNat p) (hx : x < p) (hy : y < p)
    (h : (x * x) % p = (y * y) % p) : x = y ∨ x + y = p := by
  have haux : ∀ a b : Nat, a < p → b < p → b ≤ a → (a * a) % p = (b * b) % p → a = b ∨ a + b = p := by
    intro a b ha hb hba heq
    have hdiff : ((a - b) * (a + b)) % p = 0 := by
      have hid : (a - b) * (a + b) + b * b = a * a := by
        have h1 : (a - b) * a + b * a = a * a := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have h2 : (a - b) * b + b * b = a * b := by rw [← Nat.add_mul, Nat.sub_add_cancel hba]
        have hcomm : a * b = b * a := Nat.mul_comm a b
        rw [Nat.mul_add]; omega
      have h2 : (((a - b) * (a + b)) % p + b * b) % p = (0 + b * b) % p := by
        rw [Nat.add_mod ((a - b) * (a + b) % p), Nat.mod_mod, ← Nat.add_mod, hid, heq, Nat.zero_add]
      exact mod_add_cancel_right (by have := hp.1; omega)
        (Nat.mod_lt _ (by have := hp.1; omega)) (by have := hp.1; omega) h2
    rcases prime_mul_mod_eq_zero hp hdiff with h1 | h2
    · left; rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
    · by_cases hab0 : a + b = 0
      · left; omega
      · right
        by_cases hlt : a + b < p
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [Nat.mod_eq_sub_mod (show p ≤ a + b by omega), Nat.mod_eq_of_lt (by omega)] at h2; omega
  rcases Nat.le_total x y with hxy | hyx
  · rcases haux y x hy hx hxy h.symm with h1 | h2
    · exact Or.inl h1.symm
    · exact Or.inr (by omega)
  · exact haux x y hx hy hyx h

private def qrList (p : Nat) : List Nat :=
  (List.range ((p - 1) / 2)).map (fun k => ((k + 1) * (k + 1)) % p)

private theorem qrList_nodup {p : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) : (qrList p).Nodup := by
  unfold qrList
  refine nodup_map_of_injOn List.nodup_range (fun k1 hk1 k2 hk2 heq => ?_)
  have h1 := List.mem_range.mp hk1; have h2 := List.mem_range.mp hk2
  rcases sq_mod_eq_iff hp (by omega) (by omega) heq with h | h <;> omega

private theorem mem_qrList_iff {p r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hr : r < p) :
    r ∈ qrList p ↔ IsQR p r := by
  constructor
  · intro hmem; unfold qrList at hmem; rcases List.mem_map.mp hmem with ⟨k, hk, rfl⟩
    have hlt := List.mem_range.mp hk
    refine ⟨?_, k + 1, by omega, by rw [Nat.mod_mod]⟩
    intro h0; rw [Nat.mod_mod] at h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h <;> (rw [Nat.mod_eq_of_lt (by omega)] at h; omega)
  · rintro ⟨hr0, x, hxp, hxsq⟩
    rw [Nat.mod_eq_of_lt hr] at hr0 hxsq
    have hx0 : x ≠ 0 := by intro h; subst h; simp at hxsq; omega
    unfold qrList
    by_cases hhalf : x ≤ (p - 1) / 2
    · exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by rw [show x - 1 + 1 = x by omega, hxsq]⟩
    · have hmir : (p - x) * (p - x) % p = (x * x) % p := by
        have hsum : (p - x) * (p - x) + 2 * x * p = p * p + x * x := by
          have h1 : (p - x) * p + x * p = p * p := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h2 : (p - x) * x + x * x = p * x := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          have h3 : (p - x) * (p - x) + (p - x) * x = (p - x) * p := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
          have hcomm : p * x = x * p := Nat.mul_comm p x
          have h2x : 2 * x * p = x * p + x * p := by rw [Nat.two_mul, Nat.add_mul]
          omega
        have hL : ((p - x) * (p - x) + 2 * x * p) % p = ((p - x) * (p - x)) % p := Nat.add_mul_mod_self_right ..
        have hR : (p * p + x * x) % p = (x * x) % p := by rw [Nat.add_comm, Nat.add_mul_mod_self_right]
        rw [← hL, hsum, hR]
      exact List.mem_map.mpr ⟨p - x - 1, List.mem_range.mpr (by omega), by rw [show p - x - 1 + 1 = p - x by omega, hmir, hxsq]⟩

private theorem qr_mul_qr_is_qr {p a b : Nat} (hp : IsPrimeNat p)
    (ha : IsQR p a) (hb : IsQR p b) : IsQR p ((a * b) % p) := by
  rcases ha with ⟨ha0, x, _, hx⟩; rcases hb with ⟨hb0, y, _, hy⟩
  refine ⟨?_, (x * y) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  · rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact ha0 h
    · exact hb0 h
  · rw [Nat.mod_mod]
    calc ((x * y) % p * ((x * y) % p)) % p = (x * y * (x * y)) % p := by
            rw [Nat.mul_mod ((x * y) % p), Nat.mod_mod, ← Nat.mul_mod]
      _ = ((x * x) * (y * y)) % p := by congr 1; grind
      _ = ((x * x) % p * ((y * y) % p)) % p := Nat.mul_mod _ _ p
      _ = (a % p * (b % p)) % p := by rw [hx, hy]
      _ = (a * b) % p := (Nat.mul_mod a b p).symm

private theorem qnr_mul_qr_is_qnr {p g r : Nat} (hp : IsPrimeNat p)
    (hg : IsQNR p g) (hr : IsQR p r) : IsQNR p ((g * r) % p) := by
  rcases hr with ⟨hr0, x, _, hxsq⟩
  have hx0 : x % p ≠ 0 := by
    intro h0
    have hz : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  have hgr0 : ((g * r) % p) % p ≠ 0 := by
    rw [Nat.mod_mod]; intro h0
    rcases prime_mul_mod_eq_zero hp h0 with h | h
    · exact hg.1 h
    · exact hr0 h
  refine ⟨hgr0, fun ⟨y, _, hysq⟩ => ?_⟩
  rw [Nat.mod_mod] at hysq
  obtain ⟨xi, _, hinv⟩ := prime_exists_inv hp hx0
  apply hg.2; refine ⟨(y * xi) % p, Nat.mod_lt _ (by have := hp.1; omega), ?_⟩
  have h1 : (((y * xi) % p) * ((y * xi) % p)) % p = ((y * y) % p * ((xi * xi) % p)) % p := by
    rw [Nat.mul_mod ((y * xi) % p), Nat.mod_mod, ← Nat.mul_mod,
        show y * xi * (y * xi) = y * y * (xi * xi) by grind, Nat.mul_mod]
  rw [h1, hysq]
  have h2 : ((g * r) % p * ((xi * xi) % p)) % p = (g % p * (((x * xi) % p) * ((x * xi) % p) % p)) % p := by
    have hA : ((g * r) % p * ((xi * xi) % p)) % p = (g * (x * x) * (xi * xi)) % p := by
      calc ((g * r) % p * ((xi * xi) % p)) % p
          = (g % p * (r % p) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g r]
        _ = (g % p * ((x * x) % p) % p * ((xi * xi) % p)) % p := by rw [hxsq]
        _ = ((g * (x * x)) % p * ((xi * xi) % p)) % p := by rw [← Nat.mul_mod g (x * x)]
        _ = (g * (x * x) * (xi * xi)) % p := by rw [← Nat.mul_mod]
    rw [hA, show g * (x * x) * (xi * xi) = g * ((x * xi) * (x * xi)) by grind,
        Nat.mul_mod g ((x * xi) * (x * xi)), Nat.mul_mod (x * xi) (x * xi)]
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.1; omega)
  rw [h2, hinv]
  simp [hp1]

private theorem qnr_mul_qnr_is_qr {p g r : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hg : IsQNR p g) (hr : IsQNR p r) : IsQR p ((g * r) % p) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  have hrlt : r % p < p := Nat.mod_lt r hp_pos
  let Q := qrList p
  let gQ := Q.map (fun x => (g * x) % p)
  have hQnd : Q.Nodup := qrList_nodup hp hodd
  have hQlt : ∀ x ∈ Q, x < p := fun x hx => by
    unfold Q qrList at hx; rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos
  have hgQnd : gQ.Nodup := nodup_map_of_injOn hQnd (fun x hx y hy hxy =>
    prime_mul_cancel_left hp hg.1 (hQlt x hx) (hQlt y hy) hxy)
  have hdisj : ∀ x ∈ Q, x ∉ gQ := fun x hx hxg => by
    rcases List.mem_map.mp hxg with ⟨q, hq, hxq⟩
    exact (hxq ▸ qnr_mul_qr_is_qnr hp hg ((mem_qrList_iff hp hodd (hQlt q hq)).mp hq)).2
      ((mem_qrList_iff hp hodd (hQlt x hx)).mp hx).2
  have hnd_all : (Q ++ gQ).Nodup := List.nodup_append.mpr ⟨hQnd, hgQnd, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  have hlen_all : (Q ++ gQ).length = p - 1 := by
    rw [List.length_append, List.length_map]; unfold Q qrList; rw [List.length_map, List.length_range]; omega
  have hr_mem : r % p ∈ Q ++ gQ := by
    by_cases hm : r % p ∈ Q ++ gQ
    · exact hm
    · exfalso
      let nz := (List.range (p - 1)).map (fun k => k + 1)
      have hsub : ∀ x ∈ Q ++ gQ, x ∈ nz.erase (r % p) := fun x hx => by
        have hne : x ≠ r % p := fun h => hm (h ▸ hx)
        refine (List.mem_erase_of_ne hne).mpr ?_
        have hxpos : 0 < x ∧ x < p := by
          rcases List.mem_append.mp hx with hq | hgq
          · have hqr := (mem_qrList_iff hp hodd (hQlt x hq)).mp hq
            have hxlt := hQlt x hq
            have hne0 := hqr.1
            rw [Nat.mod_eq_of_lt hxlt] at hne0
            omega
          · rcases List.mem_map.mp hgq with ⟨q, hq, rfl⟩
            have hqnr := qnr_mul_qr_is_qnr hp hg ((mem_qrList_iff hp hodd (hQlt q hq)).mp hq)
            have hxlt := Nat.mod_lt (g * q) hp_pos
            have hne0 := hqnr.1
            rw [Nat.mod_eq_of_lt hxlt] at hne0
            omega
        exact List.mem_map.mpr ⟨x - 1, List.mem_range.mpr (by omega), by omega⟩
      have hle := nodup_length_le_of_subset hnd_all hsub
      have hrnz : r % p ∈ nz := List.mem_map.mpr ⟨r % p - 1, List.mem_range.mpr (by have := hr.1; omega), by have := hr.1; omega⟩
      rw [hlen_all, List.length_erase_of_mem hrnz] at hle
      simp only [nz, List.length_map, List.length_range] at hle
      have := hp.1; omega
  rcases List.mem_append.mp hr_mem with hq | hgq
  · exfalso
    obtain ⟨_, x, hxp, hxsq⟩ := (mem_qrList_iff hp hodd hrlt).mp hq
    rw [Nat.mod_mod] at hxsq
    exact hr.2 ⟨x, hxp, hxsq⟩
  · rcases List.mem_map.mp hgq with ⟨q, hq, hqeq⟩
    have hqr_q : IsQR p q := (mem_qrList_iff hp hodd (hQlt q hq)).mp hq
    have hgr_eq : (g * r) % p = ((g * g) % p * q) % p := by
      calc (g * r) % p = (g % p * (r % p)) % p := Nat.mul_mod g r p
        _ = (g % p * ((g * q) % p)) % p := by rw [← hqeq]
        _ = (g * (g * q)) % p := (Nat.mul_mod g (g * q) p).symm
        _ = ((g * g) * q) % p := by rw [Nat.mul_assoc]
        _ = ((g * g) % p * (q % p)) % p := Nat.mul_mod (g * g) q p
        _ = (((g * g) % p) % p * (q % p)) % p := by rw [Nat.mod_mod]
        _ = ((g * g) % p * q) % p := (Nat.mul_mod ((g * g) % p) q p).symm
    rw [hgr_eq]
    have hgg : IsQR p ((g * g) % p) := by
      refine ⟨?_, g % p, Nat.mod_lt _ hp_pos, ?_⟩
      · rw [Nat.mod_mod]; intro h0; rcases prime_mul_mod_eq_zero hp h0 with h | h <;> exact hg.1 h
      · rw [Nat.mod_mod, Nat.mul_mod (g % p), Nat.mod_mod, ← Nat.mul_mod]
    exact qr_mul_qr_is_qr hp hgg hqr_q

private theorem inv_qnr_is_qnr {p d di : Nat} (hp : IsPrimeNat p)
    (hd : IsQNR p d) (hinv : (d * di) % p = 1) : IsQNR p di := by
  have hdi0 : di % p ≠ 0 := by
    intro h0; have : (d * di) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
    omega
  refine ⟨hdi0, fun hsq => ?_⟩
  have hq := qnr_mul_qr_is_qnr hp hd ⟨hdi0, hsq⟩
  rw [hinv] at hq
  exact hq.2 ⟨1, by have := hp.1; omega, by simp⟩

/-- Fast primality checker `isPrimeBool p`. -/
def isPrimeBool (p : Nat) : Bool :=
  decide (2 ≤ p) &&
  (List.range (p - 2)).all (fun i => p % (i + 2) != 0)

theorem isPrimeNat_of_bool {p : Nat} (h : isPrimeBool p = true) : IsPrimeNat p := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun d hdvd => ?_⟩
  have hd_pos : 0 < d := by rcases hdvd with ⟨k, hk⟩; cases d with | zero => simp at hk; omega | succ _ => omega
  have hd_le : d ≤ p := Nat.le_of_dvd (by omega) hdvd
  by_cases h1 : d = 1
  · exact Or.inl h1
  · by_cases hp' : d = p
    · exact Or.inr hp'
    · exfalso
      have hnz := h.2 (d - 2) (by omega)
      rw [show d - 2 + 2 = d by omega] at hnz
      exact hnz (Nat.mod_eq_zero_of_dvd hdvd)

/-- Complete binary lookup tree of depth `d` indexed LSB-first (`x % 2`, `x / 2`) for `O(log N)` pure-kernel lookup (`d = 10` covers `p ≤ 1024`). -/
inductive BoolTree where
  | leaf (b : Bool) : BoolTree
  | node (l r : BoolTree) : BoolTree

def BoolTree.get : BoolTree → Nat → Bool
  | .leaf b, _ => b
  | .node l r, x => if x % 2 == 0 then l.get (x / 2) else r.get (x / 2)

def BoolTree.ofFn : Nat → (Nat → Bool) → BoolTree
  | 0, f => .leaf (f 0)
  | d + 1, f => .node (BoolTree.ofFn d (fun k => f (2 * k))) (BoolTree.ofFn d (fun k => f (2 * k + 1)))

theorem boolTree_get_ofFn : ∀ (d : Nat) (f : Nat → Bool) (x : Nat),
    x < 2 ^ d → (BoolTree.ofFn d f).get x = f x := by
  intro d; induction d with
  | zero =>
    intro f x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; rfl
  | succ d ih =>
    intro f x hx
    unfold BoolTree.ofFn BoolTree.get
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : x / 2 < 2 ^ d := by omega
    by_cases hev : x % 2 = 0
    · simp only [beq_iff_eq.mpr hev, ↓reduceIte]
      rw [ih (fun k => f (2 * k)) (x / 2) hdiv, show 2 * (x / 2) = x by omega]
    · simp only [beq_eq_false_iff_ne.mpr hev, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun k => f (2 * k + 1)) (x / 2) hdiv, show 2 * (x / 2) + 1 = x by omega]

def qrTree10 (p : Nat) : BoolTree :=
  let qs := qrList p
  BoolTree.ofFn 10 (fun x => qs.elem x)

theorem qrTree10_get_iff {p x : Nat} (hp : IsPrimeNat p) (hodd : p % 2 = 1)
    (hp1024 : p ≤ 1024) (hx : x < p) :
    (qrTree10 p).get x = true ↔ IsQR p x := by
  unfold qrTree10
  rw [boolTree_get_ofFn 10 _ x (by omega), List.elem_eq_mem, decide_eq_true_eq]
  exact mem_qrList_iff hp hodd hx

/-! ### Ultra-Fast Zero-Cert Greedy Peeling Clique Engine (`hasEdge`, `hasTriangle`, `hasCliquePeel`) -/

def hasEdge (adj : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: rest => rest.any (adj v) || hasEdge adj rest

def hasTriangle (adj : Nat → Nat → Bool) : List Nat → Bool
  | [] => false
  | v :: rest => hasEdge adj (rest.filter (adj v)) || hasTriangle adj rest

def peelIndepGo (adj : Nat → Nat → Bool) (indep : List Nat) : List Nat → List Nat
  | [] => []
  | v :: rest =>
      if indep.any (fun u => adj u v) then
        v :: peelIndepGo adj indep rest
      else
        peelIndepGo adj (v :: indep) rest

def peelIndep (adj : Nat → Nat → Bool) (V : List Nat) : List Nat :=
  peelIndepGo adj [] V

def peelK (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat
  | 0, V => V
  | k + 1, V =>
      match V with
      | [] => []
      | _ => peelK adj k (peelIndep adj V)

def scanPeel (adj : Nat → Nat → Bool) (step : List Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => false
  | v :: vs, avail =>
      step ((avail.erase v).filter (adj v)) || scanPeel adj step vs (avail.erase v)

def hasCliquePeel (adj : Nat → Nat → Bool) : Nat → List Nat → Bool
  | 0, _ => true
  | 1, V => !V.isEmpty
  | 2, V => hasEdge adj V
  | 3, V => hasTriangle adj V
  | k + 4, V =>
      match peelK adj (k + 3) V with
      | [] => false
      | R => scanPeel adj (hasCliquePeel adj (k + 3)) R V

private theorem hasEdge_of_clique (adj : Nat → Nat → Bool) :
    ∀ (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      2 ≤ B.length → hasEdge adj V = true := by
  intro V; induction V with
  | nil =>
    intro B _ hsub _ hk
    cases B with
    | nil => simp at hk
    | cons b _ => cases (hsub b (List.mem_cons_self ..))
  | cons v rest ih =>
    intro B hnd hsub hadj hk
    unfold hasEdge; rw [Bool.or_eq_true]
    by_cases hvB : v ∈ B
    · left
      have hne_nil : B.erase v ≠ [] := by
        intro hnil
        have hlen := List.length_erase_of_mem hvB
        rw [hnil, List.length_nil] at hlen; omega
      cases he : B.erase v with
      | nil => exact absurd he hne_nil
      | cons w _ =>
        have hw_er : w ∈ B.erase v := by rw [he]; exact List.mem_cons_self ..
        have hwB := List.mem_of_mem_erase hw_er
        have hne := ne_of_mem_erase_nodup hnd hw_er
        have hwr : w ∈ rest := by
          rcases List.mem_cons.mp (hsub w hwB) with rfl | hr
          · exact absurd rfl hne
          · exact hr
        exact List.any_eq_true.mpr ⟨w, hwr, hadj v hvB w hwB hne.symm⟩
    · right
      refine ih B hnd (fun b hb => ?_) hadj hk
      rcases List.mem_cons.mp (hsub b hb) with rfl | hr
      · exact absurd hb hvB
      · exact hr

private theorem hasTriangle_of_clique (adj : Nat → Nat → Bool) :
    ∀ (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      3 ≤ B.length → hasTriangle adj V = true := by
  intro V; induction V with
  | nil =>
    intro B _ hsub _ hk
    cases B with
    | nil => simp at hk
    | cons b _ => cases (hsub b (List.mem_cons_self ..))
  | cons v rest ih =>
    intro B hnd hsub hadj hk
    unfold hasTriangle; rw [Bool.or_eq_true]
    by_cases hvB : v ∈ B
    · left
      refine hasEdge_of_clique adj (rest.filter (adj v)) (B.erase v) (hnd.erase v) ?_ ?_ ?_
      · intro b hb
        have hne := ne_of_mem_erase_nodup hnd hb
        have hbB := List.mem_of_mem_erase hb
        have hbr : b ∈ rest := by
          rcases List.mem_cons.mp (hsub b hbB) with rfl | hr
          · exact absurd rfl hne
          · exact hr
        exact List.mem_filter.mpr ⟨hbr, hadj v hvB b hbB hne.symm⟩
      · intro a ha b hb hab; exact hadj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
      · have hlen := List.length_erase_of_mem hvB; omega
    · right
      refine ih B hnd (fun b hb => ?_) hadj hk
      rcases List.mem_cons.mp (hsub b hb) with rfl | hr
      · exact absurd hb hvB
      · exact hr

private theorem peelIndepGo_all_of_hit (adj : Nat → Nat → Bool) :
    ∀ (V indep B : List Nat),
      (∀ b ∈ B, b ∈ V) →
      (∃ u ∈ indep, ∀ b ∈ B, adj u b = true) →
      ∀ b ∈ B, b ∈ peelIndepGo adj indep V := by
  intro V; induction V with
  | nil => intro _ B hsub _ b hb; cases (hsub b hb)
  | cons v rest ih =>
    intro indep B hsub ⟨u0, hu0, hall⟩ b hb
    unfold peelIndepGo
    by_cases hbv : b = v
    · subst hbv
      have hany : indep.any (fun u => adj u b) = true := List.any_eq_true.mpr ⟨u0, hu0, hall b hb⟩
      simp only [hany, ↓reduceIte]; exact List.mem_cons_self ..
    · have hbr : b ∈ rest := by
        rcases List.mem_cons.mp (hsub b hb) with rfl | hr
        · exact absurd rfl hbv
        · exact hr
      by_cases hany : indep.any (fun u => adj u v) = true
      · simp only [hany, ↓reduceIte]
        exact List.mem_cons_of_mem v (ih indep [b] (fun x hx => by simp at hx; subst hx; exact hbr)
          ⟨u0, hu0, fun x hx => by simp at hx; subst hx; exact hall x hb⟩ b (List.mem_cons_self ..))
      · simp only [hany, Bool.false_eq_true, ↓reduceIte]
        exact ih (v :: indep) [b] (fun x hx => by simp at hx; subst hx; exact hbr)
          ⟨u0, List.mem_cons_of_mem v hu0, fun x hx => by simp at hx; subst hx; exact hall x hb⟩ b (List.mem_cons_self ..)

private theorem peelIndepGo_loses_at_most_one (adj : Nat → Nat → Bool) :
    ∀ (V indep B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      ∃ B' : List Nat, B'.Nodup ∧ (∀ x ∈ B', x ∈ B) ∧ (∀ b ∈ B', b ∈ peelIndepGo adj indep V) ∧
        B.length ≤ B'.length + 1 := by
  intro V; induction V with
  | nil =>
    intro _ B _ hsub _
    cases B with
    | nil => exact ⟨[], List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h), by omega⟩
    | cons b _ => exfalso; exact nomatch (hsub b (List.mem_cons_self ..))
  | cons v rest ih =>
    intro indep B hnd hsub hadj
    unfold peelIndepGo
    by_cases hany : indep.any (fun u => adj u v) = true
    · simp only [hany, ↓reduceIte]
      by_cases hvB : v ∈ B
      · have hsub' : ∀ x ∈ B.erase v, x ∈ rest := fun x hx => by
          have hne := ne_of_mem_erase_nodup hnd hx
          rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hr
          · exact absurd rfl hne
          · exact hr
        obtain ⟨B', hB'nd, hB'in, hB'sub, hB'len⟩ := ih indep (B.erase v) (hnd.erase v) hsub'
          (fun a ha b hb hab => hadj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab)
        have hv_not_B' : v ∉ B' := fun hv => ne_of_mem_erase_nodup hnd (hB'in v hv) rfl
        refine ⟨v :: B', List.nodup_cons.mpr ⟨hv_not_B', hB'nd⟩, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact hvB
          · exact List.mem_of_mem_erase (hB'in x h)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem v (hB'sub x h)
        · have her := List.length_erase_of_mem hvB
          have hpos := List.length_pos_of_mem hvB
          simp only [List.length_cons]; omega
      · have hsub' : ∀ x ∈ B, x ∈ rest := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hr
          · exact absurd hx hvB
          · exact hr
        obtain ⟨B', hB'nd, hB'in, hB'sub, hB'len⟩ := ih indep B hnd hsub' hadj
        exact ⟨B', hB'nd, hB'in, fun x hx => List.mem_cons_of_mem v (hB'sub x hx), hB'len⟩
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]
      by_cases hvB : v ∈ B
      · have hsub' : ∀ x ∈ B.erase v, x ∈ rest := fun x hx => by
          have hne := ne_of_mem_erase_nodup hnd hx
          rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hr
          · exact absurd rfl hne
          · exact hr
        refine ⟨B.erase v, hnd.erase v, fun x hx => List.mem_of_mem_erase hx, ?_, ?_⟩
        · exact peelIndepGo_all_of_hit adj rest (v :: indep) (B.erase v) hsub'
            ⟨v, List.mem_cons_self .., fun b hb => hadj v hvB b (List.mem_of_mem_erase hb) (ne_of_mem_erase_nodup hnd hb).symm⟩
        · have := List.length_erase_of_mem hvB; omega
      · have hsub' : ∀ x ∈ B, x ∈ rest := fun x hx => by
          rcases List.mem_cons.mp (hsub x hx) with rfl | hr
          · exact absurd hx hvB
          · exact hr
        exact ih (v :: indep) B hnd hsub' hadj

private theorem peelK_hits_clique (adj : Nat → Nat → Bool) :
    ∀ (k : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k + 1 ≤ B.length →
      ∃ v : Nat, v ∈ peelK adj k V ∧ v ∈ B := by
  intro k; induction k with
  | zero =>
    intro V B _ hsub _ hk
    cases B with
    | nil => simp at hk
    | cons b _ => exact ⟨b, hsub b (List.mem_cons_self ..), List.mem_cons_self ..⟩
  | succ k ih =>
    intro V B hnd hsub hadj hk
    cases V with
    | nil =>
      cases B with
      | nil => simp at hk
      | cons b _ => cases (hsub b (List.mem_cons_self ..))
    | cons hd tl =>
      unfold peelK
      obtain ⟨B', hB'nd, hB'in, hB'sub, hB'len⟩ := peelIndepGo_loses_at_most_one adj (hd :: tl) [] B hnd hsub hadj
      obtain ⟨v, hvR, hvB'⟩ := ih (peelIndep adj (hd :: tl)) B' hB'nd hB'sub
        (fun a ha b hb hab => hadj a (hB'in a ha) b (hB'in b hb) hab) (by omega)
      exact ⟨v, hvR, hB'in v hvB'⟩

private theorem scanPeel_sound (adj : Nat → Nat → Bool) (step : List Nat → Bool) (k : Nat)
    (hstep : ∀ V B : List Nat, B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) → k ≤ B.length → step V = true) :
    ∀ (R avail B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ avail) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k + 1 ≤ B.length → (∃ v, v ∈ R ∧ v ∈ B) →
      scanPeel adj step R avail = true := by
  intro R; induction R with
  | nil => intro _ _ _ _ _ _ ⟨_, h, _⟩; cases h
  | cons v vs ih =>
    intro avail B hnd hsub hadj hk ⟨w, hwR, hwB⟩
    unfold scanPeel; rw [Bool.or_eq_true]
    by_cases hvB : v ∈ B
    · left
      refine hstep ((avail.erase v).filter (adj v)) (B.erase v) (hnd.erase v) ?_ ?_ ?_
      · intro b hb
        have hne := ne_of_mem_erase_nodup hnd hb
        have hbB := List.mem_of_mem_erase hb
        exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne hne).mpr (hsub b hbB), hadj v hvB b hbB hne.symm⟩
      · intro a ha b hb hab; exact hadj a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb) hab
      · have := List.length_erase_of_mem hvB; omega
    · right
      have hwvs : w ∈ vs := by
        rcases List.mem_cons.mp hwR with rfl | h
        · exact absurd hwB hvB
        · exact h
      refine ih (avail.erase v) B hnd ?_ hadj hk ⟨w, hwvs, hwB⟩
      intro b hb
      have hne : b ≠ v := fun h => hvB (h ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b hb)

theorem clique_mem_imp_hasCliquePeel (adj : Nat → Nat → Bool) :
    ∀ (k : Nat) (V B : List Nat),
      B.Nodup → (∀ b ∈ B, b ∈ V) →
      (∀ a ∈ B, ∀ b ∈ B, a ≠ b → adj a b = true) →
      k ≤ B.length → hasCliquePeel adj k V = true := by
  intro k; induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
    match k with
    | 0 =>
      intro V B _ hsub _ hk
      unfold hasCliquePeel
      cases B with
      | nil => simp at hk
      | cons b _ =>
        have hbV := hsub b (List.mem_cons_self ..)
        cases V with
        | nil => cases hbV
        | cons _ _ => rfl
    | 1 => exact hasEdge_of_clique adj
    | 2 => exact hasTriangle_of_clique adj
    | k' + 3 =>
      intro V B hnd hsub hadj hk
      unfold hasCliquePeel
      obtain ⟨v, hvR, hvB⟩ := peelK_hits_clique adj (k' + 3) V B hnd hsub hadj hk
      cases hR : peelK adj (k' + 3) V with
      | nil => rw [hR] at hvR; cases hvR
      | cons r rs =>
        rw [hR] at hvR
        exact scanPeel_sound adj (hasCliquePeel adj (k' + 3)) (k' + 3) ih (r :: rs) V B hnd hsub hadj hk ⟨v, hvR, hvB⟩

/-! ### Affine Symmetry Reduction & Complete Paley–Sárközy Verifier (`p ≤ 1024`) -/

private theorem sqDiffFree_translate {p t : Nat} (hp : 0 < p) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (x + t) % p)) := by
  refine ⟨⟨nodup_map_of_injOn hA.1.1 (fun x hx y hy hxy => mod_add_cancel_right hp (hA.1.2 x hx) (hA.1.2 y hy) hxy),
           fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp⟩, ?_⟩
  intro u hu v hv huv
  rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  have hdiff : ((x + t) % p + p - (y + t) % p) % p = (x + p - y) % p := by
    have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
    have hxt := Nat.mod_lt (x + t) hp; have hyt := Nat.mod_lt (y + t) hp
    have hL : (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p = (x + t) % p := by
      rw [show ((x + t) % p + p - (y + t) % p) + (y + t) % p = (x + t) % p + p by omega,
          Nat.add_mod_right, Nat.mod_mod]
    have hR : ((x + p - y) + (y + t)) % p = (x + t) % p := by
      rw [show (x + p - y) + (y + t) = (x + t) + p by omega, Nat.add_mod_right]
    have hsame : (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p =
                 ((x + p - y) % p + (y + t)) % p := by
      calc (((x + t) % p + p - (y + t) % p) % p + (y + t)) % p
          = ((((x + t) % p + p - (y + t) % p) % p) % p + (y + t) % p) % p := Nat.add_mod _ _ p
        _ = (((x + t) % p + p - (y + t) % p) % p + ((y + t) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
        _ = (((x + t) % p + p - (y + t) % p) + (y + t) % p) % p := (Nat.add_mod _ _ p).symm
        _ = (x + t) % p := hL
        _ = ((x + p - y) + (y + t)) % p := hR.symm
        _ = ((x + p - y) % p + (y + t) % p) % p := Nat.add_mod _ _ p
        _ = (((x + p - y) % p) % p + (y + t) % p) % p := by rw [Nat.mod_mod]
        _ = ((x + p - y) % p + (y + t)) % p := (Nat.add_mod _ _ p).symm
    exact mod_add_cancel_right hp (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hsame
  rw [hdiff]; exact hA.2 x hx y hy hxy

private theorem sqDiffFree_scale_qr {p r : Nat} (hp : IsPrimeNat p) (hr : IsQR p r) {A : List Nat}
    (hA : IsSqDiffFree p A) : IsSqDiffFree p (A.map (fun x => (r * x) % p)) := by
  have hp_pos : 0 < p := by have := hp.1; omega
  obtain ⟨ri, _, hrinv⟩ := prime_exists_inv hp hr.1
  have hri_qr : IsQR p ri := by
    have hri0 : ri % p ≠ 0 := by
      intro h0
      have hz : (r * ri) % p = 0 := by rw [Nat.mul_mod, h0, Nat.mul_zero, Nat.zero_mod]
      omega
    obtain ⟨hr0, x, _, hx⟩ := hr
    have hx0 : x % p ≠ 0 := by
      intro h0
      have hz : (x * x) % p = 0 := by rw [Nat.mul_mod, h0]; simp
      omega
    obtain ⟨xi, _, hxinv⟩ := prime_exists_inv hp hx0
    refine ⟨hri0, xi % p, Nat.mod_lt _ hp_pos, ?_⟩
    have hmul : (r * ((xi * xi) % p)) % p = (r * (ri % p)) % p := by
      have hL : (r * ((xi * xi) % p)) % p = (((x * xi) % p) * ((x * xi) % p)) % p := by
        have hA' : (r * ((xi * xi) % p)) % p = (x * x * (xi * xi)) % p := by
          calc (r * ((xi * xi) % p)) % p = (r % p * (((xi * xi) % p) % p)) % p := Nat.mul_mod _ _ p
            _ = ((x * x) % p * ((xi * xi) % p)) % p := by rw [Nat.mod_mod, hx]
            _ = (x * x * (xi * xi)) % p := (Nat.mul_mod _ _ p).symm
        rw [hA', show x * x * (xi * xi) = (x * xi) * (x * xi) by grind, Nat.mul_mod (x * xi) (x * xi)]
      rw [hL, hxinv]
      have hR : (r * (ri % p)) % p = (r * ri) % p := by rw [Nat.mul_mod r (ri % p), Nat.mod_mod, ← Nat.mul_mod]
      rw [hR, hrinv, Nat.one_mul, Nat.mod_eq_of_lt (by have := hp.1; omega)]
    have hxi_eq := prime_mul_cancel_left hp hr0 (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hmul
    rw [Nat.mul_mod (xi % p), Nat.mod_mod, ← Nat.mul_mod, hxi_eq]
  refine ⟨⟨nodup_map_of_injOn hA.1.1 (fun x hx y hy hxy => prime_mul_cancel_left hp hr.1 (hA.1.2 x hx) (hA.1.2 y hy) hxy),
           fun u hu => by rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hp_pos⟩, ?_⟩
  intro u hu v hv huv hqr
  rcases List.mem_map.mp hu with ⟨x, hx, rfl⟩
  rcases List.mem_map.mp hv with ⟨y, hy, rfl⟩
  have hxy : x ≠ y := fun h => huv (by rw [h])
  have hdiff : ((r * x) % p + p - (r * y) % p) % p = (r * ((x + p - y) % p)) % p := by
    have hxlt := hA.1.2 x hx; have hylt := hA.1.2 y hy
    have hrx := Nat.mod_lt (r * x) hp_pos; have hry := Nat.mod_lt (r * y) hp_pos
    have hL : (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p = (r * x) % p := by
      rw [show ((r * x) % p + p - (r * y) % p) + (r * y) % p = (r * x) % p + p by omega, Nat.add_mod_right, Nat.mod_mod]
    have hR : (r * (x + p - y) + r * y) % p = (r * x) % p := by
      have hid : r * (x + p - y) + r * y = r * x + r * p := by
        have h1 : r * (x + p - y) + r * y = r * (x + p) := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        rw [Nat.mul_add] at h1; omega
      rw [hid, Nat.add_mul_mod_self_right]
    have hsame : (((r * x) % p + p - (r * y) % p) % p + r * y) % p =
                 ((r * ((x + p - y) % p)) % p + r * y) % p := by
      have hLHS : (((r * x) % p + p - (r * y) % p) % p + r * y) % p = (r * x) % p := by
        calc (((r * x) % p + p - (r * y) % p) % p + r * y) % p
            = ((((r * x) % p + p - (r * y) % p) % p) % p + (r * y) % p) % p := Nat.add_mod _ _ p
          _ = (((r * x) % p + p - (r * y) % p) % p + ((r * y) % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
          _ = (((r * x) % p + p - (r * y) % p) + (r * y) % p) % p := (Nat.add_mod _ _ p).symm
          _ = (r * x) % p := hL
      have hRHS : ((r * ((x + p - y) % p)) % p + r * y) % p = (r * x) % p := by
        have hrm : (r * ((x + p - y) % p)) % p = (r * (x + p - y)) % p := by
          rw [Nat.mul_mod r ((x + p - y) % p), Nat.mod_mod, ← Nat.mul_mod]
        rw [hrm, Nat.add_mod ((r * (x + p - y)) % p), Nat.mod_mod, ← Nat.add_mod, hR]
      rw [hLHS, hRHS]
    exact mod_add_cancel_right hp_pos (Nat.mod_lt _ hp_pos) (Nat.mod_lt _ hp_pos) hsame
  rw [hdiff] at hqr
  have hprod := qr_mul_qr_is_qr hp hri_qr hqr
  have hcancel : (ri * ((r * ((x + p - y) % p)) % p)) % p = (x + p - y) % p := by
    calc (ri * ((r * ((x + p - y) % p)) % p)) % p
        = (ri % p * (((r * ((x + p - y) % p)) % p) % p)) % p := Nat.mul_mod _ _ p
      _ = (ri % p * ((r * ((x + p - y) % p)) % p)) % p := by rw [Nat.mod_mod]
      _ = (ri * (r * ((x + p - y) % p))) % p := (Nat.mul_mod _ _ p).symm
      _ = ((r * ri) * ((x + p - y) % p)) % p := by rw [← Nat.mul_assoc, Nat.mul_comm ri r]
      _ = ((r * ri) % p * (((x + p - y) % p) % p)) % p := Nat.mul_mod _ _ p
      _ = (1 * ((x + p - y) % p)) % p := by rw [hrinv, Nat.mod_mod]
      _ = (x + p - y) % p := by rw [Nat.one_mul, Nat.mod_mod]
  rw [hcancel] at hprod; exact hA.2 x hx y hy hxy hprod

def commonQNRsTree10 (p : Nat) (T : BoolTree) (g : Nat) : List Nat :=
  (List.range p).filter (fun x => x != 0 && x != g && !T.get x && !T.get ((x + p - g) % p))

def qnrAdjAbs10 (T : BoolTree) (a b : Nat) : Bool :=
  !T.get (if b ≤ a then a - b else b - a)

def isSqFreeWitnessTree10 (p : Nat) (T : BoolTree) (W : List Nat) : Bool :=
  W.Nodup && W.all (fun a => a < p) &&
  W.all (fun a => W.all (fun b => if a == b then true else !T.get ((a + p - b) % p)))

def isQNRTree10 (p : Nat) (T : BoolTree) (g : Nat) : Bool :=
  (g % p != 0) && !T.get g

theorem sqDiffFree_length_le_of_no_clique_peel {p g k : Nat}
    (hp : IsPrimeNat p) (hodd : p % 2 = 1) (hp1024 : p ≤ 1024)
    (hg : IsQNR p g) (hglt : g < p)
    (hno : let T := qrTree10 p; hasCliquePeel (qnrAdjAbs10 T) k (commonQNRsTree10 p T g) = false)
    (A : List Nat) (hA : IsSqDiffFree p A) :
    A.length ≤ k + 1 := by
  have hp_pos : 0 < p := by have := hp.1; omega
  by_cases hlen : A.length ≤ 1
  · omega
  · cases A with
    | nil => simp at hlen
    | cons a0 rest =>
      cases rest with
      | nil => simp at hlen
      | cons a1 rest' =>
        have ha0lt : a0 < p := hA.1.2 a0 (List.mem_cons_self ..)
        have ha1lt : a1 < p := hA.1.2 a1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hne01 : a1 ≠ a0 := fun h => (List.nodup_cons.mp hA.1.1).1 (h ▸ List.mem_cons_self ..)
        let A1 := (a0 :: a1 :: rest').map (fun x => (x + (p - a0)) % p)
        have hA1 : IsSqDiffFree p A1 := sqDiffFree_translate hp_pos hA
        have h0_mem : 0 ∈ A1 := List.mem_map.mpr ⟨a0, List.mem_cons_self .., by rw [Nat.add_sub_of_le (by omega), Nat.mod_self]⟩
        let d := (a1 + (p - a0)) % p
        have hd_mem : d ∈ A1 := List.mem_map.mpr ⟨a1, List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl⟩
        have hd0 : d % p ≠ 0 := by
          rw [Nat.mod_mod]; intro h0
          by_cases hle : a0 ≤ a1
          · rw [show a1 + (p - a0) = (a1 - a0) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        have hd_ne0 : d ≠ 0 := by intro h; rw [h, Nat.zero_mod] at hd0; exact hd0 rfl
        have hd_qnr : IsQNR p d := ⟨hd0, fun hsq => by
          have hd_eq : (d + p - 0) % p = d := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hp_pos)]
          exact hA1.2 d hd_mem 0 h0_mem hd_ne0 (by rw [hd_eq]; exact ⟨hd0, hsq⟩)⟩
        obtain ⟨di, _, hdi_inv⟩ := prime_exists_inv hp hd0
        have hdi_qnr : IsQNR p di := inv_qnr_is_qnr hp hd_qnr hdi_inv
        let r := (g * di) % p
        have hr_qr : IsQR p r := qnr_mul_qnr_is_qr hp hodd hg hdi_qnr
        let A2 := A1.map (fun x => (r * x) % p)
        have hA2 : IsSqDiffFree p A2 := sqDiffFree_scale_qr hp hr_qr hA1
        have h0_A2 : 0 ∈ A2 := List.mem_map.mpr ⟨0, h0_mem, by simp⟩
        have hg_A2 : g ∈ A2 := List.mem_map.mpr ⟨d, hd_mem, by
          calc (r * d) % p = (((g * di) % p) * d) % p := rfl
            _ = (((g * di) % p) % p * (d % p)) % p := Nat.mul_mod _ _ p
            _ = ((g * di) % p * (d % p)) % p := by rw [Nat.mod_mod]
            _ = ((g * di) * d) % p := (Nat.mul_mod _ _ p).symm
            _ = (g * (d * di)) % p := by rw [Nat.mul_assoc, Nat.mul_comm di d]
            _ = (g % p * ((d * di) % p)) % p := Nat.mul_mod _ _ p
            _ = (g % p * 1) % p := by rw [hdi_inv]
            _ = g := by rw [Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hglt]⟩
        have hg_ne0 : g ≠ 0 := by intro h; have h0 := hg.1; rw [h, Nat.zero_mod] at h0; exact h0 rfl
        let T := qrTree10 p
        let B := (A2.erase 0).erase g
        have hB_nd : B.Nodup := List.Nodup.erase g (List.Nodup.erase 0 hA2.1.1)
        have hB_sub : ∀ b ∈ B, b ∈ commonQNRsTree10 p T g := by
          intro b hb
          have hbg := ne_of_mem_erase_nodup (List.Nodup.erase 0 hA2.1.1) hb
          have hb1 := List.mem_of_mem_erase hb
          have hb0 := ne_of_mem_erase_nodup hA2.1.1 hb1
          have hbA2 := List.mem_of_mem_erase hb1
          have hblt := hA2.1.2 b hbA2
          have hb_nqr : ¬ IsQR p b := by
            have h1 := hA2.2 b hbA2 0 h0_A2 hb0
            have h2 : (b + p - 0) % p = b := by rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hblt]
            rwa [h2] at h1
          have hbg_nqr : ¬ IsQR p ((b + p - g) % p) := hA2.2 b hbA2 g hg_A2 hbg
          unfold commonQNRsTree10; rw [List.mem_filter]
          refine ⟨List.mem_range.mpr hblt, ?_⟩
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true']
          refine ⟨⟨⟨hb0, hbg⟩, ?_⟩, ?_⟩
          · cases hq : T.get b
            · rfl
            · exact absurd ((qrTree10_get_iff hp hodd hp1024 hblt).mp hq) hb_nqr
          · cases hq : T.get ((b + p - g) % p)
            · rfl
            · exact absurd ((qrTree10_get_iff hp hodd hp1024 (Nat.mod_lt _ hp_pos)).mp hq) hbg_nqr
        have hB_adj : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → qnrAdjAbs10 T a b = true := by
          intro a ha b hb hab
          have haA2 := List.mem_of_mem_erase (List.mem_of_mem_erase ha)
          have hbA2 := List.mem_of_mem_erase (List.mem_of_mem_erase hb)
          have halt := hA2.1.2 a haA2; have hblt := hA2.1.2 b hbA2
          unfold qnrAdjAbs10; rw [Bool.not_eq_true']
          by_cases hba : b ≤ a
          · simp only [hba, ↓reduceIte]
            have hdiff : (a + p - b) % p = a - b := by
              rw [show a + p - b = (a - b) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            cases hq : T.get (a - b)
            · rfl
            · exact absurd (by rw [hdiff]; exact (qrTree10_get_iff hp hodd hp1024 (by omega)).mp hq) (hA2.2 a haA2 b hbA2 hab)
          · simp only [hba, ↓reduceIte]
            have hdiff : (b + p - a) % p = b - a := by
              rw [show b + p - a = (b - a) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            cases hq : T.get (b - a)
            · rfl
            · exact absurd (by rw [hdiff]; exact (qrTree10_get_iff hp hodd hp1024 (by omega)).mp hq) (hA2.2 b hbA2 a haA2 hab.symm)
        have hB_len : B.length + 2 = (a0 :: a1 :: rest').length := by
          have hlen2 : A2.length = (a0 :: a1 :: rest').length := by simp [A2, A1]
          have hg_er : g ∈ A2.erase 0 := (List.mem_erase_of_ne hg_ne0).mpr hg_A2
          have h1 : (A2.erase 0).length = A2.length - 1 := List.length_erase_of_mem h0_A2
          have h2 : B.length = (A2.erase 0).length - 1 := List.length_erase_of_mem hg_er
          have hpos : 2 ≤ A2.length := by rw [hlen2]; simp
          omega
        by_cases hgt : k ≤ B.length
        · have htrue := clique_mem_imp_hasCliquePeel (qnrAdjAbs10 T) k (commonQNRsTree10 p T g) B hB_nd hB_sub hB_adj hgt
          dsimp only at hno; rw [hno] at htrue; cases htrue
        · omega

def checkPaleyPrimePeel10 (p g m : Nat) (W : List Nat) : Bool :=
  let T := qrTree10 p
  isPrimeBool p && (p % 2 == 1) && (p ≤ 1024) && (g < p) && (1 ≤ m) &&
  isQNRTree10 p T g && isSqFreeWitnessTree10 p T W && (W.length == m) &&
  !hasCliquePeel (qnrAdjAbs10 T) (m - 1) (commonQNRsTree10 p T g)

theorem exact_sarkozy_of_check10 {p g m : Nat} {W : List Nat}
    (h : checkPaleyPrimePeel10 p g m W = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkPaleyPrimePeel10 at h; dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
  have hp' := isPrimeNat_of_bool h.1.1.1.1.1.1.1.1
  have hodd := h.1.1.1.1.1.1.1.2
  have hp1024 := h.1.1.1.1.1.1.2
  have hglt := h.1.1.1.1.1.2
  have hm1 := h.1.1.1.1.2
  have hg := h.1.1.1.2
  have hW := h.1.1.2
  have hWlen := h.1.2
  have hno := h.2
  have hp_pos : 0 < p := by have := hp'.1; omega
  have hg' : IsQNR p g := by
    unfold isQNRTree10 at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    refine ⟨hg.1, fun hsq => ?_⟩
    have ht := (qrTree10_get_iff hp' hodd hp1024 hglt).mpr ⟨hg.1, hsq⟩
    rw [hg.2] at ht; cases ht
  have hW' : IsSqDiffFree p W := by
    unfold isSqFreeWitnessTree10 at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    refine ⟨⟨hW.1.1, hW.1.2⟩, fun a ha b hb hab hqr => ?_⟩
    have hall := hW.2 a ha b hb
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hall
    have ht := (qrTree10_get_iff hp' hodd hp1024 (Nat.mod_lt _ hp_pos)).mpr hqr
    rw [hall] at ht; cases ht
  refine ⟨⟨hW', hWlen⟩, fun A hA => ?_⟩
  have hle := sqDiffFree_length_le_of_no_clique_peel hp' hodd hp1024 hg' hglt hno A hA
  omega

/-! ### Memory-Bounded 4-Way Split Slice Verifier (for Large Primes `p ∈ {661, 673, 701}`) -/

def eraseAll (avail : List Nat) : List Nat → List Nat
  | [] => avail
  | v :: vs => eraseAll (avail.erase v) vs

private theorem eraseAll_append (avail : List Nat) :
    ∀ (L1 L2 : List Nat), eraseAll avail (L1 ++ L2) = eraseAll (eraseAll avail L1) L2 := by
  intro L1; induction L1 generalizing avail with
  | nil => intro L2; rfl
  | cons v vs ih => intro L2; simp only [List.cons_append, eraseAll]; exact ih (avail.erase v) L2

private theorem scanPeel_append (adj : Nat → Nat → Bool) (step : List Nat → Bool) :
    ∀ (R1 R2 avail : List Nat),
      scanPeel adj step (R1 ++ R2) avail =
      (scanPeel adj step R1 avail || scanPeel adj step R2 (eraseAll avail R1)) := by
  intro R1; induction R1 with
  | nil => intro R2 avail; simp [scanPeel, eraseAll]
  | cons v vs ih =>
    intro R2 avail
    simp only [List.cons_append, scanPeel, eraseAll, ih, Bool.or_assoc]

private theorem list_take_append_slice {α : Type} :
    ∀ (L : List α) (a b : Nat), a ≤ b → L.take a ++ (L.drop a).take (b - a) = L.take b := by
  intro L; induction L with
  | nil => intro a b _; simp
  | cons x xs ih =>
    intro a b hab
    cases a with
    | zero => simp
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append,
          show b' + 1 - (a' + 1) = b' - a' by omega]
        rw [ih a' b' (by omega)]

def checkPaleyPrefix10 (p g m : Nat) (W : List Nat) : Bool :=
  let T := qrTree10 p
  isPrimeBool p && (p % 2 == 1) && (p ≤ 1024) && (g < p) && (5 ≤ m) &&
  isQNRTree10 p T g && isSqFreeWitnessTree10 p T W && (W.length == m)

def checkPaleySlice10 (p g m lo hi : Nat) : Bool :=
  let T := qrTree10 p
  let V := commonQNRsTree10 p T g
  let R := peelK (qnrAdjAbs10 T) (m - 2) V
  !scanPeel (qnrAdjAbs10 T) (hasCliquePeel (qnrAdjAbs10 T) (m - 2))
    ((R.drop lo).take (hi - lo)) (eraseAll V (R.take lo))

def checkPaleyTail10 (p g m lo : Nat) : Bool :=
  let T := qrTree10 p
  let V := commonQNRsTree10 p T g
  let R := peelK (qnrAdjAbs10 T) (m - 2) V
  !scanPeel (qnrAdjAbs10 T) (hasCliquePeel (qnrAdjAbs10 T) (m - 2))
    (R.drop lo) (eraseAll V (R.take lo))

theorem exact_sarkozy_of_check10_split4 {p g m c1 c2 c3 : Nat} {W : List Nat}
    (hc12 : c1 ≤ c2) (hc23 : c2 ≤ c3)
    (hpre : checkPaleyPrefix10 p g m W = true)
    (h1 : checkPaleySlice10 p g m 0 c1 = true)
    (h2 : checkPaleySlice10 p g m c1 c2 = true)
    (h3 : checkPaleySlice10 p g m c2 c3 = true)
    (h4 : checkPaleyTail10 p g m c3 = true) :
    (IsSqDiffFree p W ∧ W.length = m) ∧ (∀ A : List Nat, IsSqDiffFree p A → A.length ≤ m) := by
  unfold checkPaleyPrefix10 at hpre; dsimp only at hpre
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpre
  have hp' := isPrimeNat_of_bool hpre.1.1.1.1.1.1.1
  have hodd := hpre.1.1.1.1.1.1.2
  have hp1024 := hpre.1.1.1.1.1.2
  have hglt := hpre.1.1.1.1.2
  have hm5 := hpre.1.1.1.2
  have hg := hpre.1.1.2
  have hW := hpre.1.2
  have hWlen := hpre.2
  have hp_pos : 0 < p := by have := hp'.1; omega
  have hg' : IsQNR p g := by
    unfold isQNRTree10 at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hg
    refine ⟨hg.1, fun hsq => ?_⟩
    have ht := (qrTree10_get_iff hp' hodd hp1024 hglt).mpr ⟨hg.1, hsq⟩
    rw [hg.2] at ht; cases ht
  have hW' : IsSqDiffFree p W := by
    unfold isSqFreeWitnessTree10 at hW
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hW
    refine ⟨⟨hW.1.1, hW.1.2⟩, fun a ha b hb hab hqr => ?_⟩
    have hall := hW.2 a ha b hb
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hall
    have ht := (qrTree10_get_iff hp' hodd hp1024 (Nat.mod_lt _ hp_pos)).mpr hqr
    rw [hall] at ht; cases ht
  unfold checkPaleySlice10 at h1 h2 h3; dsimp only at h1 h2 h3
  unfold checkPaleyTail10 at h4; dsimp only at h4
  simp only [Bool.not_eq_true', List.drop_zero, List.take_zero, Nat.sub_zero, eraseAll] at h1
  simp only [Bool.not_eq_true'] at h2 h3 h4
  let T := qrTree10 p
  let V := commonQNRsTree10 p T g
  let adj := qnrAdjAbs10 T
  let step := hasCliquePeel adj (m - 2)
  let R := peelK adj (m - 2) V
  have hR_eq2 : R.take c1 ++ (R.drop c1).take (c2 - c1) = R.take c2 :=
    list_take_append_slice R c1 c2 hc12
  have hR_eq3 : R.take c2 ++ (R.drop c2).take (c3 - c2) = R.take c3 :=
    list_take_append_slice R c2 c3 hc23
  have hs12 : scanPeel adj step (R.take c2) V = false := by
    rw [← hR_eq2, scanPeel_append, h1, h2]; rfl
  have hs123 : scanPeel adj step (R.take c3) V = false := by
    rw [← hR_eq3, scanPeel_append, hs12, h3]; rfl
  have hsAll : scanPeel adj step R V = false := by
    rw [← List.take_append_drop c3 R, scanPeel_append, hs123, h4]; rfl
  have hno : hasCliquePeel adj (m - 1) V = false := by
    have hm1 : m - 1 = (m - 5) + 4 := by omega
    have hm2 : (m - 5) + 3 = m - 2 := by omega
    rw [hm1]; unfold hasCliquePeel; rw [hm2]
    cases hR : peelK adj (m - 2) V with
    | nil => rfl
    | cons x xs =>
      dsimp only
      have hRx : R = x :: xs := hR
      rw [← hRx]; exact hsAll
  refine ⟨⟨hW', hWlen⟩, fun A hA => ?_⟩
  have hle := sqDiffFree_length_le_of_no_clique_peel hp' hodd hp1024 hg' hglt hno A hA
  omega

end RothFrontier.PaleyCore10
