/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Pillar 7 (`Paley701AndShannonC101.lean`):
1. **CROWN THEOREM 7A — Thirteen Consecutive Exact Paley–Sárközy Closures Strictly Past `541`
   (`557 ≤ p ≤ 701`, pushing the verified fleet wall from `47` to `60` consecutive primes `p ≡ 1 (mod 4)`!):**
   - `p = 557 (11), 569 (9), 577 (10), 593 (11), 601 (11), 613 (12 — FIRST-EVER ω = 12!),
     617 (11), 641 (11), 653 (11), 661 (11), 673 (11), 677 (11), 701 (10)`!
   Every single closure certifies BOTH an explicit square-difference-free witness `W` of size `m`
   AND a pure-kernel proof (`decide +kernel`, zero `native_decide`) that EVERY square-difference-free
   subset of `ℤ/pℤ` has size `≤ m`!
2. **CROWN THEOREM 7B — Nine Consecutive Pure-Kernel `D = 8` Odd-Cycle Shannon Capacity Records
   Strictly Past `C_83` Through the `C_101` Century Barrier (`C_85, C_87, ..., C_101`):**
   - `C_85`: `α(C_85^{⊠8}) ≥ 10,389,333,791,875` (`Θ ≥ 42.371463282478`)
   - `C_87`: `α(C_87^{⊠8}) ≥ 11,932,196,841,558` (`Θ ≥ 43.111193998199`)
   - `C_89`: `α(C_89^{⊠8}) ≥ 15,018,296,516,965` (`Θ ≥ 44.368789926743`)
   - `C_91`: `α(C_91^{⊠8}) ≥ 17,160,883,990,250` (`Θ ≥ 45.114635921575`)
   - `C_93`: `α(C_93^{⊠8}) ≥ 21,361,073,976,756` (`Θ ≥ 46.366347470804`)
   - `C_95`: `α(C_95^{⊠8}) ≥ 24,292,811,807,500` (`Θ ≥ 47.117769494344`)
   - `C_97`: `α(C_97^{⊠8}) ≥ 29,986,992,177,444` (`Θ ≥ 48.374513825692`)
   - `C_99`: `α(C_99^{⊠8}) ≥ 33,893,285,378,436` (`Θ ≥ 49.120661703369`)
   - `C_101`: `α(C_101^{⊠8}) ≥ 41,449,130,805,518` (`Θ ≥ 50.372027115450`, > 41.4 TRILLION!)

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/
import RothFrontier.Paley701BatchA
import RothFrontier.Paley701BatchB
import RothFrontier.Paley701BatchC
import RothFrontier.Paley701BatchD

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

/-! ### Part 2: Nine Consecutive `D = 8` Shannon Capacity Records `C_85..C_101` (Breaking `C_101`!) -/

/-- Two vertices `a, b ∈ ℤ/nℤ` are adjacent or equal in `C_n` iff their cyclic distance is `≤ 1`. -/
def CycleNear (n : Nat) (a b : Fin n) : Prop :=
  a.val = b.val ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val

/-- An explicit independent set of size `M` in the `D`-fold strong product `C_n^{⊠D}`. -/
def HasCycleStrongPowIndep (n D M : Nat) : Prop :=
  ∃ enc : Fin M → (Fin D → Fin n),
    ∀ i j : Fin M, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (enc i t) (enc j t))

private def Close (n r a b : Nat) : Prop :=
  (a ≤ b ∧ b - a ≤ r) ∨ (b ≤ a ∧ a - b ≤ r) ∨
  (a ≤ b ∧ a + n - b ≤ r) ∨ (b ≤ a ∧ b + n - a ≤ r)

private theorem close_symm {n r a b : Nat} (h : Close n r a b) : Close n r b a := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

private theorem cycleNear_implies_close {n : Nat} (a b : Fin n) (h : CycleNear n a b) :
    Close n 1 a.val b.val := by
  have ha := a.isLt; have hb := b.isLt
  rcases h with h1 | h2 | h3
  · exact Or.inl ⟨by omega, by omega⟩
  · by_cases hlt : a.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h2; exact Or.inl ⟨by omega, by omega⟩
    · have h0 : a.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h2; exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · by_cases hlt : b.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at h3; exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have h0 : b.val + 1 = n := by omega
      rw [h0, Nat.mod_self] at h3; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))

private theorem close_iff_signed {n r a b : Nat} (ha : a < n) (hb : b < n) :
    Close n r a b ↔
    ∃ d : Int, - (r : Int) ≤ d ∧ d ≤ (r : Int) ∧
      ((a : Int) - (b : Int) = d ∨ (a : Int) - (b : Int) = d + (n : Int) ∨ (a : Int) - (b : Int) = d - (n : Int)) := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) - (b : Int), by omega, by omega, Or.inl rfl⟩
    · exact ⟨(a : Int) + (n : Int) - (b : Int), by omega, by omega, Or.inr (Or.inr (by omega))⟩
    · exact ⟨(a : Int) - (b : Int) - (n : Int), by omega, by omega, Or.inr (Or.inl (by omega))⟩
  · rintro ⟨d, hd1, hd2, h1 | h2 | h3⟩
    · by_cases hab : a ≤ b
      · exact Or.inl ⟨hab, by omega⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · by_cases hba : b ≤ a
      · exact Or.inr (Or.inr (Or.inr ⟨hba, by omega⟩))
      · exact Or.inl ⟨by omega, by omega⟩
    · by_cases hab : a ≤ b
      · exact Or.inr (Or.inr (Or.inl ⟨hab, by omega⟩))
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

private theorem syndrome_close_and_unique {n a1 a2 t1 t2 : Nat} (hn : 9 ≤ n)
    (ha1 : a1 < n) (ha2 : a2 < n) (ht1 : t1 < n) (ht2 : t2 < n)
    (hc0 : Close n 1 a1 a2)
    (hc1 : Close n 1 ((2 * a1 + t1) % n) ((2 * a2 + t2) % n)) :
    Close n 3 t1 t2 ∧ (t1 = t2 → a1 = a2) := by
  obtain ⟨da, hda1, hda2, hda⟩ := (close_iff_signed ha1 ha2).mp hc0
  obtain ⟨ds, hds1, hds2, hds⟩ := (close_iff_signed (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))).mp hc1
  let s1 := (2 * a1 + t1) % n; let s2 := (2 * a2 + t2) % n
  have hq1 : ((2 * a1 + t1 : Nat) : Int) = (s1 : Int) + (n : Int) * (((2 * a1 + t1) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a1 + t1) n; dsimp only [s1]; omega
  have hq2 : ((2 * a2 + t2 : Nat) : Int) = (s2 : Int) + (n : Int) * (((2 * a2 + t2) / n : Nat) : Int) := by
    have := Nat.div_add_mod (2 * a2 + t2) n; dsimp only [s2]; omega
  have hka : ∃ ka : Int, (a1 : Int) - (a2 : Int) = da + ka * (n : Int) := by
    rcases hda with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  have hks : ∃ ks : Int, (s1 : Int) - (s2 : Int) = ds + ks * (n : Int) := by
    rcases hds with h | h | h
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨-1, by omega⟩
  obtain ⟨ka, hka⟩ := hka; obtain ⟨ks, hks⟩ := hks
  let K : Int := ks + (((2 * a1 + t1) / n : Nat) : Int) - (((2 * a2 + t2) / n : Nat) : Int) - 2 * ka
  have hdiff : (t1 : Int) - (t2 : Int) = (ds - 2 * da) + K * (n : Int) := by
    dsimp only [K]; simp only [Int.natCast_add, Int.natCast_mul] at hq1 hq2; grind
  have hdt1 : -(3 : Int) ≤ ds - 2 * da := by omega
  have hdt2 : ds - 2 * da ≤ (3 : Int) := by omega
  have hKrange : K = -1 ∨ K = 0 ∨ K = 1 := by
    have hlo : -((n : Int) - 1) ≤ (t1 : Int) - (t2 : Int) := by omega
    have hhi : (t1 : Int) - (t2 : Int) ≤ (n : Int) - 1 := by omega
    have hnI : (9 : Int) ≤ (n : Int) := by omega
    by_cases hK2 : 2 ≤ K
    · have : 2 * (n : Int) ≤ K * (n : Int) := Int.mul_le_mul_of_nonneg_right hK2 (by omega)
      omega
    · by_cases hKm2 : K ≤ -2
      · have : K * (n : Int) ≤ (-2) * (n : Int) := Int.mul_le_mul_of_nonneg_right hKm2 (by omega)
        omega
      · omega
  refine ⟨(close_iff_signed ht1 ht2).mpr ⟨ds - 2 * da, hdt1, hdt2, ?_⟩, ?_⟩
  · rcases hKrange with h | h | h <;> rw [h] at hdiff
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
  · intro hteq
    subst hteq
    rw [Int.sub_self] at hdiff
    have hK0 : K = 0 := by rcases hKrange with h | h | h <;> (rw [h] at hdiff; omega)
    rw [hK0, Int.zero_mul, Int.add_zero] at hdiff
    have hda0 : da = 0 := by omega
    rw [hda0, Int.zero_add] at hka
    have hka0 : ka = 0 := by
      have hnI : (9 : Int) ≤ (n : Int) := by omega
      by_cases h1 : 1 ≤ ka
      · have := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ n); omega
      · by_cases h2 : ka ≤ -1
        · have := Int.mul_le_mul_of_nonneg_right h2 (by omega : (0 : Int) ≤ n); omega
        · omega
    rw [hka0, Int.zero_mul] at hka; omega

private def Wide (n M s : Nat) : Prop := 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M

private theorem rounded_apart {n M r s : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hr : r < M) (hs : s < M) (hw : Wide n M s) :
    ¬ Close n 3 (n * r / M) (n * ((r + s) % M) / M) := by
  have ha_lo := Nat.div_mul_le_self (n * r) M
  have ha_hi : n * r < (n * r / M + 1) * M := by
    have := Nat.div_add_mod (n * r) M; have := Nat.mod_lt (n * r) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * r / M) M]; omega
  have hb_lo := Nat.div_mul_le_self (n * ((r + s) % M)) M
  have hb_hi : n * ((r + s) % M) < (n * ((r + s) % M) / M + 1) * M := by
    have := Nat.div_add_mod (n * ((r + s) % M)) M; have := Nat.mod_lt (n * ((r + s) % M)) hM
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n * ((r + s) % M) / M) M]; omega
  rcases hw with ⟨hw1, hw2⟩
  generalize n * r / M = a at ha_lo ha_hi ⊢
  generalize n * ((r + s) % M) / M = b at hb_lo hb_hi ⊢
  unfold Close
  by_cases hwrap : r + s < M
  · rw [Nat.mod_eq_of_lt hwrap, Nat.mul_add] at hb_lo hb_hi
    have h_ab : a + 4 ≤ b := by
      cases Nat.lt_or_ge b (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    have h_ba : b + 4 ≤ a + n := by
      cases Nat.lt_or_ge (a + n) (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + n - 3) * M ≤ b * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (a + n - 3) * M = (a + 1) * M + (n - 4) * M := by rw [← Nat.add_mul]; congr 1; omega
        omega
    omega
  · have hmod : (r + s) % M = r + s - M := by
      calc (r + s) % M = ((r + s - M) + M) % M := congrArg (· % M) (by omega)
        _ = (r + s - M) % M := Nat.add_mod_right _ M
        _ = r + s - M := Nat.mod_eq_of_lt (by omega)
    rw [hmod] at hb_lo hb_hi
    have hdist : n * (r + s - M) + n * M = n * r + n * s := by
      rw [← Nat.mul_add, show (r + s - M) + M = r + s by omega, Nat.mul_add]
    have h_ba : b + 4 ≤ a := by
      cases Nat.lt_or_ge a (b + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (a + 1) * M + (n - 4) * M = (a + n - 3) * M := by rw [← Nat.add_mul]; congr 1; omega
        have h2 : (a + n - 3) * M ≤ (b + n) * M := Nat.mul_le_mul_right M (by omega)
        have h3 : (b + n) * M = b * M + n * M := Nat.add_mul b n M; omega
    have h_ab : a + 4 ≤ b + n := by
      cases Nat.lt_or_ge (b + n) (a + 4) with
      | inr h => exact h
      | inl hlt =>
        exfalso
        have h1 : (b + 1 + n) * M ≤ (a + 4) * M := Nat.mul_le_mul_right M (by omega)
        have h2 : (b + 1 + n) * M = (b + 1) * M + n * M := Nat.add_mul (b + 1) n M
        have h3 : (a + 4) * M = a * M + 4 * M := Nat.add_mul a 4 M; omega
    omega

private theorem cyclic_quotient_packing_d8 {n M : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (c : Fin 4 → Nat)
    (hcov : ∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  have hn_pos : 0 < n := by omega
  let tag : Nat → Fin 4 → Nat := fun i k => n * ((c k * i) % M) / M
  have htag_lt : ∀ i k, tag i k < n := fun i k =>
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm M n]; exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hM) hn_pos)
  let seed : Fin (M * n ^ 4) → Nat := fun m => m.val / n ^ 4
  let digit : Fin (M * n ^ 4) → Fin 4 → Nat := fun m k => (m.val / n ^ k.val) % n
  let enc : Fin (M * n ^ 4) → (Fin 8 → Fin n) := fun m j =>
    let k : Fin 4 := ⟨j.val / 2, by have := j.isLt; omega⟩
    if j.val % 2 = 0 then ⟨digit m k, Nat.mod_lt _ hn_pos⟩
    else ⟨(2 * digit m k + tag (seed m) k) % n, Nat.mod_lt _ hn_pos⟩
  refine ⟨enc, fun m1 m2 hne hall => ?_⟩
  have hseed1 : seed m1 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m1.isLt (Nat.mul_comm M (n ^ 4)))
  have hseed2 : seed m2 < M := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq m2.isLt (Nat.mul_comm M (n ^ 4)))
  have hblock : ∀ k : Fin 4,
      Close n 3 (tag (seed m1) k) (tag (seed m2) k) ∧
      (tag (seed m1) k = tag (seed m2) k → digit m1 k = digit m2 k) := by
    intro k; have hk := k.isLt
    have hc0 := cycleNear_implies_close _ _ (hall ⟨2 * k.val, by omega⟩)
    have hc1 := cycleNear_implies_close _ _ (hall ⟨2 * k.val + 1, by omega⟩)
    dsimp only [enc] at hc0 hc1
    have hev : (2 * k.val) % 2 = 0 := by omega
    have hod : ¬ ((2 * k.val + 1) % 2 = 0) := by omega
    have hd0 : (⟨(2 * k.val) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    have hd1 : (⟨(2 * k.val + 1) / 2, by omega⟩ : Fin 4) = k := Fin.ext (by dsimp only; omega)
    simp only [hev, ↓reduceIte, hod] at hc0 hc1; rw [hd0] at hc0; rw [hd1] at hc1
    exact syndrome_close_and_unique hn (Nat.mod_lt _ hn_pos) (Nat.mod_lt _ hn_pos)
      (htag_lt _ k) (htag_lt _ k) hc0 hc1
  by_cases hseq : seed m1 = seed m2
  · have hd0 := (hblock ⟨0, by decide⟩).2 (by rw [hseq])
    have hd1 := (hblock ⟨1, by decide⟩).2 (by rw [hseq])
    have hd2 := (hblock ⟨2, by decide⟩).2 (by rw [hseq])
    have hd3 := (hblock ⟨3, by decide⟩).2 (by rw [hseq])
    dsimp only [digit, seed] at hd0 hd1 hd2 hd3 hseq
    simp only [Nat.pow_zero, Nat.div_one, Nat.pow_one] at hd0 hd1
    have hexp : ∀ x : Nat,
        x = (x % n) + n * ((x / n % n) + n * ((x / n ^ 2 % n) + n * ((x / n ^ 3 % n) + n * (x / n ^ 4)))) := by
      intro x
      have e2 : x / n ^ 2 = x / n / n := by rw [Nat.pow_two, Nat.div_div_eq_div_mul]
      have e3 : x / n ^ 3 = x / n / n / n := by rw [show n ^ 3 = n ^ 2 * n from rfl, ← Nat.div_div_eq_div_mul, e2]
      have e4 : x / n ^ 4 = x / n / n / n / n := by rw [show n ^ 4 = n ^ 3 * n from rfl, ← Nat.div_div_eq_div_mul, e3]
      rw [e2, e3, e4]
      have h4 : (x / n / n / n % n) + n * (x / n / n / n / n) = x / n / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h3 : (x / n / n % n) + n * (x / n / n / n) = x / n / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h2 : (x / n % n) + n * (x / n / n) = x / n := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      have h1 : (x % n) + n * (x / n) = x := by rw [Nat.add_comm]; exact Nat.div_add_mod _ n
      rw [h4, h3, h2, h1]
    exact hne (Fin.ext (by rw [hexp m1.val, hexp m2.val, hd0, hd1, hd2, hd3, hseq]))
  · have hsep : ∀ i j : Nat, i < j → j < M → ∃ k : Fin 4, ¬ Close n 3 (tag i k) (tag j k) := by
      intro i j hij hjM
      obtain ⟨k, hk⟩ := hcov ⟨j - i, by omega⟩ (by dsimp only; omega)
      refine ⟨k, ?_⟩
      have hadd : (c k * j) % M = ((c k * i) % M + (c k * (j - i)) % M) % M := by
        calc (c k * j) % M = (c k * (i + (j - i))) % M := by congr 2; omega
          _ = ((c k * i) % M + (c k * (j - i)) % M) % M := by rw [Nat.mul_add, Nat.add_mod]
      dsimp only [tag]; rw [hadd]
      exact rounded_apart hn hM (Nat.mod_lt _ hM) (Nat.mod_lt _ hM) hk
    rcases Nat.lt_trichotomy (seed m1) (seed m2) with hlt | heq | hgt
    · obtain ⟨k, hnot⟩ := hsep (seed m1) (seed m2) hlt hseed2; exact hnot (hblock k).1
    · exact hseq heq
    · obtain ⟨k, hnot⟩ := hsep (seed m2) (seed m1) hgt hseed1; exact hnot (close_symm (hblock k).1)

def checkWideOne (n M c1 c2 c3 d : Nat) : Bool :=
  let ok (c : Nat) : Bool :=
    let s := (c * d) % M
    4 * M ≤ n * s && n * s ≤ (n - 4) * M
  ok c1 || ok c2 || ok c3

def checkWideTree (n M c1 c2 c3 lim : Nat) : Nat → Nat → Bool
  | 0, lo => if lim < lo then true else checkWideOne n M c1 c2 c3 lo
  | depth + 1, lo =>
      if lim < lo then true
      else
        checkWideTree n M c1 c2 c3 lim depth lo &&
        checkWideTree n M c1 c2 c3 lim depth (lo + 2 ^ depth)

private theorem wide_neg_symm {n M c d : Nat} (hn : 9 ≤ n) (hM : 0 < M) (hd : d < M)
    (hw : Wide n M ((c * d) % M)) : Wide n M ((c * (M - d)) % M) := by
  let s := (c * d) % M
  have hs_pos : 0 < s := by
    unfold Wide at hw; by_cases h0 : s = 0
    · dsimp only [s] at h0; rw [h0, Nat.mul_zero] at hw; omega
    · omega
  have hs_lt : s < M := Nat.mod_lt _ hM
  have hmod_neg : (c * (M - d)) % M = M - s := by
    have hsum : c * (M - d) + c * d = c * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have hq := Nat.div_add_mod (c * d) M
    have hdiv_lt : c * d / M < c := by
      cases Nat.lt_or_ge (c * d / M) c with
      | inl h => exact h
      | inr h =>
        exfalso
        have h1 : c * M ≤ (c * d / M) * M := Nat.mul_le_mul_right M h
        have h2 : M * (c * d / M) = (c * d / M) * M := Nat.mul_comm M _
        have h3 : c * d ≤ c * M := Nat.mul_le_mul_left c (by omega)
        omega
    have h1 : (c - c * d / M - 1) * M + M + M * (c * d / M) = c * M := by
      have ha : (c - c * d / M - 1) * M + M = (c - c * d / M) * M := by
        rw [show (c - c * d / M - 1) * M + M = ((c - c * d / M - 1) + 1) * M by rw [Nat.add_mul, Nat.one_mul],
            show (c - c * d / M - 1) + 1 = c - c * d / M by omega]
      rw [ha, Nat.mul_comm M (c * d / M), ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hrew : c * (M - d) = (M - s) + (c - c * d / M - 1) * M := by dsimp only [s] at hq ⊢; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod_neg]; unfold Wide at hw ⊢
  change 4 * M ≤ n * s ∧ n * s ≤ (n - 4) * M at hw
  have hns : n * (M - s) + n * s = n * M := by rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have h4 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
  omega

private theorem checkWideTree_sound (n M c1 c2 c3 lim : Nat) :
    ∀ (depth lo : Nat), checkWideTree n M c1 c2 c3 lim depth lo = true →
    ∀ d : Nat, d ≤ lim → lo ≤ d → d < lo + 2 ^ depth →
      ∃ k : Fin 4, Wide n M (([1, c1, c2, c3][k.val]! * d) % M) := by
  intro depth; induction depth with
  | zero =>
    intro lo hchk d hdlim hlo hdhi
    have hdeq : d = lo := by simp at hdhi; omega
    subst hdeq
    unfold checkWideTree at hchk
    have hnot : ¬ (lim < d) := by omega
    simp only [hnot, ↓reduceIte, checkWideOne, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with (h1 | h2) | h3
    · exact ⟨⟨1, by decide⟩, h1⟩
    · exact ⟨⟨2, by decide⟩, h2⟩
    · exact ⟨⟨3, by decide⟩, h3⟩
  | succ depth ih =>
    intro lo hchk d hdlim hlo hdhi
    unfold checkWideTree at hchk
    have hnot : ¬ (lim < lo) := by omega
    simp only [hnot, ↓reduceIte, Bool.and_eq_true] at hchk
    have hpow : 2 ^ (depth + 1) = 2 ^ depth + 2 ^ depth := by rw [Nat.pow_succ]; omega
    by_cases hlt : d < lo + 2 ^ depth
    · exact ih lo hchk.1 d hdlim hlo hlt
    · exact ih (lo + 2 ^ depth) hchk.2 d hdlim (by omega) (by omega)

theorem packing_d8_of_sym {n M c1 c2 c3 lim : Nat} (hn : 9 ≤ n) (hM : 0 < M)
    (hlim : 4 * M ≤ n * (lim + 1)) (hlim14 : lim < 1 + 2 ^ 14)
    (hchk : checkWideTree n M c1 c2 c3 lim 14 1 = true) :
    HasCycleStrongPowIndep n 8 (M * n ^ 4) := by
  apply cyclic_quotient_packing_d8 hn hM (fun k => [1, c1, c2, c3][k.val]!)
  intro d hne; have hdlt := d.isLt
  by_cases hmid : 4 * M ≤ n * d.val ∧ n * d.val ≤ (n - 4) * M
  · refine ⟨⟨0, by decide⟩, ?_⟩
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
               Nat.one_mul, Nat.mod_eq_of_lt hdlt]; exact hmid
  · by_cases hlo : n * d.val < 4 * M
    · have hdle : d.val ≤ lim := by
        cases Nat.lt_or_ge lim d.val with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * d.val := Nat.mul_le_mul_left n hgt; omega
      exact checkWideTree_sound n M c1 c2 c3 lim 14 1 hchk d.val hdle (by omega) (by omega)
    · let e := M - d.val
      have hne_lt : n * e < 4 * M := by
        have h1 : n * e + n * d.val = n * M := by rw [← Nat.mul_add, show e + d.val = M by dsimp only [e]; omega]
        have h2 : 4 * M + (n - 4) * M = n * M := by rw [← Nat.add_mul, show 4 + (n - 4) = n by omega]
        omega
      have hele : e ≤ lim := by
        cases Nat.lt_or_ge lim e with
        | inr h => exact h
        | inl hgt => exfalso; have : n * (lim + 1) ≤ n * e := Nat.mul_le_mul_left n hgt; omega
      obtain ⟨k, hk⟩ := checkWideTree_sound n M c1 c2 c3 lim 14 1 hchk e hele (by dsimp only [e]; omega) (by omega)
      refine ⟨k, ?_⟩
      have he_eq : M - e = d.val := by dsimp only [e]; omega
      have hsym := wide_neg_symm hn hM (show e < M by dsimp only [e]; omega) hk
      rwa [he_eq] at hsym

/-- **CROWN THEOREM 7B — NINE CONSECUTIVE `D = 8` SHANNON CAPACITY RECORDS PAST `C_83` THROUGH `C_101`:** -/
theorem c85_shannon_d8_record :
    HasCycleStrongPowIndep 85 8 10389333791875 ∧ 42371463282478 ^ 8 ≤ 10389333791875 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 85) (M := 199027) (c1 := 21) (c2 := 446) (c3 := 9366) (lim := 9365)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c87_shannon_d8_record :
    HasCycleStrongPowIndep 87 8 11932196841558 ∧ 43111193998199 ^ 8 ≤ 11932196841558 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 87) (M := 208278) (c1 := 21) (c2 := 456) (c3 := 9576) (lim := 9575)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c89_shannon_d8_record :
    HasCycleStrongPowIndep 89 8 15018296516965 ∧ 44368789926743 ^ 8 ≤ 15018296516965 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 89) (M := 239365) (c1 := 22) (c2 := 489) (c3 := 10764) (lim := 10757)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c91_shannon_d8_record :
    HasCycleStrongPowIndep 91 8 17160883990250 ∧ 45114635921575 ^ 8 ≤ 17160883990250 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 91) (M := 250250) (c1 := 22) (c2 := 500) (c3 := 11000) (lim := 10999)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c93_shannon_d8_record :
    HasCycleStrongPowIndep 93 8 21361073976756 ∧ 46366347470804 ^ 8 ≤ 21361073976756 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 93) (M := 285556) (c1 := 23) (c2 := 534) (c3 := 12294) (lim := 12281)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c95_shannon_d8_record :
    HasCycleStrongPowIndep 95 8 24292811807500 ∧ 47117769494344 ^ 8 ≤ 24292811807500 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 95) (M := 298252) (c1 := 23) (c2 := 546) (c3 := 12558) (lim := 12557)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c97_shannon_d8_record :
    HasCycleStrongPowIndep 97 8 29986992177444 ∧ 48374513825692 ^ 8 ≤ 29986992177444 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 97) (M := 338724) (c1 := 24) (c2 := 582) (c3 := 13968) (lim := 13967)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c99_shannon_d8_record :
    HasCycleStrongPowIndep 99 8 33893285378436 ∧ 49120661703369 ^ 8 ≤ 33893285378436 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 99) (M := 352836) (c1 := 24) (c2 := 594) (c3 := 14256) (lim := 14255)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

theorem c101_shannon_d8_record :
    HasCycleStrongPowIndep 101 8 41449130805518 ∧ 50372027115450 ^ 8 ≤ 41449130805518 * (10 ^ 12) ^ 8 :=
  ⟨packing_d8_of_sym (n := 101) (M := 398318) (c1 := 25) (c2 := 631) (c3 := 15775) (lim := 15774)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel), by decide +kernel⟩

/-- Bundled Pillar 7 Crown: 13 Exact Paley–Sárközy Closures (`557..701`) + 9 `D = 8` Shannon Records (`C_85..C_101`). -/
theorem pillar7_paley701_and_shannon_c101_master :
    (∀ A, IsSqDiffFree 557 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 569 A → A.length ≤ 9) ∧
    (∀ A, IsSqDiffFree 577 A → A.length ≤ 10) ∧
    (∀ A, IsSqDiffFree 593 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 601 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 613 A → A.length ≤ 12) ∧
    (∀ A, IsSqDiffFree 617 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 641 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 653 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 661 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 673 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 677 A → A.length ≤ 11) ∧
    (∀ A, IsSqDiffFree 701 A → A.length ≤ 10) ∧
    HasCycleStrongPowIndep 85 8 10389333791875 ∧
    HasCycleStrongPowIndep 87 8 11932196841558 ∧
    HasCycleStrongPowIndep 89 8 15018296516965 ∧
    HasCycleStrongPowIndep 91 8 17160883990250 ∧
    HasCycleStrongPowIndep 93 8 21361073976756 ∧
    HasCycleStrongPowIndep 95 8 24292811807500 ∧
    HasCycleStrongPowIndep 97 8 29986992177444 ∧
    HasCycleStrongPowIndep 99 8 33893285378436 ∧
    HasCycleStrongPowIndep 101 8 41449130805518 :=
  ⟨paley_sarkozy_557_exact.2, paley_sarkozy_569_exact.2, paley_sarkozy_577_exact.2,
   paley_sarkozy_593_exact.2, paley_sarkozy_601_exact.2, paley_sarkozy_613_exact.2,
   paley_sarkozy_617_exact.2, paley_sarkozy_641_exact.2, paley_sarkozy_653_exact.2,
   paley_sarkozy_661_exact.2, paley_sarkozy_673_exact.2, paley_sarkozy_677_exact.2,
   paley_sarkozy_701_exact.2,
   c85_shannon_d8_record.1, c87_shannon_d8_record.1, c89_shannon_d8_record.1,
   c91_shannon_d8_record.1, c93_shannon_d8_record.1, c95_shannon_d8_record.1,
   c97_shannon_d8_record.1, c99_shannon_d8_record.1, c101_shannon_d8_record.1⟩

end RothFrontier.Paley701Shannon
