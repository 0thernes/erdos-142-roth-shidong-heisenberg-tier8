/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Pillar 4 (`HeisenbergExactF5AndPencil.lean`):
Four World-First Pure-Kernel Non-Abelian Heisenberg Extremal Theorems:
1. **CROWN THEOREM 4A — Universal All-Odd-Prime Non-Abelian Pencil Upper Bound (`∀ p` odd prime):**
   For EVERY odd prime `p` (`OddFieldMod p`) and ANY plane cap `R` (`∀ B, Is3APFreePlane p B → |B| ≤ R`):
     `r_3^{prog}(Heis_3(𝔽_p)) ≤ max (p * p) ((p + 1) * R - 2 * p)`,
   paired with the universal anisotropic quadratic-graph lower bound `r_3^{prog}(Heis_3(𝔽_p)) ≥ p^2`.
2. **CROWN THEOREM 4B — World-First Pure-Kernel Exact `r_3^{prog}(Heis_3(𝔽_5)) = 25` (`|G| = 125`):**
   Closes `0TH-2026-085`'s open `[25, 30]` gap via Crown 4A (`≤ 6·6 - 10 = 26`) + complete
   `enumIndep` 50-set classification of size-6 3-AP-free sets in `𝔽_5²` containing `{0, 1}` +
   vertical-shear normalization (`10 × 10 = 100` pairs, `886` total states, `0` survivors!).
3. **CROWN THEOREM 4C — World-First Non-Abelian Heisenberg Phase Inversion
   `r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25 = r_3^{prog}(Heis_3(𝔽_5))`:**
   Proves that the order-27 separation `r_3^{eq}(Heis_3(𝔽_3)) = 10 > 9 = r_3^{prog}(Heis_3(𝔽_3))`
   **STRICTLY INVERTS** at the very next prime `p = 5` (`|Heis_3(𝔽_5)| = 125`), via transitive
   automorphism normalization to `(1, 0, 0)`, exact 5-component partition (`|A ∩ H_0| ≤ 6`,
   `|A ∩ Comp_k| ≤ 4`), `φ_b` component-transitivity, vertical-shear reduction (`7 × 35 = 245`
   pairs, `410` triples → `0` quads!), plus an explicit verified size-16 `Eq3APFreeHeis 5` witness!
4. **CROWN THEOREM 4D — Exact `r_3(𝔽_7²) = 10` & `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66` (`|G| = 343`):**
   Certifies exact `r_3(𝔽_7²) = 10` (explicit size-10 witness + 5,333-node row/col-capped
   refutation tree `F7CertData.f7RefuteTree`), immediately yielding `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66`
   via Crown 4A!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/
import RothFrontier.F7CertData

namespace RothFrontier.Heisenberg

/-! ### Part 1: Finite Heisenberg Group `Heis_3(𝔽_p)` & Counting Helpers (All Odd Primes `p`) -/

def cardRange (N : Nat) (A : Nat → Bool) : Nat :=
  ((List.range N).filter A).length

def sumNat (l : List Nat) (f : Nat → Nat) : Nat :=
  l.foldl (fun acc x => acc + f x) 0

private theorem sumNat_cons (a : Nat) (l : List Nat) (f : Nat → Nat) :
    sumNat (a :: l) f = f a + sumNat l f := by
  have gen : ∀ (init : Nat) (xs : List Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
    intro init xs; induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x)]; omega
  unfold sumNat; simp only [List.foldl_cons, Nat.zero_add]; rw [gen (f a) l]

private theorem sumNat_add (l : List Nat) (f g : Nat → Nat) :
    sumNat l (fun x => f x + g x) = sumNat l f + sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega

private theorem sumNat_le (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    sumNat l f ≤ sumNat l g := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    rw [sumNat_cons, sumNat_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumNat_const (l : List Nat) (c : Nat) : sumNat l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [sumNat]
  | cons a t ih => rw [sumNat_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem and_one_or (x y : Nat) : (x ||| y) &&& 1 = (x &&& 1) ||| (y &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> cases (1 : Nat).testBit k <;> rfl

private theorem and_one_and (x y : Nat) : (x &&& y) &&& 1 = (x &&& 1) &&& (y &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> cases (1 : Nat).testBit k <;> rfl

private theorem nat_pow_even_sub {x v : Nat} (h : v < x) :
    2 ^ (x - v) = 2 * 2 ^ (x - v - 1) := by
  rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega

private theorem sumNat_range_mul (k m : Nat) (f : Nat → Nat) :
    sumNat (List.range (k * m)) f =
    sumNat (List.range k) (fun i => sumNat (List.range m) (fun j => f (i * m + j))) := by
  have happ : ∀ l1 l2 g, sumNat (l1 ++ l2) g = sumNat l1 g + sumNat l2 g := by
    intro l1 l2 g; induction l1 with
    | nil => simp [sumNat]
    | cons a t ih1 => rw [List.cons_append, sumNat_cons, sumNat_cons, ih1]; omega
  have hmap : ∀ l g h, sumNat (l.map g) h = sumNat l (fun x => h (g x)) := by
    intro l g h; induction l with
    | nil => rfl
    | cons a t ih1 => rw [List.map_cons, sumNat_cons, sumNat_cons, ih1]
  have hgen : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (fun j => a + j) := by
    intro a b; induction b with
    | zero => simp
    | succ b ihb =>
      rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ihb, List.range_succ,
          List.map_append, List.map_singleton, List.append_assoc]
  induction k with
  | zero => simp [sumNat]
  | succ k ih =>
    rw [Nat.succ_mul, hgen (k * m) m, happ, ih, hmap, List.range_succ, happ, sumNat_cons,
        show sumNat [] (fun i => sumNat (List.range m) (fun j => f (i * m + j))) = 0 from rfl, Nat.add_zero]

private theorem sumNat_congr (l : List Nat) (f g : Nat → Nat) (h : ∀ x ∈ l, f x = g x) :
    sumNat l f = sumNat l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [sumNat_cons, sumNat_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem cardRange_eq_sumNat (N : Nat) (A : Nat → Bool) :
    cardRange N A = sumNat (List.range N) (fun x => if A x then 1 else 0) := by
  have gen : ∀ l : List Nat, (l.filter A).length = sumNat l (fun x => if A x then 1 else 0) := by
    intro l; induction l with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons, sumNat_cons]
      cases A a <;> simp [ih] <;> omega
  exact gen (List.range N)

private theorem list_nodup_subset_len {l₁ l₂ : List Nat} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

private theorem nodup_filter_list (p : Nat → Bool) {l : List Nat} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

private theorem cardRange_bijection (N : Nat) (f g : Nat → Nat) (A : Nat → Bool)
    (hf_lt : ∀ x, x < N → f x < N) (hg_lt : ∀ y, y < N → g y < N)
    (hfg : ∀ y, y < N → f (g y) = y) (hgf : ∀ x, x < N → g (f x) = x) :
    cardRange N (fun x => A (f x)) = cardRange N A := by
  unfold cardRange
  have h1 : (((List.range N).filter (fun x => A (f x))).map f).Nodup := by
    have hnd := nodup_filter_list (fun x => A (f x)) (@List.nodup_range N)
    have hinj : ∀ x ∈ (List.range N).filter (fun x => A (f x)),
        ∀ y ∈ (List.range N).filter (fun x => A (f x)), f x = f y → x = y := fun x hx y hy heq => by
      have hxlt := List.mem_range.mp (List.mem_filter.mp hx).1
      have hylt := List.mem_range.mp (List.mem_filter.mp hy).1
      rw [← hgf x hxlt, ← hgf y hylt, heq]
    have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → (l.map f).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hnd' hinj'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy h => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
        exact hnd'.1 (hinj' y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy ▸ hy)
    exact aux _ hnd hinj
  have hle1 : ((List.range N).filter (fun x => A (f x))).length ≤ ((List.range N).filter A).length := by
    rw [← List.length_map (f := f)]
    refine list_nodup_subset_len h1 (fun y hy => ?_)
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    rw [List.mem_filter, List.mem_range] at hx ⊢
    exact ⟨hf_lt x hx.1, hx.2⟩
  have h2 : (((List.range N).filter A).map g).Nodup := by
    have hnd := nodup_filter_list A (@List.nodup_range N)
    have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, g x = g y → x = y) → (l.map g).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons a t ih =>
        intro hnd' hinj'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy h => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
        rcases List.mem_map.mp hm with ⟨y, hy, hgy⟩
        exact hnd'.1 (hinj' y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hgy ▸ hy)
    refine aux _ hnd (fun x hx y hy heq => ?_)
    have hxlt := List.mem_range.mp (List.mem_filter.mp hx).1
    have hylt := List.mem_range.mp (List.mem_filter.mp hy).1
    rw [← hfg x hxlt, ← hfg y hylt, heq]
  have hle2 : ((List.range N).filter A).length ≤ ((List.range N).filter (fun x => A (f x))).length := by
    rw [← List.length_map (f := g)]
    refine list_nodup_subset_len h2 (fun x hx => ?_)
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    rw [List.mem_filter, List.mem_range] at hy ⊢
    exact ⟨hg_lt y hy.1, by rw [hfg y hy.1]; exact hy.2⟩
  omega

/-- Element of `Heis_3(𝔽_p)` encoded as `x*p^2 + y*p + z < p^3`. -/
def heisIdx (p x y z : Nat) : Nat := (x % p) * (p * p) + (y % p) * p + (z % p)
def heisX (p v : Nat) : Nat := v / (p * p)
def heisY (p v : Nat) : Nat := (v / p) % p
def heisZ (p v : Nat) : Nat := v % p

def heisMul (p u v : Nat) : Nat :=
  let x1 := heisX p u; let y1 := heisY p u; let z1 := heisZ p u
  let x2 := heisX p v; let y2 := heisY p v; let z2 := heisZ p v
  heisIdx p (x1 + x2) (y1 + y2) (z1 + z2 + x1 * y2)

def heisInv (p u : Nat) : Nat :=
  let x := heisX p u; let y := heisY p u; let z := heisZ p u
  heisIdx p (p - x % p) (p - y % p) (p - z % p + x * y)

/-- Progression-based 3-AP-freeness in `Heis_3(𝔽_p)`: no `g, h < p^3`, `h ≠ 0` with `g, gh, gh^2 ∈ A`. -/
def Prog3APFreeHeis (p : Nat) (A : Nat → Bool) : Prop :=
  ∀ g h : Nat, g < p * p * p → h < p * p * p → h ≠ 0 →
    ¬ (A g = true ∧ A (heisMul p g h) = true ∧ A (heisMul p (heisMul p g h) h) = true)

/-- Equation-based 3-AP-freeness in `Heis_3(𝔽_p)`: no distinct `x, y, z < p^3` in `A` with `x * z = y^2`. -/
def Eq3APFreeHeis (p : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < p * p * p → y < p * p * p → z < p * p * p →
    x ≠ y → x ≠ z → y ≠ z → heisMul p x z = heisMul p y y →
    ¬ (A x = true ∧ A y = true ∧ A z = true)

/-- 3-AP-freeness in the finite plane `𝔽_p²` encoded as `x * p + y < p^2`. -/
def Is3APFreePlane (p : Nat) (B : Nat → Bool) : Prop :=
  ∀ a b c : Nat, a < p * p → b < p * p → c < p * p →
    a ≠ b → b ≠ c → a ≠ c →
    (a / p + c / p) % p = (2 * (b / p)) % p →
    (a % p + c % p) % p = (2 * (b % p)) % p →
    ¬ (B a = true ∧ B b = true ∧ B c = true)

/-- Prime-field modulus predicate (`p ≥ 3`, odd, integral domain mod `p`). -/
def OddFieldMod (p : Nat) : Prop :=
  3 ≤ p ∧ p % 2 = 1 ∧ ∀ a b : Nat, (a * b) % p = 0 → a % p = 0 ∨ b % p = 0

/-- Anisotropic quadratic graph `S_d = {(x, y, z) : 2z ≡ x^2 - d y^2 + xy (mod p)}`. -/
def heisQuadSet (p d : Nat) (v : Nat) : Bool :=
  let x := heisX p v; let y := heisY p v; let z := heisZ p v
  decide ((2 * z) % p = (x * x + (p - d) * (y * y) + x * y) % p)

private theorem heisIdx_lt {p : Nat} (hp : 0 < p) (x y z : Nat) : heisIdx p x y z < p * p * p := by
  unfold heisIdx
  have hx : x % p < p := Nat.mod_lt x hp
  have hy : y % p < p := Nat.mod_lt y hp
  have hz : z % p < p := Nat.mod_lt z hp
  have h1 : (y % p) * p + z % p < p * p := by
    have ha : (y % p) * p + z % p < (y % p) * p + p := Nat.add_lt_add_left hz _
    have hb : (y % p) * p + p = (y % p + 1) * p := (Nat.succ_mul _ _).symm
    have hc : (y % p + 1) * p ≤ p * p := Nat.mul_le_mul_right p hy
    omega
  have h2 : (x % p) * (p * p) + (p * p) = (x % p + 1) * (p * p) := (Nat.succ_mul _ _).symm
  have h3 : (x % p + 1) * (p * p) ≤ p * (p * p) := Nat.mul_le_mul_right (p * p) hx
  have h4 : p * (p * p) = p * p * p := (Nat.mul_assoc p p p).symm
  omega

private theorem heis_coords_idx {p : Nat} (hp : 0 < p) (x y z : Nat) :
    heisX p (heisIdx p x y z) = x % p ∧
    heisY p (heisIdx p x y z) = y % p ∧
    heisZ p (heisIdx p x y z) = z % p := by
  have hylt : y % p < p := Nat.mod_lt y hp
  have hzlt : z % p < p := Nat.mod_lt z hp
  have hp2 : 0 < p * p := Nat.mul_pos hp hp
  have hrem_lt : y % p * p + z % p < p * p := by
    have h1 : y % p * p + z % p < y % p * p + p := Nat.add_lt_add_left hzlt _
    have h2 : y % p * p + p = (y % p + 1) * p := (Nat.succ_mul _ _).symm
    have h3 : (y % p + 1) * p ≤ p * p := Nat.mul_le_mul_right p hylt
    omega
  have hrew : x % p * (p * p) + y % p * p + z % p = p * (x % p * p + y % p) + z % p := by grind
  refine ⟨?_, ?_, ?_⟩
  · simp only [heisX, heisIdx]
    rw [Nat.add_assoc, Nat.mul_comm (x % p) (p * p), Nat.mul_add_div hp2,
        Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  · simp only [heisY, heisIdx]
    rw [hrew, Nat.mul_add_div hp, Nat.div_eq_of_lt hzlt, Nat.add_zero,
        Nat.mul_comm (x % p) p, Nat.mul_add_mod, Nat.mod_eq_of_lt hylt]
  · simp only [heisZ, heisIdx]
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hzlt]

private theorem heisIdx_of_lt {p v : Nat} (hp : 0 < p) (hv : v < p * p * p) :
    heisIdx p (heisX p v) (heisY p v) (heisZ p v) = v := by
  have hxlt : heisX p v < p := Nat.div_lt_of_lt_mul hv
  have hylt : heisY p v < p := Nat.mod_lt _ hp
  have hzlt : heisZ p v < p := Nat.mod_lt _ hp
  unfold heisIdx
  rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hzlt]
  have h1 := Nat.div_add_mod v p
  have h2 := Nat.div_add_mod (v / p) p
  have h3 : heisX p v = (v / p) / p := (Nat.div_div_eq_div_mul v p p).symm
  simp only [heisY, heisZ]; rw [h3]
  have h4 : v / p / p * (p * p) + v / p % p * p = (p * (v / p / p) + v / p % p) * p := by grind
  rw [h4, h2, Nat.mul_comm, h1]

private theorem heisMul_assoc {p : Nat} (hp : 0 < p) (a b c : Nat) :
    heisMul p (heisMul p a b) c = heisMul p a (heisMul p b c) := by
  unfold heisMul; dsimp only
  have h1 := heis_coords_idx hp (heisX p a + heisX p b) (heisY p a + heisY p b)
    (heisZ p a + heisZ p b + heisX p a * heisY p b)
  have h2 := heis_coords_idx hp (heisX p b + heisX p c) (heisY p b + heisY p c)
    (heisZ p b + heisZ p c + heisX p b * heisY p c)
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
  unfold heisIdx
  have hx : ((heisX p a + heisX p b) % p + heisX p c) % p = (heisX p a + (heisX p b + heisX p c) % p) % p := by
    rw [Nat.add_mod ((heisX p a + heisX p b) % p), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod (heisX p a), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hy : ((heisY p a + heisY p b) % p + heisY p c) % p = (heisY p a + (heisY p b + heisY p c) % p) % p := by
    rw [Nat.add_mod ((heisY p a + heisY p b) % p), Nat.mod_mod, ← Nat.add_mod,
        Nat.add_mod (heisY p a), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hz : ((heisZ p a + heisZ p b + heisX p a * heisY p b) % p + heisZ p c +
             (heisX p a + heisX p b) % p * heisY p c) % p =
            (heisZ p a + (heisZ p b + heisZ p c + heisX p b * heisY p c) % p +
             heisX p a * ((heisY p b + heisY p c) % p)) % p := by
    have hL : ((heisZ p a + heisZ p b + heisX p a * heisY p b) % p + heisZ p c +
               (heisX p a + heisX p b) % p * heisY p c) % p =
              (heisZ p a + heisZ p b + heisX p a * heisY p b + heisZ p c +
               (heisX p a + heisX p b) * heisY p c) % p := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hR : (heisZ p a + (heisZ p b + heisZ p c + heisX p b * heisY p c) % p +
               heisX p a * ((heisY p b + heisY p c) % p)) % p =
              (heisZ p a + (heisZ p b + heisZ p c + heisX p b * heisY p c) +
               heisX p a * (heisY p b + heisY p c)) % p := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hL, hR]; congr 1; grind
  rw [hx, hy, hz]

private theorem heisMul_inv_left {p : Nat} (hp : 0 < p) (u v : Nat) (hv : v < p * p * p) :
    heisMul p (heisInv p u) (heisMul p u v) = v := by
  have hmul : heisMul p (heisInv p u) u = 0 := by
    unfold heisMul heisInv; dsimp only
    have h1 := heis_coords_idx hp (p - heisX p u % p) (p - heisY p u % p) (p - heisZ p u % p + heisX p u * heisY p u)
    rw [h1.1, h1.2.1, h1.2.2]
    unfold heisIdx
    have hxlt : heisX p u % p < p := Nat.mod_lt _ hp
    have hylt : heisY p u % p < p := Nat.mod_lt _ hp
    have hzlt : heisZ p u % p < p := Nat.mod_lt _ hp
    have hx0 : ((p - heisX p u % p) % p + heisX p u) % p = 0 := by
      have hA : ((p - heisX p u % p) % p + heisX p u) % p = ((p - heisX p u % p) + heisX p u % p) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hA, show (p - heisX p u % p) + heisX p u % p = p by omega, Nat.mod_self]
    have hy0 : ((p - heisY p u % p) % p + heisY p u) % p = 0 := by
      have hA : ((p - heisY p u % p) % p + heisY p u) % p = ((p - heisY p u % p) + heisY p u % p) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hA, show (p - heisY p u % p) + heisY p u % p = p by omega, Nat.mod_self]
    have hz0 : ((p - heisZ p u % p + heisX p u * heisY p u) % p + heisZ p u +
                (p - heisX p u % p) % p * heisY p u) % p = 0 := by
      have hL : ((p - heisZ p u % p + heisX p u * heisY p u) % p + heisZ p u +
                 (p - heisX p u % p) % p * heisY p u) % p =
                ((p - heisZ p u % p + (heisX p u % p) * heisY p u) + heisZ p u % p +
                 (p - heisX p u % p) * heisY p u) % p := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hmid : (p - heisZ p u % p + (heisX p u % p) * heisY p u) + heisZ p u % p +
                  (p - heisX p u % p) * heisY p u =
                  ((p - heisZ p u % p) + heisZ p u % p) +
                  ((p - heisX p u % p) + heisX p u % p) * heisY p u := by grind
      rw [hL, hmid, show p - heisZ p u % p + heisZ p u % p = p by omega,
          show p - heisX p u % p + heisX p u % p = p by omega,
          show p + p * heisY p u = p * (1 + heisY p u) by grind, Nat.mul_mod_right]
    rw [hx0, hy0, hz0]; simp
  rw [← heisMul_assoc hp, hmul]
  unfold heisMul; dsimp only
  have h0x : heisX p 0 = 0 := Nat.zero_div _
  have h0y : heisY p 0 = 0 := by simp [heisY]
  have h0z : heisZ p 0 = 0 := Nat.zero_mod _
  rw [h0x, h0y, h0z]; simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  exact heisIdx_of_lt hp hv

private theorem heisMul_inv_right {p : Nat} (hp : 0 < p) (u v : Nat) (hv : v < p * p * p) :
    heisMul p u (heisMul p (heisInv p u) v) = v := by
  have hinv_inv : heisMul p u (heisInv p u) = 0 := by
    unfold heisMul heisInv; dsimp only
    have h1 := heis_coords_idx hp (p - heisX p u % p) (p - heisY p u % p) (p - heisZ p u % p + heisX p u * heisY p u)
    rw [h1.1, h1.2.1, h1.2.2]
    unfold heisIdx
    have hxlt : heisX p u % p < p := Nat.mod_lt _ hp
    have hylt : heisY p u % p < p := Nat.mod_lt _ hp
    have hzlt : heisZ p u % p < p := Nat.mod_lt _ hp
    have hx0 : (heisX p u + (p - heisX p u % p) % p) % p = 0 := by
      have hA : (heisX p u + (p - heisX p u % p) % p) % p = (heisX p u % p + (p - heisX p u % p)) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hA, show heisX p u % p + (p - heisX p u % p) = p by omega, Nat.mod_self]
    have hy0 : (heisY p u + (p - heisY p u % p) % p) % p = 0 := by
      have hA : (heisY p u + (p - heisY p u % p) % p) % p = (heisY p u % p + (p - heisY p u % p)) % p := by
        simp only [Nat.add_mod, Nat.mod_mod]
      rw [hA, show heisY p u % p + (p - heisY p u % p) = p by omega, Nat.mod_self]
    have hz0 : (heisZ p u + (p - heisZ p u % p + heisX p u * heisY p u) % p +
                heisX p u * ((p - heisY p u % p) % p)) % p = 0 := by
      have hL : (heisZ p u + (p - heisZ p u % p + heisX p u * heisY p u) % p +
                 heisX p u * ((p - heisY p u % p) % p)) % p =
                (heisZ p u % p + (p - heisZ p u % p + heisX p u * (heisY p u % p)) +
                 heisX p u * (p - heisY p u % p)) % p := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hmid : heisZ p u % p + (p - heisZ p u % p + heisX p u * (heisY p u % p)) +
                  heisX p u * (p - heisY p u % p) =
                  (heisZ p u % p + (p - heisZ p u % p)) +
                  heisX p u * (heisY p u % p + (p - heisY p u % p)) := by grind
      rw [hL, hmid, show heisZ p u % p + (p - heisZ p u % p) = p by omega,
          show heisY p u % p + (p - heisY p u % p) = p by omega,
          show p + heisX p u * p = (1 + heisX p u) * p by grind, Nat.mul_mod_left]
    rw [hx0, hy0, hz0]; simp
  rw [← heisMul_assoc hp, hinv_inv]
  unfold heisMul; dsimp only
  have h0x : heisX p 0 = 0 := Nat.zero_div _
  have h0y : heisY p 0 = 0 := by simp [heisY]
  have h0z : heisZ p 0 = 0 := Nat.zero_mod _
  rw [h0x, h0y, h0z]; simp only [Nat.zero_add, Nat.zero_mul, Nat.add_zero]
  exact heisIdx_of_lt hp hv

private theorem prog3APFree_left_trans {p : Nat} (hp : 0 < p) {A : Nat → Bool}
    (hfree : Prog3APFreeHeis p A) (g0 : Nat) :
    Prog3APFreeHeis p (fun v => A (heisMul p g0 v)) := by
  intro g h _ hh hhne ⟨h0, h1, h2⟩
  have h1' : heisMul p (heisMul p g0 g) h = heisMul p g0 (heisMul p g h) := heisMul_assoc hp g0 g h
  have h2' : heisMul p (heisMul p (heisMul p g0 g) h) h = heisMul p g0 (heisMul p (heisMul p g h) h) := by
    rw [h1', heisMul_assoc hp g0 (heisMul p g h) h]
  exact hfree (heisMul p g0 g) h (heisIdx_lt hp _ _ _) hh hhne ⟨h0, h1'.symm ▸ h1, h2'.symm ▸ h2⟩

/-! ### Part 2: CROWN THEOREM 4A — Universal All-Odd-Prime Pencil Upper Bound & `p^2` Lower Bound -/

/-- Exact multiplicative inverse in `𝔽_p` from `OddFieldMod p` (constructive via pigeonhole on `List.range p`). -/
private theorem oddField_exists_inv {p a : Nat} (hp : OddFieldMod p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  rcases hp with ⟨hp3, _, hdom⟩
  have hp0 : 0 < p := by omega
  have hcancel : ∀ x y : Nat, x < p → y < p → (a * x) % p = (a * y) % p → x = y := by
    have haux : ∀ x y : Nat, x < p → y < p → y ≤ x → (a * x) % p = (a * y) % p → x = y := by
      intro x y hx hy hle heq
      have hsub : (a * (x - y)) % p = 0 := by
        have hmul : a * (x - y) + a * y = a * x := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        have hI : ((a * (x - y) : Nat) : Int) % (p : Int) = 0 := by
          have hm : (((a * (x - y) + a * y : Nat) : Int)) % (p : Int) = ((a * y : Nat) : Int) % (p : Int) := by
            rw [← Int.natCast_emod, ← Int.natCast_emod, hmul, heq]
          rw [Int.natCast_add] at hm
          have h1 : (((a * (x - y) : Nat) : Int) + ((a * y : Nat) : Int) - ((a * y : Nat) : Int)) % (p : Int) = 0 := by
            rw [Int.sub_emod, hm, Int.sub_self, Int.zero_emod]
          simpa using h1
        rw [← Int.natCast_emod] at hI; exact Int.ofNat.inj hI
      rcases hdom a (x - y) hsub with h0 | hxy
      · exact absurd h0 ha
      · rw [Nat.mod_eq_of_lt (by omega)] at hxy; omega
    intro x y hx hy heq
    rcases Nat.le_total x y with h | h
    · exact (haux y x hy hx h heq.symm).symm
    · exact haux x y hx hy h heq
  let M := (List.range p).map (fun b => (a * b) % p)
  have hMnd : M.Nodup := by
    have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < p) → (l.map (fun b => (a * b) % p)).Nodup := by
      intro l; induction l with
      | nil => intro _ _; simp
      | cons u t ih =>
        intro hnd hlt; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem u hx))⟩
        rcases List.mem_map.mp hm with ⟨v, hv, hfv⟩
        have heq := hcancel v u (hlt v (List.mem_cons_of_mem u hv)) (hlt u (List.mem_cons_self ..)) hfv
        exact hnd.1 (heq ▸ hv)
    exact aux (List.range p) List.nodup_range (fun x hx => List.mem_range.mp hx)
  by_cases h1 : 1 ∈ M
  · rcases List.mem_map.mp h1 with ⟨b, hb, hfb⟩; exact ⟨b, List.mem_range.mp hb, hfb⟩
  · exfalso
    have hsub : ∀ x ∈ M, x ∈ (List.range p).erase 1 := fun x hx => by
      have hne : x ≠ 1 := fun h => h1 (h ▸ hx)
      rcases List.mem_map.mp hx with ⟨b, _, rfl⟩
      exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (Nat.mod_lt _ hp0))
    have hle := list_nodup_subset_len hMnd hsub
    have h1mem : 1 ∈ List.range p := List.mem_range.mpr (by omega)
    rw [List.length_map, List.length_range, List.length_erase_of_mem h1mem, List.length_range] at hle
    omega

/-- The `p + 1` abelian planes containing the center `Z` in `Heis_3(𝔽_p)`:
    - `planeEmbed p m u = φ_m(u/p, u%p)` for `m < p`,
    - `planeInf p u = φ_∞(u/p, u%p)`. -/
def planeEmbed (p m u : Nat) : Nat :=
  let t := u / p; let z := u % p; let h2 := (p + 1) / 2
  heisIdx p t (m * t) (z + h2 * m * t * t)

def planeInf (p u : Nat) : Nat :=
  heisIdx p 0 (u / p) (u % p)

/-- Each `planeEmbed p m` (`m < p`) and `planeInf p` pulls back `Prog3APFreeHeis p A` to `Is3APFreePlane p`! -/
theorem heis_plane_3ap_free {p : Nat} (hp : OddFieldMod p) {A : Nat → Bool}
    (hfree : Prog3APFreeHeis p A) :
    Is3APFreePlane p (fun u => A (planeInf p u)) ∧
    ∀ m : Nat, m < p → Is3APFreePlane p (fun u => A (planeEmbed p m u)) := by
  rcases hp with ⟨hp3, hpodd, hdom⟩
  have hp0 : 0 < p := by omega
  have h2h : (2 * ((p + 1) / 2)) % p = 1 := by
    rw [show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  have hstep_plane : ∀ (f : Nat → Nat → Nat),
      (∀ t1 z1 t2 z2, heisMul p (f t1 z1) (f t2 z2) = f ((t1 + t2) % p) ((z1 + z2) % p)) →
      (∀ t z, f t z < p * p * p) →
      (∀ t z, t < p → z < p → f t z = 0 → t = 0 ∧ z = 0) →
      Is3APFreePlane p (fun u => A (f (u / p) (u % p))) := by
    intro f hhom hlt hker a b c ha hb hc hab _ _ hx hy ⟨hAa, hAb, hAc⟩
    let ta := a / p; let za := a % p
    let tb := b / p; let zb := b % p
    let tc := c / p; let zc := c % p
    have hta : ta < p := Nat.div_lt_of_lt_mul ha
    have htb : tb < p := Nat.div_lt_of_lt_mul hb
    have htc : tc < p := Nat.div_lt_of_lt_mul hc
    have hza : za < p := Nat.mod_lt _ hp0
    have hzb : zb < p := Nat.mod_lt _ hp0
    have hzc : zc < p := Nat.mod_lt _ hp0
    let dt := (tb + p - ta) % p
    let dz := (zb + p - za) % p
    have h1t : (ta + dt) % p = tb := by
      dsimp only [dt]
      have hA : (ta + (tb + p - ta) % p) % p = (ta + (tb + p - ta)) % p := by simp only [Nat.add_mod, Nat.mod_mod]
      have hB : ta + (tb + p - ta) = tb + p :=
        Nat.add_sub_cancel' (Nat.le_trans (Nat.le_of_lt hta) (Nat.le_add_left p tb))
      rw [hA, hB, Nat.add_mod_right, Nat.mod_eq_of_lt htb]
    have h1z : (za + dz) % p = zb := by
      dsimp only [dz]
      have hA : (za + (zb + p - za) % p) % p = (za + (zb + p - za)) % p := by simp only [Nat.add_mod, Nat.mod_mod]
      have hB : za + (zb + p - za) = zb + p :=
        Nat.add_sub_cancel' (Nat.le_trans (Nat.le_of_lt hza) (Nat.le_add_left p zb))
      rw [hA, hB, Nat.add_mod_right, Nat.mod_eq_of_lt hzb]
    have h2t : (tb + dt) % p = tc := by
      have hsum : (ta + (tb + dt) % p) % p = (ta + tc) % p := by
        have hL : (ta + (tb + dt) % p) % p = (2 * tb) % p := by
          have h1 : (ta + (tb + (tb + p - ta))) % p = (2 * tb) % p := by
            have hB : ta + (tb + (tb + p - ta)) = 2 * tb + p := by
              have := Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt hta) (Nat.le_add_left p tb))
              omega
            rw [hB, Nat.add_mod_right]
          dsimp only [dt]
          have h2 : (ta + (tb + (tb + p - ta) % p) % p) % p = (ta + (tb + (tb + p - ta))) % p := by
            simp only [Nat.add_mod, Nat.mod_mod]
          rw [h2, h1]
        rw [hL, hx]
      have hI : (((tb + dt) % p : Nat) : Int) = (tc : Int) := by
        have hlt1 : (tb + dt) % p < p := Nat.mod_lt _ hp0
        have hm : (((ta + (tb + dt) % p : Nat) : Int)) % (p : Int) = (((ta + tc : Nat) : Int)) % (p : Int) := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, hsum]
        have hdiff : ((((tb + dt) % p : Nat) : Int) - (tc : Int)) % (p : Int) = 0 := by
          have heq : (((tb + dt) % p : Nat) : Int) - (tc : Int) =
              ((ta + (tb + dt) % p : Nat) : Int) - ((ta + tc : Nat) : Int) := by simp only [Int.natCast_add]; omega
          rw [heq, Int.sub_emod, hm, Int.sub_self, Int.zero_emod]
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdiff
        have htcI : (tc : Int) < (p : Int) := Int.ofNat_lt.mpr htc
        have h1I : (((tb + dt) % p : Nat) : Int) < (p : Int) := Int.ofNat_lt.mpr hlt1
        have htc0 : (0 : Int) ≤ (tc : Int) := Int.natCast_nonneg _
        have h10 : (0 : Int) ≤ (((tb + dt) % p : Nat) : Int) := Int.natCast_nonneg _
        have hlt2 : -((p : Int)) < (p : Int) * k ∧ (p : Int) * k < (p : Int) := by rw [← hk]; omega
        have hk0 : k = 0 := by
          by_cases h1 : 1 ≤ k
          · have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ p); omega
          · by_cases h2 : k ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ p); omega
            · omega
        rw [hk0, Int.mul_zero] at hk; omega
      exact Int.ofNat.inj hI
    have h2z : (zb + dz) % p = zc := by
      have hsum : (za + (zb + dz) % p) % p = (za + zc) % p := by
        have hL : (za + (zb + dz) % p) % p = (2 * zb) % p := by
          have h1 : (za + (zb + (zb + p - za))) % p = (2 * zb) % p := by
            have hB : za + (zb + (zb + p - za)) = 2 * zb + p := by
              have := Nat.add_sub_of_le (Nat.le_trans (Nat.le_of_lt hza) (Nat.le_add_left p zb))
              omega
            rw [hB, Nat.add_mod_right]
          dsimp only [dz]
          have h2 : (za + (zb + (zb + p - za) % p) % p) % p = (za + (zb + (zb + p - za))) % p := by
            simp only [Nat.add_mod, Nat.mod_mod]
          rw [h2, h1]
        rw [hL, hy]
      have hI : (((zb + dz) % p : Nat) : Int) = (zc : Int) := by
        have hlt1 : (zb + dz) % p < p := Nat.mod_lt _ hp0
        have hm : (((za + (zb + dz) % p : Nat) : Int)) % (p : Int) = (((za + zc : Nat) : Int)) % (p : Int) := by
          rw [← Int.natCast_emod, ← Int.natCast_emod, hsum]
        have hdiff : ((((zb + dz) % p : Nat) : Int) - (zc : Int)) % (p : Int) = 0 := by
          have heq : (((zb + dz) % p : Nat) : Int) - (zc : Int) =
              ((za + (zb + dz) % p : Nat) : Int) - ((za + zc : Nat) : Int) := by simp only [Int.natCast_add]; omega
          rw [heq, Int.sub_emod, hm, Int.sub_self, Int.zero_emod]
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hdiff
        have hzcI : (zc : Int) < (p : Int) := Int.ofNat_lt.mpr hzc
        have h1I : (((zb + dz) % p : Nat) : Int) < (p : Int) := Int.ofNat_lt.mpr hlt1
        have hzc0 : (0 : Int) ≤ (zc : Int) := Int.natCast_nonneg _
        have h10 : (0 : Int) ≤ (((zb + dz) % p : Nat) : Int) := Int.natCast_nonneg _
        have hlt2 : -((p : Int)) < (p : Int) * k ∧ (p : Int) * k < (p : Int) := by rw [← hk]; omega
        have hk0 : k = 0 := by
          by_cases h1 : 1 ≤ k
          · have := Int.mul_le_mul_of_nonneg_left h1 (by omega : (0 : Int) ≤ p); omega
          · by_cases h2 : k ≤ -1
            · have := Int.mul_le_mul_of_nonneg_left h2 (by omega : (0 : Int) ≤ p); omega
            · omega
        rw [hk0, Int.mul_zero] at hk; omega
      exact Int.ofNat.inj hI
    have hnz : f dt dz ≠ 0 := by
      intro hz0
      obtain ⟨hdt0, hdz0⟩ := hker dt dz (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0) hz0
      rw [hdt0, Nat.add_zero, Nat.mod_eq_of_lt hta] at h1t
      rw [hdz0, Nat.add_zero, Nat.mod_eq_of_lt hza] at h1z
      have haeq : a = ta * p + za := by dsimp only [ta, za]; rw [Nat.mul_comm]; exact (Nat.div_add_mod a p).symm
      have hbeq : b = tb * p + zb := by dsimp only [tb, zb]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b p).symm
      exact hab (by rw [haeq, hbeq, h1t, h1z])
    have hg1 : heisMul p (f ta za) (f dt dz) = f tb zb := by rw [hhom, h1t, h1z]
    have hg2 : heisMul p (heisMul p (f ta za) (f dt dz)) (f dt dz) = f tc zc := by rw [hg1, hhom, h2t, h2z]
    exact hfree (f ta za) (f dt dz) (hlt _ _) (hlt _ _) hnz ⟨hAa, hg1.symm ▸ hAb, hg2.symm ▸ hAc⟩
  constructor
  · exact hstep_plane (fun t z => heisIdx p 0 t z)
      (fun t1 z1 t2 z2 => by
        unfold heisMul; dsimp only
        have c1 := heis_coords_idx hp0 0 t1 z1; have c2 := heis_coords_idx hp0 0 t2 z2
        rw [c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2]
        unfold heisIdx; simp only [Nat.zero_mod, Nat.zero_add, Nat.zero_mul, Nat.add_zero, Nat.add_mod, Nat.mod_mod])
      (fun _ _ => heisIdx_lt hp0 _ _ _)
      (fun t z ht hz h0 => by
        have c := heis_coords_idx hp0 0 t z
        rw [h0] at c
        have hy : t = 0 := by have := c.2.1; rw [Nat.mod_eq_of_lt ht] at this; simp [heisY] at this; exact this.symm
        have hz' : z = 0 := by have := c.2.2; rw [Nat.mod_eq_of_lt hz] at this; simp [heisZ] at this; exact this.symm
        exact ⟨hy, hz'⟩)
  · intro m _
    let h2 := (p + 1) / 2
    exact hstep_plane (fun t z => heisIdx p t (m * t) (z + h2 * m * t * t))
      (fun t1 z1 t2 z2 => by
        unfold heisMul; dsimp only
        have c1 := heis_coords_idx hp0 t1 (m * t1) (z1 + h2 * m * t1 * t1)
        have c2 := heis_coords_idx hp0 t2 (m * t2) (z2 + h2 * m * t2 * t2)
        rw [c1.1, c1.2.1, c1.2.2, c2.1, c2.2.1, c2.2.2]
        unfold heisIdx
        have hx : (t1 % p + t2 % p) % p = (t1 + t2) % p % p := by rw [← Nat.add_mod, Nat.mod_mod]
        have hy : ((m * t1) % p + (m * t2) % p) % p = (m * ((t1 + t2) % p)) % p := by
          have h1 : ((m * t1) % p + (m * t2) % p) % p = (m * t1 + m * t2) % p := by
            simp only [Nat.add_mod, Nat.mod_mod]
          have h2' : (m * ((t1 + t2) % p)) % p = (m * (t1 + t2)) % p := by
            simp only [Nat.mul_mod, Nat.mod_mod]
          rw [h1, h2', Nat.mul_add]
        have hz : ((z1 + h2 * m * t1 * t1) % p + (z2 + h2 * m * t2 * t2) % p +
                   (t1 % p) * ((m * t2) % p)) % p =
                  ((z1 + z2) % p + h2 * m * ((t1 + t2) % p) * ((t1 + t2) % p)) % p := by
          have hL : ((z1 + h2 * m * t1 * t1) % p + (z2 + h2 * m * t2 * t2) % p +
                     (t1 % p) * ((m * t2) % p)) % p =
                    (z1 + h2 * m * t1 * t1 + (z2 + h2 * m * t2 * t2) + t1 * (m * t2)) % p := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hL2 : z1 + h2 * m * t1 * t1 + (z2 + h2 * m * t2 * t2) + t1 * (m * t2) =
                     z1 + z2 + h2 * m * t1 * t1 + h2 * m * t2 * t2 + m * t1 * t2 := by grind
          have hR : ((z1 + z2) % p + h2 * m * ((t1 + t2) % p) * ((t1 + t2) % p)) % p =
                    (z1 + z2 + h2 * m * (t1 + t2) * (t1 + t2)) % p := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hR2 : z1 + z2 + h2 * m * (t1 + t2) * (t1 + t2) =
                     z1 + z2 + h2 * m * t1 * t1 + h2 * m * t2 * t2 + (2 * h2) * (m * t1 * t2) := by grind
          rw [hL, hL2, hR, hR2]
          have hmul1 : ((2 * h2) * (m * t1 * t2)) % p = (m * t1 * t2) % p := by
            rw [Nat.mul_mod (2 * h2), h2h, Nat.one_mul, Nat.mod_mod]
          rw [Nat.add_mod _ ((2 * h2) * (m * t1 * t2)), hmul1, ← Nat.add_mod]
        rw [hx, hy, hz])
      (fun _ _ => heisIdx_lt hp0 _ _ _)
      (fun t z ht hz h0 => by
        have c := heis_coords_idx hp0 t (m * t) (z + h2 * m * t * t)
        rw [h0] at c
        have ht0 : t = 0 := by have := c.1; rw [Nat.mod_eq_of_lt ht] at this; simp [heisX] at this; exact this.symm
        subst ht0
        have hz0 : z = 0 := by have := c.2.2; simp [heisZ, Nat.mod_eq_of_lt hz] at this; exact this.symm
        exact ⟨rfl, hz0⟩)

/-- **Universal All-Odd-Prime Pencil Counting Identity (`heis_pencil_decomp`):**
    For EVERY odd prime `p` (`OddFieldMod p`) and EVERY `A : Nat → Bool`:
      `cardRange (p^3) A + p * cardRange p A = cardRange (p^2) (A ∘ planeInf) + ∑_{m < p} cardRange (p^2) (A ∘ planeEmbed m)`! -/
theorem heis_pencil_decomp {p : Nat} (hp : OddFieldMod p) (A : Nat → Bool) :
    cardRange (p * p * p) A + p * cardRange p A =
    cardRange (p * p) (fun u => A (planeInf p u)) +
    sumNat (List.range p) (fun m => cardRange (p * p) (fun u => A (planeEmbed p m u))) := by
  have hp0 : 0 < p := by have := hp.1; omega
  -- Helper: split `cardRange (p * p) B = cardRange p B + sum_{t=1..p-1} sum_{z < p} [B(t*p+z)]`
  have hrp : List.range p = 0 :: (List.range (p - 1)).map (fun t0 => t0 + 1) := by
    have gen : ∀ m : Nat, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm =>
        conv => lhs; rw [@List.range_succ (m + 1), ihm, List.cons_append]
        conv => rhs; rw [@List.range_succ m, List.map_append, List.map_singleton]
    have h := gen (p - 1); rwa [show p - 1 + 1 = p by omega] at h
  have hmap : ∀ l g f, sumNat (l.map g) f = sumNat l (fun x => f (g x)) := by
    intro l g f; induction l with
    | nil => rfl
    | cons a t ih1 => rw [List.map_cons, sumNat_cons, sumNat_cons, ih1]
  have hsplit2 : ∀ B : Nat → Bool,
      cardRange (p * p) B = cardRange p B +
        sumNat (List.range (p - 1)) (fun t0 => sumNat (List.range p) (fun z => if B ((t0 + 1) * p + z) then 1 else 0)) := by
    intro B
    rw [cardRange_eq_sumNat, cardRange_eq_sumNat, sumNat_range_mul p p]
    have houter : sumNat (List.range p) (fun t => sumNat (List.range p) (fun z => if B (t * p + z) then 1 else 0)) =
        sumNat (List.range p) (fun z => if B (0 * p + z) then 1 else 0) +
        sumNat (List.range (p - 1)) (fun t0 => sumNat (List.range p) (fun z => if B ((t0 + 1) * p + z) then 1 else 0)) := by
      conv => lhs; arg 1; rw [hrp]
      rw [sumNat_cons, hmap]
    rw [houter]; simp only [Nat.zero_mul, Nat.zero_add]
  -- Split `cardRange (p^3) A` into `x = 0` (`y = 0` is center + `y ≥ 1` is `H_∞ \ Z`) and `x ≥ 1` (`y < p, z < p`)!
  have hsplit3 : cardRange (p * p * p) A =
      cardRange p A +
      sumNat (List.range (p - 1)) (fun y0 => sumNat (List.range p) (fun z => if A (heisIdx p 0 (y0 + 1) z) then 1 else 0)) +
      sumNat (List.range (p - 1)) (fun x0 => sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p (x0 + 1) y z) then 1 else 0))) := by
    rw [cardRange_eq_sumNat, cardRange_eq_sumNat]
    rw [show p * p * p = p * (p * p) by rw [Nat.mul_assoc], sumNat_range_mul p (p * p)]
    have hinner : ∀ x ∈ List.range p,
        sumNat (List.range (p * p)) (fun j => if A (x * (p * p) + j) then 1 else 0) =
        sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p x y z) then 1 else 0)) := by
      intro x hx
      rw [sumNat_range_mul p p]
      refine sumNat_congr _ _ _ (fun y hy => sumNat_congr _ _ _ (fun z hz => ?_))
      have hxlt := List.mem_range.mp hx; have hylt := List.mem_range.mp hy; have hzlt := List.mem_range.mp hz
      unfold heisIdx
      rw [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt, Nat.mod_eq_of_lt hzlt, Nat.add_assoc]
    rw [sumNat_congr _ _ _ hinner]
    have houter : sumNat (List.range p) (fun x => sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p x y z) then 1 else 0))) =
        sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p 0 y z) then 1 else 0)) +
        sumNat (List.range (p - 1)) (fun x0 => sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p (x0 + 1) y z) then 1 else 0))) := by
      conv => lhs; arg 1; rw [hrp]
      rw [sumNat_cons, hmap]
    have h0_split : sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p 0 y z) then 1 else 0)) =
        sumNat (List.range p) (fun z => if A (heisIdx p 0 0 z) then 1 else 0) +
        sumNat (List.range (p - 1)) (fun y0 => sumNat (List.range p) (fun z => if A (heisIdx p 0 (y0 + 1) z) then 1 else 0)) := by
      conv => lhs; arg 1; rw [hrp]
      rw [sumNat_cons, hmap]
    have hz0 : sumNat (List.range p) (fun z => if A (heisIdx p 0 0 z) then 1 else 0) =
               sumNat (List.range p) (fun z => if A z then 1 else 0) :=
      sumNat_congr _ _ _ (fun z hz => by
        unfold heisIdx; simp [Nat.mod_eq_of_lt (List.mem_range.mp hz)])
    rw [houter, h0_split, hz0]
  -- Evaluate `cardRange (p^2) (A ∘ planeInf)`:
  have hInf : cardRange (p * p) (fun u => A (planeInf p u)) =
      cardRange p A +
      sumNat (List.range (p - 1)) (fun y0 => sumNat (List.range p) (fun z => if A (heisIdx p 0 (y0 + 1) z) then 1 else 0)) := by
    rw [hsplit2]
    have h0 : cardRange p (fun u => A (planeInf p u)) = cardRange p A := by
      rw [cardRange_eq_sumNat, cardRange_eq_sumNat]
      refine sumNat_congr _ _ _ (fun z hz => ?_)
      have hzlt := List.mem_range.mp hz
      unfold planeInf heisIdx
      simp [Nat.div_eq_of_lt hzlt, Nat.mod_eq_of_lt hzlt]
    rw [h0]
    congr 1
    refine sumNat_congr _ _ _ (fun y0 _ => sumNat_congr _ _ _ (fun z hz => ?_))
    have hzlt := List.mem_range.mp hz
    unfold planeInf
    rw [Nat.add_comm ((y0 + 1) * p) z, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hzlt, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzlt]
  -- Evaluate `∑_{m < p} cardRange (p^2) (A ∘ planeEmbed p m)`:
  have hSwap : ∀ l1 l2 (f : Nat → Nat → Nat),
      sumNat l1 (fun i => sumNat l2 (fun j => f i j)) = sumNat l2 (fun j => sumNat l1 (fun i => f i j)) := by
    intro l1 l2 f; induction l1 with
    | nil =>
      change 0 = sumNat l2 (fun _ => 0)
      rw [sumNat_const, Nat.mul_zero]
    | cons a t ih =>
      rw [sumNat_cons, ih, ← sumNat_add]
      exact sumNat_congr _ _ _ (fun j _ => (sumNat_cons a t (fun i => f i j)).symm)
  have hShiftZ : ∀ (x y sh : Nat),
      sumNat (List.range p) (fun z => if A (heisIdx p x y (z + sh)) then 1 else 0) =
      sumNat (List.range p) (fun z => if A (heisIdx p x y z) then 1 else 0) := by
    intro x y sh
    have hbij := cardRange_bijection p (fun z => (z + sh) % p) (fun z => (z + (p - sh % p)) % p)
      (fun z => A (heisIdx p x y z))
      (fun _ _ => Nat.mod_lt _ hp0) (fun _ _ => Nat.mod_lt _ hp0)
      (fun z hz => by
        have hs : sh % p < p := Nat.mod_lt sh hp0
        have hA : ((z + (p - sh % p)) % p + sh) % p = (z + (p - sh % p) + sh % p) % p := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hA, show z + (p - sh % p) + sh % p = z + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz])
      (fun z hz => by
        have hs : sh % p < p := Nat.mod_lt sh hp0
        have hL : ((z + sh) % p + (p - sh % p)) % p = (z + sh + (p - sh % p)) % p := by
          simp only [Nat.add_mod, Nat.mod_mod]
        have hR : (z + (sh % p + (p - sh % p))) % p = (z + (sh + (p - sh % p))) % p := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hL, Nat.add_assoc, ← hR, show sh % p + (p - sh % p) = p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz])
    rw [cardRange_eq_sumNat, cardRange_eq_sumNat] at hbij
    rw [← hbij]
    refine sumNat_congr _ _ _ (fun z _ => ?_)
    unfold heisIdx; rw [Nat.mod_mod]
  have hSlopeBij : ∀ (x : Nat), 1 ≤ x → x < p →
      sumNat (List.range p) (fun m => sumNat (List.range p) (fun z => if A (heisIdx p x (m * x) z) then 1 else 0)) =
      sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p x y z) then 1 else 0)) := by
    intro x hx1 hxp
    have hxnz : x % p ≠ 0 := by rw [Nat.mod_eq_of_lt hxp]; omega
    obtain ⟨xi, hxi_lt, hxi_inv⟩ := oddField_exists_inv hp hxnz
    rw [hSwap (List.range p) (List.range p) (fun m z => if A (heisIdx p x (m * x) z) then 1 else 0),
        hSwap (List.range p) (List.range p) (fun y z => if A (heisIdx p x y z) then 1 else 0)]
    refine sumNat_congr _ _ _ (fun z _ => ?_)
    have hbij := cardRange_bijection p (fun m => (m * x) % p) (fun y => (y * xi) % p)
      (fun y => A (heisIdx p x y z))
      (fun _ _ => Nat.mod_lt _ hp0) (fun _ _ => Nat.mod_lt _ hp0)
      (fun y hy => by
        calc ((y * xi) % p * x) % p = (y * xi * x) % p := by rw [Nat.mul_mod ((y * xi) % p), Nat.mod_mod, ← Nat.mul_mod]
          _ = (y * (x * xi)) % p := by congr 1; grind
          _ = (y % p * ((x * xi) % p)) % p := Nat.mul_mod _ _ p
          _ = y := by rw [hxi_inv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hy])
      (fun m hm => by
        calc ((m * x) % p * xi) % p = (m * x * xi) % p := by rw [Nat.mul_mod ((m * x) % p), Nat.mod_mod, ← Nat.mul_mod]
          _ = (m * (x * xi)) % p := by rw [Nat.mul_assoc]
          _ = (m % p * ((x * xi) % p)) % p := Nat.mul_mod _ _ p
          _ = m := by rw [hxi_inv, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hm])
    rw [cardRange_eq_sumNat, cardRange_eq_sumNat] at hbij
    rw [← hbij]
    refine sumNat_congr _ _ _ (fun m _ => ?_)
    unfold heisIdx; rw [Nat.mod_mod]
  have hFinPlanes : sumNat (List.range p) (fun m => cardRange (p * p) (fun u => A (planeEmbed p m u))) =
      p * cardRange p A +
      sumNat (List.range (p - 1)) (fun x0 => sumNat (List.range p) (fun y => sumNat (List.range p) (fun z => if A (heisIdx p (x0 + 1) y z) then 1 else 0))) := by
    have hterm : ∀ m ∈ List.range p,
        cardRange (p * p) (fun u => A (planeEmbed p m u)) =
        cardRange p A +
        sumNat (List.range (p - 1)) (fun x0 => sumNat (List.range p) (fun z => if A (heisIdx p (x0 + 1) (m * (x0 + 1)) z) then 1 else 0)) := by
      intro m _
      rw [hsplit2]
      have h0 : cardRange p (fun u => A (planeEmbed p m u)) = cardRange p A := by
        rw [cardRange_eq_sumNat, cardRange_eq_sumNat]
        refine sumNat_congr _ _ _ (fun z hz => ?_)
        have hzlt := List.mem_range.mp hz
        unfold planeEmbed heisIdx
        simp [Nat.div_eq_of_lt hzlt, Nat.mod_eq_of_lt hzlt]
      rw [h0]; congr 1
      refine sumNat_congr _ _ _ (fun x0 _ => ?_)
      have hrew : sumNat (List.range p) (fun z => if A (planeEmbed p m ((x0 + 1) * p + z)) then 1 else 0) =
                  sumNat (List.range p) (fun z => if A (heisIdx p (x0 + 1) (m * (x0 + 1)) (z + (p + 1) / 2 * m * (x0 + 1) * (x0 + 1))) then 1 else 0) :=
        sumNat_congr _ _ _ (fun z hz => by
          have hzlt := List.mem_range.mp hz
          unfold planeEmbed
          rw [Nat.add_comm ((x0 + 1) * p) z, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hzlt, Nat.zero_add,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzlt])
      rw [hrew, hShiftZ]
    rw [sumNat_congr _ _ _ hterm, sumNat_add, sumNat_const, List.length_range, hSwap]
    congr 1
    refine sumNat_congr _ _ _ (fun x0 hx0 => hSlopeBij (x0 + 1) (by omega) (by have := List.mem_range.mp hx0; omega))
  rw [hsplit3, hInf, hFinPlanes]; omega

/-- Pigeonhole + Left-Translation Lemma: if `p^2 < cardRange (p^3) A`, there exists `g0 < p^3`
    such that `A' v := A (heisMul p g0 v)` has `A' 0 = true` and `∃ c ∈ [1, p), A' c = true` (hence `2 ≤ cardRange p A'`). -/
theorem heis_exists_center_pair_of_gt_sq {p : Nat} (hp : 0 < p) {A : Nat → Bool}
    (hgt : p * p < cardRange (p * p * p) A) :
    ∃ g0 c : Nat, g0 < p * p * p ∧ 1 ≤ c ∧ c < p ∧
      A (heisMul p g0 0) = true ∧ A (heisMul p g0 c) = true := by
  rw [cardRange_eq_sumNat, sumNat_range_mul (p * p) p] at hgt
  -- Find a fiber `f < p * p` with `2 ≤ sum_{z < p} [A (f * p + z)]`!
  have hex_f : ∃ f < p * p, 2 ≤ sumNat (List.range p) (fun z => if A (f * p + z) then 1 else 0) := by
    by_cases h : ∃ f ∈ List.range (p * p), 2 ≤ sumNat (List.range p) (fun z => if A (f * p + z) then 1 else 0)
    · rcases h with ⟨f, hf, h2⟩; exact ⟨f, List.mem_range.mp hf, h2⟩
    · exfalso
      have hall : ∀ f ∈ List.range (p * p), sumNat (List.range p) (fun z => if A (f * p + z) then 1 else 0) ≤ 1 := by
        intro f hf
        by_cases hle : sumNat (List.range p) (fun z => if A (f * p + z) then 1 else 0) ≤ 1
        · exact hle
        · exact absurd ⟨f, hf, by omega⟩ h
      have hle := sumNat_le (List.range (p * p)) _ (fun _ => 1) hall
      rw [sumNat_const, List.length_range, Nat.mul_one] at hle; omega
  rcases hex_f with ⟨f, hf, hfib2⟩
  -- Extract two distinct `z1 < z2 < p` in fiber `f`!
  let L := (List.range p).filter (fun z => A (f * p + z))
  have hLlen : 2 ≤ L.length := by
    have : L.length = sumNat (List.range p) (fun z => if A (f * p + z) then 1 else 0) := by
      have := cardRange_eq_sumNat p (fun z => A (f * p + z)); exact this
    omega
  match hL : L with
  | [] => simp at hLlen
  | [_] => simp at hLlen
  | z1 :: z2 :: rest =>
    have hnd : (z1 :: z2 :: rest).Nodup := by
      have : L.Nodup := nodup_filter_list _ (@List.nodup_range p)
      rwa [hL] at this
    have hz12 : z1 ≠ z2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have hm1 : z1 ∈ L := by rw [hL]; exact List.mem_cons_self ..
    have hm2 : z2 ∈ L := by rw [hL]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    rw [List.mem_filter, List.mem_range] at hm1 hm2
    let g1 := f * p + z1
    let g2 := f * p + z2
    have hg1_lt : g1 < p * p * p := by
      have : f * p + p ≤ p * p * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hf
      omega
    have hg2_lt : g2 < p * p * p := by
      have : f * p + p ≤ p * p * p := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right p hf
      omega
    let c := (z2 + p - z1) % p
    have hc_lt : c < p := Nat.mod_lt _ hp
    have hc_pos : 1 ≤ c := by
      dsimp only [c]
      by_cases hle : z1 ≤ z2
      · rw [show z2 + p - z1 = (z2 - z1) + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hmul0 : heisMul p g1 0 = g1 := by
      unfold heisMul; dsimp only
      have h0x : heisX p 0 = 0 := Nat.zero_div _
      have h0y : heisY p 0 = 0 := by simp [heisY]
      have h0z : heisZ p 0 = 0 := Nat.zero_mod _
      rw [h0x, h0y, h0z]; simp only [Nat.add_zero, Nat.mul_zero]; exact heisIdx_of_lt hp hg1_lt
    have hmulc : heisMul p g1 c = g2 := by
      unfold heisMul; dsimp only
      have hcx : heisX p c = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hc_lt (Nat.le_mul_of_pos_right p hp))
      have hcy : heisY p c = 0 := by simp [heisY, Nat.div_eq_of_lt hc_lt]
      have hcz : heisZ p c = c := Nat.mod_eq_of_lt hc_lt
      have hg1x : heisX p g1 = f / p := by
        unfold heisX; dsimp only [g1]
        rw [← Nat.div_div_eq_div_mul, Nat.add_comm (f * p) z1, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hm1.1, Nat.zero_add]
      have hg1y : heisY p g1 = f % p := by
        unfold heisY; dsimp only [g1]
        rw [Nat.add_comm (f * p) z1, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hm1.1, Nat.zero_add]
      have hg1z : heisZ p g1 = z1 := by
        unfold heisZ; dsimp only [g1]
        rw [Nat.add_comm (f * p) z1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm1.1]
      have hg2x : heisX p g2 = f / p := by
        unfold heisX; dsimp only [g2]
        rw [← Nat.div_div_eq_div_mul, Nat.add_comm (f * p) z2, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hm2.1, Nat.zero_add]
      have hg2y : heisY p g2 = f % p := by
        unfold heisY; dsimp only [g2]
        rw [Nat.add_comm (f * p) z2, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hm2.1, Nat.zero_add]
      have hg2z : heisZ p g2 = z2 := by
        unfold heisZ; dsimp only [g2]
        rw [Nat.add_comm (f * p) z2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm2.1]
      have hzsum : (z1 + c) % p = z2 % p := by
        dsimp only [c]
        rw [Nat.add_mod z1, Nat.mod_mod, ← Nat.add_mod, show z1 + (z2 + p - z1) = z2 + p by omega, Nat.add_mod_right]
      rw [hcx, hcy, hcz, hg1x, hg1y, hg1z]; simp only [Nat.add_zero, Nat.mul_zero]
      rw [← heisIdx_of_lt hp hg2_lt, hg2x, hg2y, hg2z]
      unfold heisIdx; rw [hzsum]
    exact ⟨g1, c, hg1_lt, hc_pos, hc_lt, by rw [hmul0]; exact hm1.2, by rw [hmulc]; exact hm2.2⟩

/-- **CROWN THEOREM 4A — UNIVERSAL ALL-ODD-PRIME NON-ABELIAN PENCIL UPPER BOUND:**
    For EVERY odd prime `p` (`OddFieldMod p`) and ANY plane bound `R` (`∀ B, Is3APFreePlane p B → |B| ≤ R`),
    EVERY `Prog3APFreeHeis p` subset `A ⊆ Heis_3(𝔽_p)` satisfies:
      `cardRange (p^3) A ≤ max (p * p) ((p + 1) * R - 2 * p)`! -/
theorem heis_prog_pencil_upper_all_odd_prime {p R : Nat} (hp : OddFieldMod p)
    (hplane : ∀ B : Nat → Bool, Is3APFreePlane p B → cardRange (p * p) B ≤ R)
    (A : Nat → Bool) (hfree : Prog3APFreeHeis p A) :
    cardRange (p * p * p) A ≤ max (p * p) ((p + 1) * R - 2 * p) := by
  have hp0 : 0 < p := by have := hp.1; omega
  by_cases hle : cardRange (p * p * p) A ≤ p * p
  · exact Nat.le_trans hle (Nat.le_max_left ..)
  · obtain ⟨g0, c, _, hc1, hcp, hA0, hAc⟩ := heis_exists_center_pair_of_gt_sq hp0 (Nat.lt_of_not_ge hle)
    let A' : Nat → Bool := fun v => A (heisMul p g0 v)
    have hA'free : Prog3APFreeHeis p A' := prog3APFree_left_trans hp0 hfree g0
    have hA'card : cardRange (p * p * p) A' = cardRange (p * p * p) A :=
      cardRange_bijection (p * p * p) (heisMul p g0) (heisMul p (heisInv p g0)) A
        (fun _ _ => heisIdx_lt hp0 _ _ _) (fun _ _ => heisIdx_lt hp0 _ _ _)
        (fun y hy => heisMul_inv_right hp0 g0 y hy) (fun x hx => heisMul_inv_left hp0 g0 x hx)
    have hcenter2 : 2 ≤ cardRange p A' := by
      have hsub : ∀ x ∈ [0, c], x ∈ (List.range p).filter A' := fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hp0, hA0⟩
        · exact List.mem_filter.mpr ⟨List.mem_range.mpr hcp, hAc⟩
      have hnd : ([0, c] : List Nat).Nodup := by simp; omega
      have hle2 := list_nodup_subset_len hnd hsub
      simpa [cardRange] using hle2
    have hdecomp := heis_pencil_decomp hp A'
    obtain ⟨hInf_free, hFin_free⟩ := heis_plane_3ap_free hp hA'free
    have hInf_le : cardRange (p * p) (fun u => A' (planeInf p u)) ≤ R := hplane _ hInf_free
    have hFin_le : sumNat (List.range p) (fun m => cardRange (p * p) (fun u => A' (planeEmbed p m u))) ≤ p * R := by
      have h := sumNat_le (List.range p) _ (fun _ => R) (fun m hm => hplane _ (hFin_free m (List.mem_range.mp hm)))
      rwa [sumNat_const, List.length_range] at h
    have h2p : 2 * p ≤ p * cardRange p A' := by
      rw [Nat.mul_comm 2 p]; exact Nat.mul_le_mul_left p hcenter2
    have htot : cardRange (p * p * p) A' + 2 * p ≤ (p + 1) * R := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_trans (by rw [← hA'card]; omega) (Nat.le_max_right ..)

/-- **Universal All-Odd-Prime Anisotropic Quadratic-Graph Lower Bound (`r_3^prog(Heis_3(𝔽_p)) ≥ p^2`):** -/
theorem heis_prog_lower_p_sq_all_odd_prime {p d : Nat}
    (hp : OddFieldMod p) (hd_lt : d < p) (hnsq : ∀ u : Nat, (u * u) % p ≠ d) :
    Prog3APFreeHeis p (heisQuadSet p d) ∧ cardRange (p * p * p) (heisQuadSet p d) = p * p := by
  rcases hp with ⟨hp3, hpodd, hdom⟩
  have hp0 : 0 < p := by omega
  have h2ne0 : 2 % p ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hcancel2 : ∀ t, (2 * t) % p = 0 → t % p = 0 := fun t ht => by
    rcases hdom 2 t ht with h2 | ht0
    · exact absurd h2 h2ne0
    · exact ht0
  constructor
  · intro g h hg hh hhne ⟨hA0, hA1, hA2⟩
    let a := heisX p g; let b := heisY p g; let c := heisZ p g
    let u := heisX p h; let v := heisY p h; let w := heisZ p h
    have hc1 := heis_coords_idx hp0 (a + u) (b + v) (c + w + a * v)
    have hgh : heisMul p g h = heisIdx p (a + u) (b + v) (c + w + a * v) := rfl
    have hgh2 : heisMul p (heisMul p g h) h =
        heisIdx p ((a + u) % p + u) ((b + v) % p + v) ((c + w + a * v) % p + w + (a + u) % p * v) := by
      unfold heisMul; dsimp only
      rw [hc1.1, hc1.2.1, hc1.2.2]
    have hc2 := heis_coords_idx hp0 ((a + u) % p + u) ((b + v) % p + v)
      ((c + w + a * v) % p + w + (a + u) % p * v)
    simp only [heisQuadSet, decide_eq_true_eq] at hA0 hA1 hA2
    rw [hgh, hc1.1, hc1.2.1, hc1.2.2] at hA1
    rw [hgh2, hc2.1, hc2.2.1, hc2.2.2] at hA2
    have hmod_int : ∀ x y : Nat, x % p = y % p → ((x : Int) - (y : Int)) % (p : Int) = 0 := fun x y hxy => by
      rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hxy, Int.sub_self, Int.zero_emod]
    have hadd0 : ∀ x y : Int, x % (p : Int) = 0 → y % (p : Int) = 0 → (x + y) % (p : Int) = 0 := fun x y hx hy => by
      rw [Int.add_emod, hx, hy, Int.add_zero, Int.zero_emod]
    have hsub0 : ∀ x y : Int, x % (p : Int) = 0 → y % (p : Int) = 0 → (x - y) % (p : Int) = 0 := fun x y hx hy => by
      rw [Int.sub_emod, hx, hy, Int.sub_self, Int.zero_emod]
    have hsm : ∀ x k : Int, (x - (p : Int) * k) % (p : Int) = 0 → x % (p : Int) = 0 := fun x k hx => by
      rw [show x = (x - (p : Int) * k) + (p : Int) * k by omega]
      exact hadd0 _ _ hx (Int.mul_emod_right _ _)
    let pI : Int := p
    let aI : Int := a; let bI : Int := b; let cI : Int := c
    let uI : Int := u; let vI : Int := v; let wI : Int := w; let dI : Int := d
    have hpd : ((p - d : Nat) : Int) = pI - dI := Int.ofNat_sub (Nat.le_of_lt hd_lt)
    have hE0 : (2 * cI - (aI * aI - dI * (bI * bI) + aI * bI)) % pI = 0 := by
      have h0 := hmod_int _ _ hA0
      have hcast : ((2 * c : Nat) : Int) - ((a * a + (p - d) * (b * b) + a * b : Nat) : Int) =
          (2 * cI - (aI * aI - dI * (bI * bI) + aI * bI)) - pI * (bI * bI) := by
        simp only [Int.natCast_add, Int.natCast_mul, hpd]; grind
      rw [hcast] at h0; exact hsm _ _ h0
    have hE1 : (2 * (cI + wI + aI * vI) -
        ((aI + uI) * (aI + uI) - dI * ((bI + vI) * (bI + vI)) + (aI + uI) * (bI + vI))) % pI = 0 := by
      have hA1' : (2 * (c + w + a * v)) % p =
          ((a + u) * (a + u) + (p - d) * ((b + v) * (b + v)) + (a + u) * (b + v)) % p := by
        have hl : (2 * ((c + w + a * v) % p)) % p = (2 * (c + w + a * v)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hr : (((a + u) % p) * ((a + u) % p) + (p - d) * (((b + v) % p) * ((b + v) % p)) +
            ((a + u) % p) * ((b + v) % p)) % p =
            ((a + u) * (a + u) + (p - d) * ((b + v) * (b + v)) + (a + u) * (b + v)) % p := by
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [← hl, hA1, hr]
      have h1 := hmod_int _ _ hA1'
      have hcast : ((2 * (c + w + a * v) : Nat) : Int) -
          (((a + u) * (a + u) + (p - d) * ((b + v) * (b + v)) + (a + u) * (b + v) : Nat) : Int) =
          (2 * (cI + wI + aI * vI) -
            ((aI + uI) * (aI + uI) - dI * ((bI + vI) * (bI + vI)) + (aI + uI) * (bI + vI))) -
          pI * ((bI + vI) * (bI + vI)) := by
        simp only [Int.natCast_add, Int.natCast_mul, hpd]; grind
      rw [hcast] at h1; exact hsm _ _ h1
    have hE2 : (2 * (cI + 2 * wI + 2 * aI * vI + uI * vI) -
        ((aI + 2 * uI) * (aI + 2 * uI) - dI * ((bI + 2 * vI) * (bI + 2 * vI)) +
         (aI + 2 * uI) * (bI + 2 * vI))) % pI = 0 := by
      have hA2' : (2 * (c + 2 * w + 2 * a * v + u * v)) % p =
          ((a + 2 * u) * (a + 2 * u) + (p - d) * ((b + 2 * v) * (b + 2 * v)) +
           (a + 2 * u) * (b + 2 * v)) % p := by
        have hl : (2 * (((c + w + a * v) % p + w + (a + u) % p * v) % p)) % p =
            (2 * (c + 2 * w + 2 * a * v + u * v)) % p := by
          have h1 : (2 * (((c + w + a * v) % p + w + (a + u) % p * v) % p)) % p =
              (2 * (c + w + a * v + w + (a + u) * v)) % p := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [h1]; congr 2; grind
        have hr : ((((a + u) % p + u) % p) * (((a + u) % p + u) % p) +
            (p - d) * ((((b + v) % p + v) % p) * (((b + v) % p + v) % p)) +
            (((a + u) % p + u) % p) * (((b + v) % p + v) % p)) % p =
            ((a + 2 * u) * (a + 2 * u) + (p - d) * ((b + 2 * v) * (b + 2 * v)) +
             (a + 2 * u) * (b + 2 * v)) % p := by
          have h1 : ((((a + u) % p + u) % p) * (((a + u) % p + u) % p) +
              (p - d) * ((((b + v) % p + v) % p) * (((b + v) % p + v) % p)) +
              (((a + u) % p + u) % p) * (((b + v) % p + v) % p)) % p =
              ((a + u + u) * (a + u + u) + (p - d) * ((b + v + v) * (b + v + v)) +
               (a + u + u) * (b + v + v)) % p := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [h1]; congr 1; grind
        rw [← hl, hA2, hr]
      have h2 := hmod_int _ _ hA2'
      have hcast : ((2 * (c + 2 * w + 2 * a * v + u * v) : Nat) : Int) -
          (((a + 2 * u) * (a + 2 * u) + (p - d) * ((b + 2 * v) * (b + 2 * v)) +
            (a + 2 * u) * (b + 2 * v) : Nat) : Int) =
          (2 * (cI + 2 * wI + 2 * aI * vI + uI * vI) -
            ((aI + 2 * uI) * (aI + 2 * uI) - dI * ((bI + 2 * vI) * (bI + 2 * vI)) +
             (aI + 2 * uI) * (bI + 2 * vI))) -
          pI * ((bI + 2 * vI) * (bI + 2 * vI)) := by
        simp only [Int.natCast_add, Int.natCast_mul, hpd]; grind
      rw [hcast] at h2; exact hsm _ _ h2
    -- Second difference `E2 - 2*E1 + E0 = -2 * (u^2 - d * v^2) ≡ 0 (mod p)`!
    have h2diff : ((-2 : Int) * (uI * uI - dI * (vI * vI))) % pI = 0 := by
      have hid : (-2 : Int) * (uI * uI - dI * (vI * vI)) =
          (2 * (cI + 2 * wI + 2 * aI * vI + uI * vI) -
            ((aI + 2 * uI) * (aI + 2 * uI) - dI * ((bI + 2 * vI) * (bI + 2 * vI)) +
             (aI + 2 * uI) * (bI + 2 * vI))) -
          2 * (2 * (cI + wI + aI * vI) -
            ((aI + uI) * (aI + uI) - dI * ((bI + vI) * (bI + vI)) + (aI + uI) * (bI + vI))) +
          (2 * cI - (aI * aI - dI * (bI * bI) + aI * bI)) := by grind
      rw [hid]
      exact hadd0 _ _ (hsub0 _ _ hE2 (by rw [Int.mul_emod, hE1, Int.mul_zero, Int.zero_emod])) hE0
    have hquad_zero : (u * u + (p - d) * (v * v)) % p = 0 := by
      have hpos2 : (2 * (u * u + (p - d) * (v * v))) % p = 0 := by
        have hI : (((2 * (u * u + (p - d) * (v * v)) : Nat) : Int)) % pI = 0 := by
          have hcast : ((2 * (u * u + (p - d) * (v * v)) : Nat) : Int) =
              -((-2 : Int) * (uI * uI - dI * (vI * vI))) + pI * (2 * (vI * vI)) := by
            simp only [Int.natCast_add, Int.natCast_mul, hpd]; grind
          rw [hcast]
          have hneg0 : (-((-2 : Int) * (uI * uI - dI * (vI * vI)))) % pI = 0 := by
            obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h2diff
            exact Int.emod_eq_zero_of_dvd ⟨-k, by rw [hk]; grind⟩
          exact hadd0 _ _ hneg0 (Int.mul_emod_right _ _)
        rw [← Int.natCast_emod] at hI; exact Int.ofNat.inj hI
      exact hcancel2 _ hpos2
    have huv0 : u = 0 ∧ v = 0 := by
      have hult : u < p := Nat.div_lt_of_lt_mul hh
      have hvlt : v < p := Nat.mod_lt _ hp0
      by_cases hv0 : v = 0
      · rw [hv0] at hquad_zero
        simp only [Nat.mul_zero, Nat.add_zero] at hquad_zero
        rcases hdom u u hquad_zero with hu | hu <;>
          (rw [Nat.mod_eq_of_lt hult] at hu; exact ⟨hu, hv0⟩)
      · exfalso
        have hvnz : v % p ≠ 0 := by rw [Nat.mod_eq_of_lt hvlt]; exact hv0
        obtain ⟨vi, _, hvinv⟩ := oddField_exists_inv ⟨hp3, hpodd, hdom⟩ hvnz
        have hsq : ((u * vi) % p * ((u * vi) % p)) % p = d := by
          have h1 : (u * u) % p = (d * (v * v)) % p := by
            have hI : (((u * u : Nat) : Int) - ((d * (v * v) : Nat) : Int)) % pI = 0 := by
              have hqI : ((u * u + (p - d) * (v * v) : Nat) : Int) % pI = 0 := by
                rw [← Int.natCast_emod, hquad_zero]; rfl
              have hc : ((u * u + (p - d) * (v * v) : Nat) : Int) =
                  (((u * u : Nat) : Int) - ((d * (v * v) : Nat) : Int)) + pI * ((v * v : Nat) : Int) := by
                simp only [Int.natCast_add, Int.natCast_mul, hpd]; grind
              rw [hc] at hqI
              exact hsm _ (-(vI * vI)) (by simpa [Int.mul_neg] using hqI)
            have hm := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hI
            rw [← Int.natCast_emod, ← Int.natCast_emod] at hm
            exact Int.ofNat.inj hm
          calc ((u * vi) % p * ((u * vi) % p)) % p
              = ((u * vi) * (u * vi)) % p := by simp only [Nat.mul_mod, Nat.mod_mod]
            _ = ((u * u) * (vi * vi)) % p := by congr 1; grind
            _ = ((u * u) % p * ((vi * vi) % p)) % p := Nat.mul_mod _ _ p
            _ = ((d * (v * v)) % p * ((vi * vi) % p)) % p := by rw [h1]
            _ = ((d * (v * v)) * (vi * vi)) % p := (Nat.mul_mod _ _ p).symm
            _ = (d * ((v * vi) * (v * vi))) % p := by congr 1; grind
            _ = (d % p * (((v * vi) % p * ((v * vi) % p)) % p)) % p := by
                rw [Nat.mul_mod d, Nat.mul_mod (v * vi) (v * vi)]
            _ = d := by
                have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
                rw [hvinv, Nat.one_mul, h1p, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hd_lt]
        exact hnsq ((u * vi) % p) hsq
    -- With `u = 0, v = 0`, `E1 - E0 = 2 * w ≡ 0 (mod p)` forces `w = 0`, contradicting `h ≠ 0`!
    have hwlt : w < p := Nat.mod_lt _ hp0
    have hw0 : w = 0 := by
      have hu0 : uI = 0 := by simp [uI, huv0.1]
      have hv0 : vI = 0 := by simp [vI, huv0.2]
      rw [hu0, hv0] at hE1
      have h2wI : (2 * wI) % pI = 0 := by
        have hsub := hsub0 _ _ hE1 hE0
        have heq : (2 * (cI + wI + aI * 0) - ((aI + 0) * (aI + 0) - dI * ((bI + 0) * (bI + 0)) + (aI + 0) * (bI + 0))) -
                   (2 * cI - (aI * aI - dI * (bI * bI) + aI * bI)) = 2 * wI := by grind
        rwa [heq] at hsub
      have h2w : (2 * w) % p = 0 := by
        have : ((2 * w : Nat) : Int) % pI = 0 := by simpa [wI, pI] using h2wI
        rw [← Int.natCast_emod] at this; exact Int.ofNat.inj this
      have := hcancel2 w h2w; rwa [Nat.mod_eq_of_lt hwlt] at this
    have hheq : h = 0 := by
      rw [← heisIdx_of_lt hp0 hh]; change heisIdx p u v w = 0
      rw [huv0.1, huv0.2, hw0]; simp [heisIdx]
    exact hhne hheq
  · -- Exact cardinality `p * p`: for each `(x, y) ∈ 𝔽_p²`, unique `z = ((p+1)/2 * (x^2 + (p-d) y^2 + xy)) % p`!
    let h2 := (p + 1) / 2
    have h2h : (2 * h2) % p = 1 := by
      dsimp only [h2]
      rw [show 2 * ((p + 1) / 2) = p + 1 by omega, Nat.add_mod, Nat.mod_self, Nat.zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    rw [cardRange_eq_sumNat, sumNat_range_mul (p * p) p]
    have hfib1 : ∀ f ∈ List.range (p * p),
        sumNat (List.range p) (fun z => if heisQuadSet p d (f * p + z) then 1 else 0) = 1 := by
      intro f hf
      have hflt := List.mem_range.mp hf
      let x := f / p; let y := f % p
      let rhs := (x * x + (p - d) * (y * y) + x * y) % p
      let z0 := (h2 * rhs) % p
      have hz0_lt : z0 < p := Nat.mod_lt _ hp0
      have huniq : ∀ z ∈ List.range p,
          (if heisQuadSet p d (f * p + z) then 1 else 0) = (if z = z0 then 1 else 0) := by
        intro z hz
        have hzlt := List.mem_range.mp hz
        have hfx : heisX p (f * p + z) = x := by
          unfold heisX; dsimp only [x]
          rw [← Nat.div_div_eq_div_mul, Nat.add_comm (f * p) z, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hzlt, Nat.zero_add]
        have hfy : heisY p (f * p + z) = y := by
          unfold heisY; dsimp only [y]
          rw [Nat.add_comm (f * p) z, Nat.add_mul_div_right _ _ hp0, Nat.div_eq_of_lt hzlt, Nat.zero_add]
        have hfz : heisZ p (f * p + z) = z := by
          unfold heisZ
          rw [Nat.add_comm (f * p) z, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hzlt]
        have hiff : (2 * z) % p = rhs ↔ z = z0 := by
          constructor
          · intro h2z
            have hz1 : (h2 * ((2 * z) % p)) % p = z := by
              calc (h2 * ((2 * z) % p)) % p = (h2 * (2 * z)) % p := by simp only [Nat.mul_mod, Nat.mod_mod]
                _ = ((2 * h2) * z) % p := by congr 1; grind
                _ = ((2 * h2) % p * (z % p)) % p := Nat.mul_mod _ _ p
                _ = z := by rw [h2h, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hzlt]
            rw [← hz1, h2z]
          · intro heq; subst heq; dsimp only [z0]
            calc (2 * ((h2 * rhs) % p)) % p = (2 * (h2 * rhs)) % p := by simp only [Nat.mul_mod, Nat.mod_mod]
              _ = ((2 * h2) * rhs) % p := by rw [Nat.mul_assoc]
              _ = ((2 * h2) % p * (rhs % p)) % p := Nat.mul_mod _ _ p
              _ = rhs := by rw [h2h, Nat.one_mul, Nat.mod_mod, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)]
        unfold heisQuadSet; dsimp only; rw [hfx, hfy, hfz]
        by_cases hzz0 : z = z0
        · have htr : decide ((2 * z) % p = (x * x + (p - d) * (y * y) + x * y) % p) = true :=
            decide_eq_true (hiff.mpr hzz0)
          rw [htr]; simp [hzz0]
        · have hfa : decide ((2 * z) % p = (x * x + (p - d) * (y * y) + x * y) % p) = false :=
            decide_eq_false (fun hc => hzz0 (hiff.mp hc))
          rw [hfa]; simp [hzz0]
      rw [sumNat_congr _ _ _ huniq]
      have hsingle : ∀ k : Nat, sumNat (List.range k) (fun z => if z = z0 then 1 else 0) = if z0 < k then 1 else 0 := by
        intro k; induction k with
        | zero => simp [sumNat]
        | succ k ihk =>
          have happ : ∀ l1 l2 g, sumNat (l1 ++ l2) g = sumNat l1 g + sumNat l2 g := by
            intro l1 l2 g; induction l1 with
            | nil => simp [sumNat]
            | cons a t ih1 => rw [List.cons_append, sumNat_cons, sumNat_cons, ih1]; omega
          rw [List.range_succ, happ, ihk, sumNat_cons, show sumNat [] _ = 0 from rfl]
          by_cases h1 : z0 < k
          · have h2 : k ≠ z0 := by omega
            simp [h1, h2, show z0 < k + 1 by omega]
          · by_cases h2 : k = z0
            · subst h2; simp [h1]
            · simp [h1, h2, show ¬ (z0 < k + 1) by omega]
      rw [hsingle p]; simp [hz0_lt]
    rw [sumNat_congr _ _ _ hfib1, sumNat_const, List.length_range, Nat.mul_one]

/-! ### Part 3: Generic Pure-Kernel `enumIndep` Complete Enumerator (Zero `native_decide`) -/

/-- Exact structurally-recursive enumerator of all `k`-element extensions of `chosen` from `avail`
    satisfying `okAdd` (pure structural recursion on `avail : List Nat` → 100% kernel-reducible!). -/
def enumIndep (okAdd : List Nat → Nat → Bool) (k : Nat) (chosen : List Nat) : List Nat → List (List Nat)
  | [] => if k == 0 then [chosen] else []
  | v :: rest =>
      match k with
      | 0 => [chosen]
      | k' + 1 =>
          let withV := if okAdd chosen v then enumIndep okAdd k' (v :: chosen) rest else []
          withV ++ enumIndep okAdd (k' + 1) chosen rest

/-- **Completeness of `enumIndep` (pure structural induction on `avail`):** -/
theorem enumIndep_complete (okAdd : List Nat → Nat → Bool) (A : Nat → Bool)
    (hok : ∀ S : List Nat, (∀ u ∈ S, A u = true) → ∀ v : Nat, A v = true → v ∉ S → okAdd S v = true) :
    ∀ (avail : List Nat) (k : Nat) (chosen : List Nat),
      avail.Nodup → chosen.Nodup →
      (∀ u ∈ chosen, u ∉ avail) →
      (∀ u ∈ chosen, A u = true) →
      k ≤ (avail.filter A).length →
      ∃ L ∈ enumIndep okAdd k chosen avail,
        L.Nodup ∧ L.length = k + chosen.length ∧
        (∀ u ∈ L, A u = true) ∧ (∀ u ∈ chosen, u ∈ L) ∧ (∀ u ∈ L, u ∈ chosen ∨ u ∈ avail) := by
  intro avail; induction avail with
  | nil =>
    intro k chosen _ hch_nd _ hchA hk
    simp only [List.filter_nil, List.length_nil] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨chosen, by simp [enumIndep], hch_nd, by omega, hchA, fun _ h => h, fun _ h => Or.inl h⟩
  | cons v rest ih =>
    intro k chosen hav_nd hch_nd hdisj hchA hk
    cases k with
    | zero =>
      exact ⟨chosen, by simp [enumIndep], hch_nd, by omega, hchA, fun _ h => h, fun _ h => Or.inl h⟩
    | succ k' =>
      rw [List.nodup_cons] at hav_nd
      simp only [List.filter_cons] at hk
      unfold enumIndep; dsimp only
      cases hAv : A v with
      | true =>
        simp only [hAv, ↓reduceIte, List.length_cons] at hk
        have hv_not_ch : v ∉ chosen := fun hm => hdisj v hm (List.mem_cons_self ..)
        have hok_v : okAdd chosen v = true := hok chosen hchA v hAv hv_not_ch
        simp only [hok_v, ↓reduceIte]
        obtain ⟨L, hLmem, hLnd, hLlen, hLA, hLch, hLdom⟩ :=
          ih k' (v :: chosen) hav_nd.2 (List.nodup_cons.mpr ⟨hv_not_ch, hch_nd⟩)
            (fun u hu hm => by
              rcases List.mem_cons.mp hu with rfl | h
              · exact hav_nd.1 hm
              · exact hdisj u h (List.mem_cons_of_mem v hm))
            (fun u hu => by
              rcases List.mem_cons.mp hu with rfl | h
              · exact hAv
              · exact hchA u h)
            (by omega)
        refine ⟨L, List.mem_append_left _ hLmem, hLnd, by simp only [List.length_cons] at hLlen; omega, hLA,
          fun u hu => hLch u (List.mem_cons_of_mem v hu), fun u hu => ?_⟩
        rcases hLdom u hu with hvc | hr
        · rcases List.mem_cons.mp hvc with rfl | h
          · exact Or.inr (List.mem_cons_self ..)
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem v hr)
      | false =>
        simp only [hAv, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨L, hLmem, hLnd, hLlen, hLA, hLch, hLdom⟩ :=
          ih (k' + 1) chosen hav_nd.2 hch_nd
            (fun u hu hm => hdisj u hu (List.mem_cons_of_mem v hm)) hchA hk
        refine ⟨L, List.mem_append_right _ hLmem, hLnd, hLlen, hLA, hLch, fun u hu => ?_⟩
        rcases hLdom u hu with hc | hr
        · exact Or.inl hc
        · exact Or.inr (List.mem_cons_of_mem v hr)

/-! ### Part 4: CROWN THEOREM 4B — World-First Pure-Kernel Exact `r_3^{prog}(Heis_3(𝔽_5)) = 25` -/

private theorem oddField_5 : OddFieldMod 5 := by
  refine ⟨by decide, by decide, fun a b h => ?_⟩
  have hfin : ∀ x y : Fin 5, (x.val * y.val) % 5 = 0 → x.val = 0 ∨ y.val = 0 := by decide
  rw [Nat.mul_mod] at h
  rcases hfin ⟨a % 5, Nat.mod_lt a (by decide)⟩ ⟨b % 5, Nat.mod_lt b (by decide)⟩ h with ha | hb
  · exact Or.inl ha
  · exact Or.inr hb

/-- 3-AP compatibility check for adding `v` to `S` in `𝔽_5²` (`x*5 + y < 25`). -/
def okPlane5 (S : List Nat) (v : Nat) : Bool :=
  let xv := v / 5; let yv := v % 5
  S.all (fun a => S.all (fun b =>
    if a == b then true
    else
      let xa := a / 5; let ya := a % 5
      let xb := b / 5; let yb := b % 5
      !(((xa + xv) % 5 == (2 * xb) % 5 && (ya + yv) % 5 == (2 * yb) % 5) ||
        ((xb + xv) % 5 == (2 * xa) % 5 && (yb + yv) % 5 == (2 * ya) % 5) ||
        ((xa + xb) % 5 == (2 * xv) % 5 && (ya + yb) % 5 == (2 * yv) % 5))))

private theorem okPlane5_of_free {B : Nat → Bool} (hfree : Is3APFreePlane 5 B)
    (S : List Nat) (hSlt : ∀ u ∈ S, u < 25) (hSB : ∀ u ∈ S, B u = true)
    (v : Nat) (hvlt : v < 25) (hBv : B v = true) (hvnot : v ∉ S) :
    okPlane5 S v = true := by
  unfold okPlane5
  rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro b hb
  by_cases hab : a = b
  · simp [hab]
  · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true',
               Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    have hav : a ≠ v := fun h => hvnot (h ▸ ha)
    have hbv : b ≠ v := fun h => hvnot (h ▸ hb)
    have halt := hSlt a ha; have hblt := hSlt b hb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h1 : (a / 5 + v / 5) % 5 = (2 * (b / 5)) % 5
      · right; intro h2; exact hfree a b v halt hblt hvlt hab hbv hav h1 h2 ⟨hSB a ha, hSB b hb, hBv⟩
      · exact Or.inl h1
    · by_cases h1 : (b / 5 + v / 5) % 5 = (2 * (a / 5)) % 5
      · right; intro h2; exact hfree b a v hblt halt hvlt (Ne.symm hab) hav hbv h1 h2 ⟨hSB b hb, hSB a ha, hBv⟩
      · exact Or.inl h1
    · by_cases h1 : (a / 5 + b / 5) % 5 = (2 * (v / 5)) % 5
      · right; intro h2; exact hfree a v b halt hvlt hblt hav (Ne.symm hbv) hab h1 h2 ⟨hSB a ha, hBv, hSB b hb⟩
      · exact Or.inl h1

/-- Exact affine plane map in `𝔽_5²`: `(x, y) ↦ (x0 + a*x + b*y, y0 + c*x + d*y) mod 5`. -/
private def affPlane5 (x0 y0 a b c d u : Nat) : Nat :=
  ((x0 + a * (u / 5) + b * (u % 5)) % 5) * 5 + (y0 + c * (u / 5) + d * (u % 5)) % 5

/-- Pure-kernel proof of `r_3(𝔽_5²) ≤ 6` via affine normalization to `{0, 5, 1}` + `enumIndep` (0 `native_decide`)! -/
private theorem plane5_r3_le_6 (B : Nat → Bool) (hfree : Is3APFreePlane 5 B) :
    cardRange 25 B ≤ 6 := by
  by_cases hle : cardRange 25 B ≤ 6
  · exact hle
  · exfalso
    -- Since `7 ≤ |B|` and every line in `𝔽_5²` has at most `5` points, pick `p0, p1, p2 ∈ B` non-collinear!
    let pts := (List.range 25).filter B
    have hplen : 7 ≤ pts.length := by dsimp only [pts]; unfold cardRange at hle; omega
    have hnd : pts.Nodup := nodup_filter_list B (@List.nodup_range 25)
    match hpts : pts with
    | [] => simp at hplen
    | [_] => simp at hplen
    | p0 :: p1 :: rest =>
      have hp0_m : p0 ∈ pts := by rw [hpts]; exact List.mem_cons_self ..
      have hp1_m : p1 ∈ pts := by rw [hpts]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hp01 : p0 ≠ p1 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have hp0_lt : p0 < 25 := List.mem_range.mp (List.mem_filter.mp hp0_m).1
      have hp1_lt : p1 < 25 := List.mem_range.mp (List.mem_filter.mp hp1_m).1
      have hBp0 : B p0 = true := (List.mem_filter.mp hp0_m).2
      have hBp1 : B p1 = true := (List.mem_filter.mp hp1_m).2
      -- Find `p2 ∈ pts` not on the affine line through `p0, p1` (`det(p1-p0, p2-p0) % 5 ≠ 0`)!
      let dx1 := (p1 / 5 + 5 - p0 / 5) % 5; let dy1 := (p1 % 5 + 5 - p0 % 5) % 5
      let offLine := pts.filter (fun p =>
        let dx2 := (p / 5 + 5 - p0 / 5) % 5; let dy2 := (p % 5 + 5 - p0 % 5) % 5
        decide ((dx1 * dy2 + 4 * dy1 * dx2) % 5 ≠ 0))
      have hoff_ne : offLine ≠ [] := by
        intro hnil
        have hline5 : ∀ u v : Fin 25, u.val ≠ v.val →
            ((List.range 25).filter (fun p =>
              let ax := (v.val / 5 + 5 - u.val / 5) % 5; let ay := (v.val % 5 + 5 - u.val % 5) % 5
              let bx := (p / 5 + 5 - u.val / 5) % 5; let by_ := (p % 5 + 5 - u.val % 5) % 5
              decide ((ax * by_ + 4 * ay * bx) % 5 = 0))).length = 5 := by decide +kernel
        have hsub : ∀ p ∈ p0 :: p1 :: rest, p ∈ (List.range 25).filter (fun p =>
            let ax := dx1; let ay := dy1
            let bx := (p / 5 + 5 - p0 / 5) % 5; let by_ := (p % 5 + 5 - p0 % 5) % 5
            decide ((ax * by_ + 4 * ay * bx) % 5 = 0)) := fun p hp => by
          have hp' : p ∈ pts := hpts.symm ▸ hp
          rw [List.mem_filter]; refine ⟨(List.mem_filter.mp hp').1, ?_⟩
          rw [decide_eq_true_eq]
          by_cases hz : (dx1 * ((p % 5 + 5 - p0 % 5) % 5) + 4 * dy1 * ((p / 5 + 5 - p0 / 5) % 5)) % 5 = 0
          · exact hz
          · exfalso
            have hm : p ∈ offLine := List.mem_filter.mpr ⟨hp', decide_eq_true hz⟩
            rw [hnil] at hm; cases hm
        have hle5 := list_nodup_subset_len hnd hsub
        dsimp only [dx1, dy1] at hle5
        have h5 := hline5 ⟨p0, hp0_lt⟩ ⟨p1, hp1_lt⟩ hp01
        dsimp only at h5
        omega
      match hoff : offLine with
      | [] => exfalso; exact hoff_ne rfl
      | p2 :: _ =>
        have hp2_off : p2 ∈ offLine := by rw [hoff]; exact List.mem_cons_self ..
        have hp2_m : p2 ∈ pts := (List.mem_filter.mp hp2_off).1
        have hp2_lt : p2 < 25 := List.mem_range.mp (List.mem_filter.mp hp2_m).1
        have hBp2 : B p2 = true := (List.mem_filter.mp hp2_m).2
        have hdet : (dx1 * ((p2 % 5 + 5 - p0 % 5) % 5) + 4 * dy1 * ((p2 / 5 + 5 - p0 / 5) % 5)) % 5 ≠ 0 :=
          of_decide_eq_true (List.mem_filter.mp hp2_off).2
        let a := dx1; let c := dy1
        let b := (p2 / 5 + 5 - p0 / 5) % 5; let d := (p2 % 5 + 5 - p0 % 5) % 5
        let x0 := p0 / 5; let y0 := p0 % 5
        have ha5 : a < 5 := Nat.mod_lt _ (by decide)
        have hb5 : b < 5 := Nat.mod_lt _ (by decide)
        have hc5 : c < 5 := Nat.mod_lt _ (by decide)
        have hd5 : d < 5 := Nat.mod_lt _ (by decide)
        have hx05 : x0 < 5 := Nat.div_lt_of_lt_mul hp0_lt
        have hy05 : y0 < 5 := Nat.mod_lt _ (by decide)
        have hdet' : (a * d + 4 * b * c) % 5 ≠ 0 := by
          have : a * d + 4 * b * c = dx1 * ((p2 % 5 + 5 - p0 % 5) % 5) + 4 * dy1 * ((p2 / 5 + 5 - p0 / 5) % 5) := by
            dsimp only [a, b, c, d]; grind
          rw [this]; exact hdet
        let det := (a * d + 4 * b * c) % 5
        let invDet := (det * det * det) % 5
        let a' := (d * invDet) % 5; let b' := ((5 - b) * invDet) % 5
        let c' := ((5 - c) * invDet) % 5; let d' := (a * invDet) % 5
        let x0' := (5 - (a' * x0 + b' * y0) % 5) % 5
        let y0' := (5 - (c' * x0 + d' * y0) % 5) % 5
        have hmat5 : (a * a' + b * c') % 5 = 1 ∧ (a * b' + b * d') % 5 = 0 ∧
            (c * a' + d * c') % 5 = 0 ∧ (c * b' + d * d') % 5 = 1 ∧
            (a' * a + b' * c) % 5 = 1 ∧ (a' * b + b' * d) % 5 = 0 ∧
            (c' * a + d' * c) % 5 = 0 ∧ (c' * b + d' * d) % 5 = 1 := by
          have hfin : ∀ a0 b0 c0 d0 : Fin 5, (a0.val * d0.val + 4 * b0.val * c0.val) % 5 ≠ 0 →
              let dt := (a0.val * d0.val + 4 * b0.val * c0.val) % 5
              let idt := (dt * dt * dt) % 5
              let a1 := (d0.val * idt) % 5; let b1 := ((5 - b0.val) * idt) % 5
              let c1 := ((5 - c0.val) * idt) % 5; let d1 := (a0.val * idt) % 5
              (a0.val * a1 + b0.val * c1) % 5 = 1 ∧ (a0.val * b1 + b0.val * d1) % 5 = 0 ∧
              (c0.val * a1 + d0.val * c1) % 5 = 0 ∧ (c0.val * b1 + d0.val * d1) % 5 = 1 ∧
              (a1 * a0.val + b1 * c0.val) % 5 = 1 ∧ (a1 * b0.val + b1 * d0.val) % 5 = 0 ∧
              (c1 * a0.val + d1 * c0.val) % 5 = 0 ∧ (c1 * b0.val + d1 * d0.val) % 5 = 1 := by decide +kernel
          exact hfin ⟨a, ha5⟩ ⟨b, hb5⟩ ⟨c, hc5⟩ ⟨d, hd5⟩ hdet'
        have hfg : ∀ u, u < 25 → affPlane5 x0 y0 a b c d (affPlane5 x0' y0' a' b' c' d' u) = u := by
          intro u hu
          have hux : u / 5 < 5 := Nat.div_lt_of_lt_mul hu; have huy : u % 5 < 5 := Nat.mod_lt _ (by decide)
          unfold affPlane5
          have hlt2 := Nat.mod_lt (y0' + c' * (u / 5) + d' * (u % 5)) (by decide : 0 < 5)
          have hd1 : ((x0' + a' * (u / 5) + b' * (u % 5)) % 5 * 5 + (y0' + c' * (u / 5) + d' * (u % 5)) % 5) / 5 =
                     (x0' + a' * (u / 5) + b' * (u % 5)) % 5 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5), Nat.div_eq_of_lt hlt2, Nat.zero_add]
          have hm1 : ((x0' + a' * (u / 5) + b' * (u % 5)) % 5 * 5 + (y0' + c' * (u / 5) + d' * (u % 5)) % 5) % 5 =
                     (y0' + c' * (u / 5) + d' * (u % 5)) % 5 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
          rw [hd1, hm1]
          have h5_cancel : ∀ (k0 m1 m2 : Nat), (k0 = 0 ∨ k0 = 1) → (m1 * a' + m2 * c') % 5 = k0 → (m1 * b' + m2 * d') % 5 = 1 - k0 →
              (if k0 = 1 then x0 else y0) < 5 →
              ((if k0 = 1 then x0 else y0) + m1 * x0' + m2 * y0') % 5 = 0 := by
            intro k0 m1 m2 hk01 h1 h2 hlt_k
            have hs1 := Nat.mod_lt (a' * x0 + b' * y0) (by decide : 0 < 5)
            have hs2 := Nat.mod_lt (c' * x0 + d' * y0) (by decide : 0 < 5)
            have hA : (m1 * x0' + m2 * y0') % 5 =
                      (m1 * (5 - (a' * x0 + b' * y0) % 5) + m2 * (5 - (c' * x0 + d' * y0) % 5)) % 5 := by
              dsimp only [x0', y0']; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hlin : (m1 * ((a' * x0 + b' * y0) % 5) + m2 * ((c' * x0 + d' * y0) % 5)) % 5 =
                        ((m1 * a' + m2 * c') * x0 + (m1 * b' + m2 * d') * y0) % 5 := by
              have hL : (m1 * ((a' * x0 + b' * y0) % 5) + m2 * ((c' * x0 + d' * y0) % 5)) % 5 =
                        (m1 * (a' * x0 + b' * y0) + m2 * (c' * x0 + d' * y0)) % 5 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              rw [hL]; congr 1; grind
            have hC : ((m1 * a' + m2 * c') * x0 + (m1 * b' + m2 * d') * y0) % 5 =
                      (if k0 = 1 then x0 else y0) % 5 := by
              rw [Nat.add_mod, Nat.mul_mod (m1 * a' + m2 * c'), Nat.mul_mod (m1 * b' + m2 * d'), h1, h2]
              rcases hk01 with rfl | rfl <;> simp
            have hsum5 : (m1 * (5 - (a' * x0 + b' * y0) % 5) + m2 * (5 - (c' * x0 + d' * y0) % 5) +
                          (m1 * ((a' * x0 + b' * y0) % 5) + m2 * ((c' * x0 + d' * y0) % 5))) = 5 * (m1 + m2) := by
              have e1 : m1 * (5 - (a' * x0 + b' * y0) % 5) + m1 * ((a' * x0 + b' * y0) % 5) = 5 * m1 := by
                rw [← Nat.mul_add, show 5 - (a' * x0 + b' * y0) % 5 + (a' * x0 + b' * y0) % 5 = 5 by omega, Nat.mul_comm]
              have e2 : m2 * (5 - (c' * x0 + d' * y0) % 5) + m2 * ((c' * x0 + d' * y0) % 5) = 5 * m2 := by
                rw [← Nat.mul_add, show 5 - (c' * x0 + d' * y0) % 5 + (c' * x0 + d' * y0) % 5 = 5 by omega, Nat.mul_comm]
              omega
            have hD : ((if k0 = 1 then x0 else y0) + (m1 * (5 - (a' * x0 + b' * y0) % 5) + m2 * (5 - (c' * x0 + d' * y0) % 5))) % 5 = 0 := by
              have hstep : (((if k0 = 1 then x0 else y0) + (m1 * (5 - (a' * x0 + b' * y0) % 5) + m2 * (5 - (c' * x0 + d' * y0) % 5))) % 5 +
                            (if k0 = 1 then x0 else y0) % 5) % 5 = (if k0 = 1 then x0 else y0) % 5 := by
                conv => lhs; rw [← hC, ← hlin, ← Nat.add_mod, Nat.add_assoc, hsum5, Nat.add_mul_mod_self_left]
              have hlt1 := Nat.mod_lt ((if k0 = 1 then x0 else y0) + (m1 * (5 - (a' * x0 + b' * y0) % 5) + m2 * (5 - (c' * x0 + d' * y0) % 5))) (by decide : 0 < 5)
              have hlt2' := Nat.mod_lt (if k0 = 1 then x0 else y0) (by decide : 0 < 5)
              omega
            rw [Nat.add_assoc, Nat.add_mod (if k0 = 1 then x0 else y0), hA, ← Nat.add_mod]; exact hD
          have hx_eq : (x0 + a * ((x0' + a' * (u / 5) + b' * (u % 5)) % 5) + b * ((y0' + c' * (u / 5) + d' * (u % 5)) % 5)) % 5 = u / 5 := by
            have h0 : (x0 + a * x0' + b * y0') % 5 = 0 := by
              simpa using h5_cancel 1 a b (Or.inr rfl) hmat5.1 hmat5.2.1 hx05
            have hL : (x0 + a * ((x0' + a' * (u / 5) + b' * (u % 5)) % 5) + b * ((y0' + c' * (u / 5) + d' * (u % 5)) % 5)) % 5 =
                      (x0 + a * (x0' + a' * (u / 5) + b' * (u % 5)) + b * (y0' + c' * (u / 5) + d' * (u % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR : ((x0 + a * x0' + b * y0') % 5 + ((a * a' + b * c') % 5) * (u / 5) + ((a * b' + b * d') % 5) * (u % 5)) % 5 =
                      ((x0 + a * x0' + b * y0') + (a * a' + b * c') * (u / 5) + (a * b' + b * d') * (u % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hmid : x0 + a * (x0' + a' * (u / 5) + b' * (u % 5)) + b * (y0' + c' * (u / 5) + d' * (u % 5)) =
                        (x0 + a * x0' + b * y0') + (a * a' + b * c') * (u / 5) + (a * b' + b * d') * (u % 5) := by grind
            rw [hL, hmid, ← hR, h0, hmat5.1, hmat5.2.1]; simp [Nat.mod_eq_of_lt hux]
          have hy_eq : (y0 + c * ((x0' + a' * (u / 5) + b' * (u % 5)) % 5) + d * ((y0' + c' * (u / 5) + d' * (u % 5)) % 5)) % 5 = u % 5 := by
            have h0 : (y0 + c * x0' + d * y0') % 5 = 0 := by
              simpa using h5_cancel 0 c d (Or.inl rfl) hmat5.2.2.1 hmat5.2.2.2.1 hy05
            have hL : (y0 + c * ((x0' + a' * (u / 5) + b' * (u % 5)) % 5) + d * ((y0' + c' * (u / 5) + d' * (u % 5)) % 5)) % 5 =
                      (y0 + c * (x0' + a' * (u / 5) + b' * (u % 5)) + d * (y0' + c' * (u / 5) + d' * (u % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR : ((y0 + c * x0' + d * y0') % 5 + ((c * a' + d * c') % 5) * (u / 5) + ((c * b' + d * d') % 5) * (u % 5)) % 5 =
                      ((y0 + c * x0' + d * y0') + (c * a' + d * c') * (u / 5) + (c * b' + d * d') * (u % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hmid : y0 + c * (x0' + a' * (u / 5) + b' * (u % 5)) + d * (y0' + c' * (u / 5) + d' * (u % 5)) =
                        (y0 + c * x0' + d * y0') + (c * a' + d * c') * (u / 5) + (c * b' + d * d') * (u % 5) := by grind
            rw [hL, hmid, ← hR, h0, hmat5.2.2.1, hmat5.2.2.2.1]; simp [Nat.mod_eq_of_lt huy]
          rw [hx_eq, hy_eq, Nat.mul_comm (u / 5) 5]; exact Nat.div_add_mod u 5
        have hgf : ∀ u, u < 25 → affPlane5 x0' y0' a' b' c' d' (affPlane5 x0 y0 a b c d u) = u := by
          intro u hu
          have hux : u / 5 < 5 := Nat.div_lt_of_lt_mul hu; have huy : u % 5 < 5 := Nat.mod_lt _ (by decide)
          unfold affPlane5
          have hlt2 := Nat.mod_lt (y0 + c * (u / 5) + d * (u % 5)) (by decide : 0 < 5)
          have hd1 : ((x0 + a * (u / 5) + b * (u % 5)) % 5 * 5 + (y0 + c * (u / 5) + d * (u % 5)) % 5) / 5 =
                     (x0 + a * (u / 5) + b * (u % 5)) % 5 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5), Nat.div_eq_of_lt hlt2, Nat.zero_add]
          have hm1 : ((x0 + a * (u / 5) + b * (u % 5)) % 5 * 5 + (y0 + c * (u / 5) + d * (u % 5)) % 5) % 5 =
                     (y0 + c * (u / 5) + d * (u % 5)) % 5 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
          rw [hd1, hm1]
          have hx_eq : (x0' + a' * ((x0 + a * (u / 5) + b * (u % 5)) % 5) + b' * ((y0 + c * (u / 5) + d * (u % 5)) % 5)) % 5 = u / 5 := by
            have h0 : (x0' + a' * x0 + b' * y0) % 5 = 0 := by
              dsimp only [x0']; have hs := Nat.mod_lt (a' * x0 + b' * y0) (by decide : 0 < 5)
              have hA : ((5 - (a' * x0 + b' * y0) % 5) % 5 + a' * x0 + b' * y0) % 5 =
                        ((5 - (a' * x0 + b' * y0) % 5) + (a' * x0 + b' * y0) % 5) % 5 := by
                rw [Nat.add_assoc]; simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show 5 - (a' * x0 + b' * y0) % 5 + (a' * x0 + b' * y0) % 5 = 5 by omega, Nat.mod_self]
            have hL : (x0' + a' * ((x0 + a * (u / 5) + b * (u % 5)) % 5) + b' * ((y0 + c * (u / 5) + d * (u % 5)) % 5)) % 5 =
                      (x0' + a' * (x0 + a * (u / 5) + b * (u % 5)) + b' * (y0 + c * (u / 5) + d * (u % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR : ((x0' + a' * x0 + b' * y0) % 5 + ((a' * a + b' * c) % 5) * (u / 5) + ((a' * b + b' * d) % 5) * (u % 5)) % 5 =
                      ((x0' + a' * x0 + b' * y0) + (a' * a + b' * c) * (u / 5) + (a' * b + b' * d) * (u % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hmid : x0' + a' * (x0 + a * (u / 5) + b * (u % 5)) + b' * (y0 + c * (u / 5) + d * (u % 5)) =
                        (x0' + a' * x0 + b' * y0) + (a' * a + b' * c) * (u / 5) + (a' * b + b' * d) * (u % 5) := by grind
            rw [hL, hmid, ← hR, h0, hmat5.2.2.2.2.1, hmat5.2.2.2.2.2.1]; simp [Nat.mod_eq_of_lt hux]
          have hy_eq : (y0' + c' * ((x0 + a * (u / 5) + b * (u % 5)) % 5) + d' * ((y0 + c * (u / 5) + d * (u % 5)) % 5)) % 5 = u % 5 := by
            have h0 : (y0' + c' * x0 + d' * y0) % 5 = 0 := by
              dsimp only [y0']; have hs := Nat.mod_lt (c' * x0 + d' * y0) (by decide : 0 < 5)
              have hA : ((5 - (c' * x0 + d' * y0) % 5) % 5 + c' * x0 + d' * y0) % 5 =
                        ((5 - (c' * x0 + d' * y0) % 5) + (c' * x0 + d' * y0) % 5) % 5 := by
                rw [Nat.add_assoc]; simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show 5 - (c' * x0 + d' * y0) % 5 + (c' * x0 + d' * y0) % 5 = 5 by omega, Nat.mod_self]
            have hL : (y0' + c' * ((x0 + a * (u / 5) + b * (u % 5)) % 5) + d' * ((y0 + c * (u / 5) + d * (u % 5)) % 5)) % 5 =
                      (y0' + c' * (x0 + a * (u / 5) + b * (u % 5)) + d' * (y0 + c * (u / 5) + d * (u % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR : ((y0' + c' * x0 + d' * y0) % 5 + ((c' * a + d' * c) % 5) * (u / 5) + ((c' * b + d' * d) % 5) * (u % 5)) % 5 =
                      ((y0' + c' * x0 + d' * y0) + (c' * a + d' * c) * (u / 5) + (c' * b + d' * d) * (u % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hmid : y0' + c' * (x0 + a * (u / 5) + b * (u % 5)) + d' * (y0 + c * (u / 5) + d * (u % 5)) =
                        (y0' + c' * x0 + d' * y0) + (c' * a + d' * c) * (u / 5) + (c' * b + d' * d) * (u % 5) := by grind
            rw [hL, hmid, ← hR, h0, hmat5.2.2.2.2.2.2.1, hmat5.2.2.2.2.2.2.2]; simp [Nat.mod_eq_of_lt huy]
          rw [hx_eq, hy_eq, Nat.mul_comm (u / 5) 5]; exact Nat.div_add_mod u 5
        let B' : Nat → Bool := fun u => B (affPlane5 x0 y0 a b c d u)
        have hB'card : cardRange 25 B' = cardRange 25 B :=
          cardRange_bijection 25 (affPlane5 x0 y0 a b c d) (affPlane5 x0' y0' a' b' c' d') B
            (fun u _ => by unfold affPlane5; have := Nat.mod_lt (x0 + a * (u / 5) + b * (u % 5)) (by decide : 0 < 5); have := Nat.mod_lt (y0 + c * (u / 5) + d * (u % 5)) (by decide : 0 < 5); omega)
            (fun u _ => by unfold affPlane5; have := Nat.mod_lt (x0' + a' * (u / 5) + b' * (u % 5)) (by decide : 0 < 5); have := Nat.mod_lt (y0' + c' * (u / 5) + d' * (u % 5)) (by decide : 0 < 5); omega)
            hfg hgf
        have hB'free : Is3APFreePlane 5 B' := by
          intro u v w hu hv hw huv hvw huw hx hy h3
          have hinj : ∀ s t : Nat, s < 25 → t < 25 → affPlane5 x0 y0 a b c d s = affPlane5 x0 y0 a b c d t → s = t := fun s t hs ht heq => by
            rw [← hgf s hs, ← hgf t ht, heq]
          have hltF : ∀ t, affPlane5 x0 y0 a b c d t < 25 := fun t => by
            unfold affPlane5; have := Nat.mod_lt (x0 + a * (t / 5) + b * (t % 5)) (by decide : 0 < 5); have := Nat.mod_lt (y0 + c * (t / 5) + d * (t % 5)) (by decide : 0 < 5); omega
          have hdm : ∀ t, (affPlane5 x0 y0 a b c d t) / 5 = (x0 + a * (t / 5) + b * (t % 5)) % 5 ∧
                          (affPlane5 x0 y0 a b c d t) % 5 = (y0 + c * (t / 5) + d * (t % 5)) % 5 := fun t => by
            unfold affPlane5; have hlt2 := Nat.mod_lt (y0 + c * (t / 5) + d * (t % 5)) (by decide : 0 < 5)
            exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5), Nat.div_eq_of_lt hlt2, Nat.zero_add],
                   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]⟩
          have hxF : (affPlane5 x0 y0 a b c d u / 5 + affPlane5 x0 y0 a b c d w / 5) % 5 =
                     (2 * (affPlane5 x0 y0 a b c d v / 5)) % 5 := by
            rw [(hdm u).1, (hdm w).1, (hdm v).1]
            have hL1 : ((x0 + a * (u / 5) + b * (u % 5)) % 5 + (x0 + a * (w / 5) + b * (w % 5)) % 5) % 5 =
                       (x0 + a * (u / 5) + b * (u % 5) + (x0 + a * (w / 5) + b * (w % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            have hL2 : (2 * x0 + a * ((u / 5 + w / 5) % 5) + b * ((u % 5 + w % 5) % 5)) % 5 =
                       (2 * x0 + a * (u / 5 + w / 5) + b * (u % 5 + w % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR1 : (2 * ((x0 + a * (v / 5) + b * (v % 5)) % 5)) % 5 =
                       (2 * (x0 + a * (v / 5) + b * (v % 5))) % 5 := by
              simp only [Nat.mul_mod, Nat.mod_mod]
            have hR2 : (2 * x0 + a * ((2 * (v / 5)) % 5) + b * ((2 * (v % 5)) % 5)) % 5 =
                       (2 * x0 + a * (2 * (v / 5)) + b * (2 * (v % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hm1 : x0 + a * (u / 5) + b * (u % 5) + (x0 + a * (w / 5) + b * (w % 5)) =
                       2 * x0 + a * (u / 5 + w / 5) + b * (u % 5 + w % 5) := by grind
            have hm2 : 2 * (x0 + a * (v / 5) + b * (v % 5)) =
                       2 * x0 + a * (2 * (v / 5)) + b * (2 * (v % 5)) := by grind
            rw [hL1, hm1, ← hL2, hx, hy, hR2, ← hm2, ← hR1]
          have hyF : (affPlane5 x0 y0 a b c d u % 5 + affPlane5 x0 y0 a b c d w % 5) % 5 =
                     (2 * (affPlane5 x0 y0 a b c d v % 5)) % 5 := by
            rw [(hdm u).2, (hdm w).2, (hdm v).2]
            have hL1 : ((y0 + c * (u / 5) + d * (u % 5)) % 5 + (y0 + c * (w / 5) + d * (w % 5)) % 5) % 5 =
                       (y0 + c * (u / 5) + d * (u % 5) + (y0 + c * (w / 5) + d * (w % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            have hL2 : (2 * y0 + c * ((u / 5 + w / 5) % 5) + d * ((u % 5 + w % 5) % 5)) % 5 =
                       (2 * y0 + c * (u / 5 + w / 5) + d * (u % 5 + w % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hR1 : (2 * ((y0 + c * (v / 5) + d * (v % 5)) % 5)) % 5 =
                       (2 * (y0 + c * (v / 5) + d * (v % 5))) % 5 := by
              simp only [Nat.mul_mod, Nat.mod_mod]
            have hR2 : (2 * y0 + c * ((2 * (v / 5)) % 5) + d * ((2 * (v % 5)) % 5)) % 5 =
                       (2 * y0 + c * (2 * (v / 5)) + d * (2 * (v % 5))) % 5 := by
              simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
            have hm1 : y0 + c * (u / 5) + d * (u % 5) + (y0 + c * (w / 5) + d * (w % 5)) =
                       2 * y0 + c * (u / 5 + w / 5) + d * (u % 5 + w % 5) := by grind
            have hm2 : 2 * (y0 + c * (v / 5) + d * (v % 5)) =
                       2 * y0 + c * (2 * (v / 5)) + d * (2 * (v % 5)) := by grind
            rw [hL1, hm1, ← hL2, hx, hy, hR2, ← hm2, ← hR1]
          exact hfree _ _ _ (hltF u) (hltF v) (hltF w)
            (fun h => huv (hinj u v hu hv h)) (fun h => hvw (hinj v w hv hw h)) (fun h => huw (hinj u w hu hw h))
            hxF hyF h3
        have hB'0 : B' 0 = true := by
          dsimp only [B']; unfold affPlane5; simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero,
            Nat.mod_eq_of_lt hx05, Nat.mod_eq_of_lt hy05]
          have : x0 * 5 + y0 = p0 := by dsimp only [x0, y0]; rw [Nat.mul_comm]; exact Nat.div_add_mod p0 5
          rwa [this]
        have hB'5 : B' 5 = true := by
          dsimp only [B']; unfold affPlane5
          have h5d : 5 / 5 = 1 := rfl; have h5m : 5 % 5 = 0 := rfl
          simp only [h5d, h5m, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
          have hx1 : (x0 + a) % 5 = p1 / 5 := by
            dsimp only [x0, a, dx1]
            have hA : (p0 / 5 + (p1 / 5 + 5 - p0 / 5) % 5) % 5 = (p0 / 5 + (p1 / 5 + 5 - p0 / 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [hA, show p0 / 5 + (p1 / 5 + 5 - p0 / 5) = p1 / 5 + 5 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp1_lt)]
          have hy1 : (y0 + c) % 5 = p1 % 5 := by
            dsimp only [y0, c, dy1]
            have hA : (p0 % 5 + (p1 % 5 + 5 - p0 % 5) % 5) % 5 = (p0 % 5 + (p1 % 5 + 5 - p0 % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [hA, show p0 % 5 + (p1 % 5 + 5 - p0 % 5) = p1 % 5 + 5 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          rw [hx1, hy1, show p1 / 5 * 5 + p1 % 5 = p1 by rw [Nat.mul_comm]; exact Nat.div_add_mod p1 5]; exact hBp1
        have hB'1 : B' 1 = true := by
          dsimp only [B']; unfold affPlane5
          have h1d : 1 / 5 = 0 := rfl; have h1m : 1 % 5 = 1 := rfl
          simp only [h1d, h1m, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
          have hx2 : (x0 + b) % 5 = p2 / 5 := by
            dsimp only [x0, b]
            have hA : (p0 / 5 + (p2 / 5 + 5 - p0 / 5) % 5) % 5 = (p0 / 5 + (p2 / 5 + 5 - p0 / 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [hA, show p0 / 5 + (p2 / 5 + 5 - p0 / 5) = p2 / 5 + 5 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp2_lt)]
          have hy2 : (y0 + d) % 5 = p2 % 5 := by
            dsimp only [y0, d]
            have hA : (p0 % 5 + (p2 % 5 + 5 - p0 % 5) % 5) % 5 = (p0 % 5 + (p2 % 5 + 5 - p0 % 5)) % 5 := by
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [hA, show p0 % 5 + (p2 % 5 + 5 - p0 % 5) = p2 % 5 + 5 by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
          rw [hx2, hy2, show p2 / 5 * 5 + p2 % 5 = p2 by rw [Nat.mul_comm]; exact Nat.div_add_mod p2 5]; exact hBp2
        -- Now apply `enumIndep_complete` on the 16 points surviving `{0, 5, 1}`!
        let avail16 := (List.range 25).filter (fun w => w != 0 && w != 5 && w != 1 && okPlane5 [0, 5, 1] w)
        have hno7 : enumIndep okPlane5 4 [0, 5, 1] avail16 = [] := by decide +kernel
        have hge4 : 4 ≤ (avail16.filter B').length := by
          have hsub : ∀ w ∈ ((List.range 25).filter B').filter (fun w => w != 0 && w != 5 && w != 1),
              w ∈ avail16.filter B' := fun w hw => by
            rw [List.mem_filter] at hw ⊢
            have h1 := List.mem_filter.mp hw.1
            have hwlt := List.mem_range.mp h1.1
            have hwnot : w ∉ ([0, 5, 1] : List Nat) := by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hw
              simp [hw.2.1.1, hw.2.1.2, hw.2.2]
            have hokw := okPlane5_of_free hB'free [0, 5, 1] (by decide)
              (fun u hu => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                rcases hu with rfl | rfl | rfl
                · exact hB'0
                · exact hB'5
                · exact hB'1)
              w hwlt h1.2 hwnot
            exact ⟨List.mem_filter.mpr ⟨h1.1, by simp [hw.2, hokw]⟩, h1.2⟩
          have hle1 := list_nodup_subset_len (nodup_filter_list _ (nodup_filter_list _ (@List.nodup_range 25))) hsub
          have hcnt : (((List.range 25).filter B').filter (fun w => w != 0 && w != 5 && w != 1)).length + 3 ≥
                      ((List.range 25).filter B').length := by
            have hsp : ∀ (l : List Nat), l.Nodup →
                (l.filter (fun w => w != 0 && w != 5 && w != 1)).length + 3 ≥ l.length := by
              intro l hnd'
              have hpart : ∀ (p : Nat → Bool) (xs : List Nat),
                  (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
                intro p xs; induction xs with
                | nil => simp
                | cons x xs ih => simp only [List.filter_cons]; cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
              have hcomp := hpart (fun w => w != 0 && w != 5 && w != 1) l
              have hsub3 : ∀ w ∈ l.filter (fun w => !(w != 0 && w != 5 && w != 1)), w ∈ ([0, 5, 1] : List Nat) := fun w hw => by
                have h2 := (List.mem_filter.mp hw).2
                simp only [Bool.not_eq_true', Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h2
                rcases h2 with (rfl | rfl) | rfl <;> simp
              have hle3 : (l.filter (fun w => !(w != 0 && w != 5 && w != 1))).length ≤ 3 :=
                list_nodup_subset_len (nodup_filter_list _ hnd') hsub3
              omega
            exact hsp _ (nodup_filter_list _ (@List.nodup_range 25))
          unfold cardRange at hB'card hle; omega
        have hok_all : ∀ S : List Nat, (∀ u ∈ S, (if u < 25 then B' u else false) = true) →
            ∀ v : Nat, (if v < 25 then B' v else false) = true → v ∉ S → okPlane5 S v = true := by
          intro S hS v hv hvn
          have hvlt : v < 25 := by
            by_cases h : v < 25
            · exact h
            · simp [h] at hv
          have hBv : B' v = true := by simp [hvlt] at hv; exact hv
          exact okPlane5_of_free hB'free S
            (fun u hu => by
              have := hS u hu
              by_cases h : u < 25
              · exact h
              · simp [h] at this)
            (fun u hu => by
              have := hS u hu
              by_cases h : u < 25
              · simp [h] at this; exact this
              · simp [h] at this)
            v hvlt hBv hvn
        have hflt_eq : avail16.filter (fun u => if u < 25 then B' u else false) = avail16.filter B' := by
          have gen : ∀ l : List Nat, (∀ u ∈ l, u < 25) →
              l.filter (fun u => if u < 25 then B' u else false) = l.filter B' := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons x xs ih =>
              intro hlt; simp only [List.filter_cons, hlt x (List.mem_cons_self ..), ↓reduceIte]
              rw [ih (fun u hu => hlt u (List.mem_cons_of_mem x hu))]
          exact gen avail16 (fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1)
        obtain ⟨L, hLmem, _⟩ := enumIndep_complete okPlane5 (fun u => if u < 25 then B' u else false) hok_all
          avail16 4 [0, 5, 1] (nodup_filter_list _ (@List.nodup_range 25)) (by decide)
          (fun u hu hm => by
            have hf := (List.mem_filter.mp hm).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl <;> simp at hf)
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl | rfl
            · simp [hB'0]
            · simp [hB'5]
            · simp [hB'1])
          (by rw [hflt_eq]; exact hge4)
        rw [hno7] at hLmem; cases hLmem

/-- Complete 50-set list of ALL size-6 3-AP-free subsets of `𝔽_5²` containing `{0, 1}`. -/
def sols50Plane5 : List (List Nat) :=
  enumIndep okPlane5 4 [0, 1] ((List.range 25).filter (fun w => 5 ≤ w))

/-- Vertical-shear canonicalization `(t, z) ↦ (t, (z + s * t) % 5)` in `𝔽_5²`. -/
def shearPlane5 (s : Nat) (L : List Nat) : List Nat :=
  L.map (fun u => (u / 5) * 5 + (u % 5 + s * (u / 5)) % 5)

def listToMask125 (L : List Nat) : Nat :=
  L.foldl (fun acc v => acc ||| (1 <<< v)) 0

def planeSetMask (m : Nat) (L : List Nat) : Nat :=
  if m < 5 then listToMask125 (L.map (planeEmbed 5 m))
  else listToMask125 (L.map (planeInf 5))

/-- All 10 shear-orbit representatives in `sols50Plane5` (every `L ∈ sols50Plane5` is a shear of one of these 10!). -/
def reps10Plane5 : List (List Nat) :=
  sols50Plane5.filter (fun L =>
    let mL := listToMask125 L
    (List.range 5).all (fun s => mL ≤ listToMask125 (shearPlane5 s L)))

/-- Exact squaring inverse in `Heis_3(𝔽_5)` (`heisMul 5 (sqInv5 w) (sqInv5 w) = w`). -/
def sqInv5 (w : Nat) : Nat :=
  let x := heisX 5 w; let y := heisY 5 w; let z := heisZ 5 w
  let x0 := (3 * x) % 5; let y0 := (3 * y) % 5
  heisIdx 5 x0 y0 (3 * (z + 5 - (x0 * y0) % 5))

private theorem sqInv5_sq : ∀ w : Fin 125, heisMul 5 (sqInv5 w.val) (sqInv5 w.val) = w.val := by
  decide +kernel

/-- The 3 progression-forbidden points in `Heis_3(𝔽_5)` forced by distinct `u, v ∈ A`:
    `v*(u⁻¹ v)` (end), `u*(v⁻¹ u)` (start), `u * sqInv5(u⁻¹ v)` (midpoint). -/
def prog5PairForbMask (u v : Nat) : Nat :=
  let h1 := heisMul 5 (heisInv 5 u) v
  let h2 := heisMul 5 (heisInv 5 v) u
  let w1 := heisMul 5 v h1
  let w2 := heisMul 5 u h2
  let w3 := heisMul 5 u (sqInv5 h1)
  (1 <<< w1) ||| (1 <<< w2) ||| (1 <<< w3)

def prog5ForbBetween (A B : List Nat) : Nat :=
  A.foldl (fun acc u => B.foldl (fun acc2 v => acc2 ||| prog5PairForbMask u v) acc) 0

def planeNCPts5 (m : Nat) (L : List Nat) : List Nat :=
  (L.filter (fun u => 5 ≤ u)).map (if m < 5 then planeEmbed 5 m else planeInf 5)

/-- Blazing-fast (`30,592` pair checks, `< 0.5s` in kernel!) bitmask verifier checking ZERO 6-tuples
    `(H_0, H_∞, H_1, H_2, H_3, H_4)` survive all cross-plane 3-APs! -/
def checkNo26Heis5 : Bool :=
  let s50 := sols50Plane5
  let r10 := reps10Plane5
  let p0s := r10.map (planeNCPts5 0)
  let p5s := r10.map (planeNCPts5 5)
  let p1s := s50.map (fun L => let pts := planeNCPts5 1 L; (pts, listToMask125 pts))
  let p2s := s50.map (fun L => let pts := planeNCPts5 2 L; (pts, listToMask125 pts))
  let p3s := s50.map (fun L => let pts := planeNCPts5 3 L; (pts, listToMask125 pts))
  let p4s := s50.map (fun L => listToMask125 (planeNCPts5 4 L))
  p0s.all (fun a0 =>
    p5s.all (fun a5 =>
      let fb1 := prog5ForbBetween a0 a5
      p1s.all (fun (a1, m1) =>
        if (fb1 &&& m1) != 0 then true
        else
          let fb2 := fb1 ||| prog5ForbBetween a0 a1 ||| prog5ForbBetween a5 a1
          p2s.all (fun (a2, m2) =>
            if (fb2 &&& m2) != 0 then true
            else
              let fb3 := fb2 ||| prog5ForbBetween a0 a2 ||| prog5ForbBetween a5 a2 ||| prog5ForbBetween a1 a2
              p3s.all (fun (a3, m3) =>
                if (fb3 &&& m3) != 0 then true
                else
                  let fb4 := fb3 ||| prog5ForbBetween a0 a3 ||| prog5ForbBetween a5 a3 |||
                               prog5ForbBetween a1 a3 ||| prog5ForbBetween a2 a3
                  p4s.all (fun m4 => (fb4 &&& m4) != 0))))))

/-- Vertical-shear + `z`-scaling automorphism of `Heis_3(𝔽_5)`:
    `heis5ScaleShear c r s (x, y, z) = (x, c*y, c*z + r*x + s*y) mod 5` (bijection for `c ∈ {1,2,3,4}`). -/
def heis5ScaleShear (c r s v : Nat) : Nat :=
  let x := heisX 5 v; let y := heisY 5 v; let z := heisZ 5 v
  heisIdx 5 x (c * y) (c * z + r * x + s * y)

private theorem heis5ScaleShear_hom (c r s : Nat) :
    ∀ u v : Fin 125, heis5ScaleShear c r s (heisMul 5 u.val v.val) =
      heisMul 5 (heis5ScaleShear c r s u.val) (heis5ScaleShear c r s v.val) := by
  intro u v
  unfold heis5ScaleShear heisMul; dsimp only
  have h1 := heis_coords_idx (by decide : 0 < 5) (heisX 5 u.val + heisX 5 v.val) (heisY 5 u.val + heisY 5 v.val)
    (heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val)
  have h2 := heis_coords_idx (by decide : 0 < 5) (heisX 5 u.val) (c * heisY 5 u.val)
    (c * heisZ 5 u.val + r * heisX 5 u.val + s * heisY 5 u.val)
  have h3 := heis_coords_idx (by decide : 0 < 5) (heisX 5 v.val) (c * heisY 5 v.val)
    (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val)
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  unfold heisIdx
  have hx : (heisX 5 u.val + heisX 5 v.val) % 5 % 5 = (heisX 5 u.val % 5 + heisX 5 v.val % 5) % 5 := by
    rw [Nat.mod_mod, Nat.add_mod]
  have hy : (c * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 = ((c * heisY 5 u.val) % 5 + (c * heisY 5 v.val) % 5) % 5 := by
    have hL : (c * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 = (c * (heisY 5 u.val + heisY 5 v.val)) % 5 := by
      simp only [Nat.mul_mod, Nat.mod_mod]
    have hR : ((c * heisY 5 u.val) % 5 + (c * heisY 5 v.val) % 5) % 5 = (c * heisY 5 u.val + c * heisY 5 v.val) % 5 := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hL, hR, Nat.mul_add]
  have hz : (c * ((heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) % 5) +
             r * ((heisX 5 u.val + heisX 5 v.val) % 5) + s * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
            ((c * heisZ 5 u.val + r * heisX 5 u.val + s * heisY 5 u.val) % 5 +
             (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) % 5 +
             heisX 5 u.val % 5 * ((c * heisY 5 v.val) % 5)) % 5 := by
    have hL : (c * ((heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) % 5) +
               r * ((heisX 5 u.val + heisX 5 v.val) % 5) + s * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
              (c * (heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) +
               r * (heisX 5 u.val + heisX 5 v.val) + s * (heisY 5 u.val + heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hR : ((c * heisZ 5 u.val + r * heisX 5 u.val + s * heisY 5 u.val) % 5 +
               (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) % 5 +
               heisX 5 u.val % 5 * ((c * heisY 5 v.val) % 5)) % 5 =
              ((c * heisZ 5 u.val + r * heisX 5 u.val + s * heisY 5 u.val) +
               (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) +
               heisX 5 u.val * (c * heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hL, hR]; congr 1; grind
  rw [hx, hy, hz]

private theorem heis5ScaleShear_inv {c r s : Nat} (hc : 1 ≤ c) (hc5 : c < 5) :
    let ci := (c * c * c) % 5
    let ri := (5 - (ci * r) % 5) % 5
    let si := (5 - (ci * ci * s) % 5) % 5
    (∀ v : Fin 125, heis5ScaleShear c r s (heis5ScaleShear ci ri si v.val) = v.val) ∧
    (∀ v : Fin 125, heis5ScaleShear ci ri si (heis5ScaleShear c r s v.val) = v.val) := by
  intro ci ri si
  have hcc : (c * ci) % 5 = 1 := by
    dsimp only [ci]
    have hfin : ∀ x : Fin 5, 1 ≤ x.val → (x.val * ((x.val * x.val * x.val) % 5)) % 5 = 1 := by decide
    exact hfin ⟨c, hc5⟩ hc
  constructor <;> intro v
  · unfold heis5ScaleShear; dsimp only
    have h1 := heis_coords_idx (by decide : 0 < 5) (heisX 5 v.val) (ci * heisY 5 v.val)
      (ci * heisZ 5 v.val + ri * heisX 5 v.val + si * heisY 5 v.val)
    rw [h1.1, h1.2.1, h1.2.2]
    have hv_eq := heisIdx_of_lt (by decide : 0 < 5) v.isLt
    conv => rhs; rw [← hv_eq]
    unfold heisIdx
    have hx : heisX 5 v.val % 5 % 5 = heisX 5 v.val % 5 := Nat.mod_mod _ _
    have hy : (c * ((ci * heisY 5 v.val) % 5)) % 5 = heisY 5 v.val % 5 := by
      calc (c * ((ci * heisY 5 v.val) % 5)) % 5 = (c * (ci * heisY 5 v.val)) % 5 := by simp only [Nat.mul_mod, Nat.mod_mod]
        _ = ((c * ci) * heisY 5 v.val) % 5 := by rw [Nat.mul_assoc]
        _ = ((c * ci) % 5 * (heisY 5 v.val % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = heisY 5 v.val % 5 := by rw [hcc, Nat.one_mul, Nat.mod_mod]
    have hz : (c * ((ci * heisZ 5 v.val + ri * heisX 5 v.val + si * heisY 5 v.val) % 5) +
               r * (heisX 5 v.val % 5) + s * ((ci * heisY 5 v.val) % 5)) % 5 = heisZ 5 v.val % 5 := by
      have hr0 : (c * ri + r) % 5 = 0 := by
        dsimp only [ri]
        have hlt := Nat.mod_lt (ci * r) (by decide : 0 < 5)
        have h1' : (c * ((5 - (ci * r) % 5) % 5) + r) % 5 = (c * (5 - (ci * r) % 5) + ((c * ci) % 5) * r) % 5 := by
          rw [hcc, Nat.one_mul]; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        have h2' : (c * (5 - (ci * r) % 5) + ((c * ci) % 5) * r) % 5 =
                   (c * (5 - (ci * r) % 5) + c * ((ci * r) % 5)) % 5 := by
          have hA : (c * (5 - (ci * r) % 5) + ((c * ci) % 5) * r) % 5 =
                    (c * (5 - (ci * r) % 5) + (c * ci) * r) % 5 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hB : (c * (5 - (ci * r) % 5) + c * ((ci * r) % 5)) % 5 =
                    (c * (5 - (ci * r) % 5) + c * (ci * r)) % 5 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hA, hB, Nat.mul_assoc]
        rw [h1', h2', ← Nat.mul_add, show 5 - (ci * r) % 5 + (ci * r) % 5 = 5 by omega, Nat.mul_mod_left]
      have hs0 : (c * si + s * ci) % 5 = 0 := by
        dsimp only [si]
        have hlt := Nat.mod_lt (ci * ci * s) (by decide : 0 < 5)
        have h1' : (c * ((5 - (ci * ci * s) % 5) % 5) + s * ci) % 5 =
                   (c * (5 - (ci * ci * s) % 5) + ((c * ci) % 5) * (s * ci)) % 5 := by
          rw [hcc, Nat.one_mul]; simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        have h2' : (c * (5 - (ci * ci * s) % 5) + ((c * ci) % 5) * (s * ci)) % 5 =
                   (c * (5 - (ci * ci * s) % 5) + c * ((ci * ci * s) % 5)) % 5 := by
          have hA : (c * (5 - (ci * ci * s) % 5) + ((c * ci) % 5) * (s * ci)) % 5 =
                    (c * (5 - (ci * ci * s) % 5) + (c * ci) * (s * ci)) % 5 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hB : (c * (5 - (ci * ci * s) % 5) + c * ((ci * ci * s) % 5)) % 5 =
                    (c * (5 - (ci * ci * s) % 5) + c * (ci * ci * s)) % 5 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hA, hB]; congr 1; grind
        rw [h1', h2', ← Nat.mul_add, show 5 - (ci * ci * s) % 5 + (ci * ci * s) % 5 = 5 by omega, Nat.mul_mod_left]
      have hL : (c * ((ci * heisZ 5 v.val + ri * heisX 5 v.val + si * heisY 5 v.val) % 5) +
                 r * (heisX 5 v.val % 5) + s * ((ci * heisY 5 v.val) % 5)) % 5 =
                (c * (ci * heisZ 5 v.val + ri * heisX 5 v.val + si * heisY 5 v.val) +
                 r * heisX 5 v.val + s * (ci * heisY 5 v.val)) % 5 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hR : (((c * ci) % 5) * heisZ 5 v.val + ((c * ri + r) % 5) * heisX 5 v.val +
                 ((c * si + s * ci) % 5) * heisY 5 v.val) % 5 =
                ((c * ci) * heisZ 5 v.val + (c * ri + r) * heisX 5 v.val +
                 (c * si + s * ci) * heisY 5 v.val) % 5 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hmid : c * (ci * heisZ 5 v.val + ri * heisX 5 v.val + si * heisY 5 v.val) +
                  r * heisX 5 v.val + s * (ci * heisY 5 v.val) =
                  (c * ci) * heisZ 5 v.val + (c * ri + r) * heisX 5 v.val +
                  (c * si + s * ci) * heisY 5 v.val := by grind
      rw [hL, hmid, ← hR, hcc, hr0, hs0]; simp
    rw [hx, hy, hz]
  · unfold heis5ScaleShear; dsimp only
    have h1 := heis_coords_idx (by decide : 0 < 5) (heisX 5 v.val) (c * heisY 5 v.val)
      (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val)
    rw [h1.1, h1.2.1, h1.2.2]
    have hv_eq := heisIdx_of_lt (by decide : 0 < 5) v.isLt
    conv => rhs; rw [← hv_eq]
    unfold heisIdx
    have hx : heisX 5 v.val % 5 % 5 = heisX 5 v.val % 5 := Nat.mod_mod _ _
    have hy : (ci * ((c * heisY 5 v.val) % 5)) % 5 = heisY 5 v.val % 5 := by
      calc (ci * ((c * heisY 5 v.val) % 5)) % 5 = (ci * (c * heisY 5 v.val)) % 5 := by simp only [Nat.mul_mod, Nat.mod_mod]
        _ = ((c * ci) * heisY 5 v.val) % 5 := by congr 1; grind
        _ = ((c * ci) % 5 * (heisY 5 v.val % 5)) % 5 := Nat.mul_mod _ _ 5
        _ = heisY 5 v.val % 5 := by rw [hcc, Nat.one_mul, Nat.mod_mod]
    have hz : (ci * ((c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) % 5) +
               ri * (heisX 5 v.val % 5) + si * ((c * heisY 5 v.val) % 5)) % 5 = heisZ 5 v.val % 5 := by
      have hr0 : (ci * r + ri) % 5 = 0 := by
        dsimp only [ri]
        have hlt := Nat.mod_lt (ci * r) (by decide : 0 < 5)
        have hA : (ci * r + (5 - (ci * r) % 5) % 5) % 5 = ((ci * r) % 5 + (5 - (ci * r) % 5)) % 5 := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [hA, show (ci * r) % 5 + (5 - (ci * r) % 5) = 5 by omega, Nat.mod_self]
      have hs0 : (ci * s + si * c) % 5 = 0 := by
        dsimp only [si]
        have hlt := Nat.mod_lt (ci * ci * s) (by decide : 0 < 5)
        have hcis : (c * ((ci * ci * s) % 5)) % 5 = (ci * s) % 5 := by
          have hA : (c * ((ci * ci * s) % 5)) % 5 = (c * (ci * ci * s)) % 5 := by simp only [Nat.mul_mod, Nat.mod_mod]
          have hB : ((c * ci) % 5 * ((ci * s) % 5)) % 5 = ((c * ci) * (ci * s)) % 5 := by simp only [Nat.mul_mod, Nat.mod_mod]
          have hmid : c * (ci * ci * s) = (c * ci) * (ci * s) := by grind
          rw [hA, hmid, ← hB, hcc, Nat.one_mul, Nat.mod_mod]
        have h1' : (ci * s + ((5 - (ci * ci * s) % 5) % 5) * c) % 5 =
                   (c * ((ci * ci * s) % 5) + c * (5 - (ci * ci * s) % 5)) % 5 := by
          rw [Nat.add_mod (ci * s), ← hcis]
          have hA : ((c * ((ci * ci * s) % 5)) % 5 + ((5 - (ci * ci * s) % 5) % 5) * c % 5) % 5 =
                    (c * ((ci * ci * s) % 5) + (5 - (ci * ci * s) % 5) * c) % 5 := by simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          rw [hA, Nat.mul_comm (5 - (ci * ci * s) % 5) c]
        rw [h1', ← Nat.mul_add, show (ci * ci * s) % 5 + (5 - (ci * ci * s) % 5) = 5 by omega, Nat.mul_mod_left]
      have hL : (ci * ((c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) % 5) +
                 ri * (heisX 5 v.val % 5) + si * ((c * heisY 5 v.val) % 5)) % 5 =
                (ci * (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) +
                 ri * heisX 5 v.val + si * (c * heisY 5 v.val)) % 5 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hR : (((c * ci) % 5) * heisZ 5 v.val + ((ci * r + ri) % 5) * heisX 5 v.val +
                 ((ci * s + si * c) % 5) * heisY 5 v.val) % 5 =
                ((c * ci) * heisZ 5 v.val + (ci * r + ri) * heisX 5 v.val +
                 (ci * s + si * c) * heisY 5 v.val) % 5 := by
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
      have hmid : ci * (c * heisZ 5 v.val + r * heisX 5 v.val + s * heisY 5 v.val) +
                  ri * heisX 5 v.val + si * (c * heisY 5 v.val) =
                  (c * ci) * heisZ 5 v.val + (ci * r + ri) * heisX 5 v.val +
                  (ci * s + si * c) * heisY 5 v.val := by grind
      rw [hL, hmid, ← hR, hcc, hr0, hs0]; simp
    rw [hx, hy, hz]

private theorem testBit_listToMask125 (L : List Nat) (v : Nat) :
    ((listToMask125 L >>> v) &&& 1 == 1) = L.elem v := by
  have gen : ∀ (acc : Nat) (xs : List Nat),
      ((xs.foldl (fun a u => a ||| (1 <<< u)) acc >>> v) &&& 1 == 1) =
      (((acc >>> v) &&& 1 == 1) || xs.elem v) := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.elem_cons]
      rw [ih (acc ||| (1 <<< x))]
      have hbit : (((acc ||| (1 <<< x)) >>> v) &&& 1 == 1) = (((acc >>> v) &&& 1 == 1) || (v == x)) := by
        rw [Nat.shiftRight_or_distrib, and_one_or]
        have h2 : ((1 <<< x) >>> v) &&& 1 = if v == x then 1 else 0 := by
          by_cases hvx : v = x
          · subst hvx; simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.pow_pos (by decide : 0 < 2))]
          · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
            by_cases hlt : x < v
            · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]; rfl
            · have hpow : 2 ^ x = 2 ^ (x - v) * 2 ^ v := by rw [← Nat.pow_add, show x - v + v = x by omega]
              rw [hpow, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)), nat_pow_even_sub (by omega)]
              simp [Nat.and_one_is_mod]
        rw [h2]
        have ha1 : (acc >>> v) &&& 1 = 0 ∨ (acc >>> v) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
        by_cases hvx : v = x
        · subst hvx; rcases ha1 with h | h <;> simp [h]
        · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte, Bool.or_false, Nat.or_zero]
      rw [hbit, Bool.or_assoc]; congr 1
      by_cases hvx : v = x
      · subst hvx; simp
      · simp [beq_false_of_ne hvx]
  unfold listToMask125
  rw [gen 0 L]; simp

private theorem listToMask125_lt_two_pow {n : Nat} {L : List Nat} (hlt : ∀ u ∈ L, u < n) :
    listToMask125 L < 2 ^ n := by
  have gen : ∀ (xs : List Nat) (acc : Nat), (∀ u ∈ xs, u < n) → acc < 2 ^ n →
      xs.foldl (fun a u => a ||| (1 <<< u)) acc < 2 ^ n := by
    intro xs; induction xs with
    | nil => intro acc _ h; exact h
    | cons x xs ih =>
      intro acc hlt' hacc; simp only [List.foldl_cons]
      refine ih _ (fun u hu => hlt' u (List.mem_cons_of_mem x hu)) ?_
      have hxlt : 1 <<< x < 2 ^ n := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) (hlt' x (List.mem_cons_self ..))
      exact Nat.or_lt_two_pow hacc hxlt
  exact gen L 0 hlt (Nat.pow_pos (by decide))

private theorem checkNo26Heis5_ok : checkNo26Heis5 = true := by decide +kernel

private theorem sols50_all_shear_covered :
    sols50Plane5.all (fun L =>
      (List.range 5).any (fun s =>
        reps10Plane5.any (fun R => listToMask125 (shearPlane5 s L) == listToMask125 R))) = true := by
  decide +kernel

private theorem r3_z5_le_2 : ∀ A : Nat → Bool,
    (∀ a b c : Nat, a < 5 → b < 5 → c < 5 → a ≠ b → b ≠ c → a ≠ c → (a + c) % 5 = (2 * b) % 5 →
      ¬ (A a = true ∧ A b = true ∧ A c = true)) →
    cardRange 5 A ≤ 2 := by
  intro A hfree
  by_cases hle : cardRange 5 A ≤ 2
  · exact hle
  · exfalso
    have hfin : ∀ mask : Fin 32,
        ((List.range 5).filter (fun i => (mask.val >>> i) &&& 1 == 1)).length ≥ 3 →
        ∃ a b c : Fin 5, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a.val + c.val) % 5 = (2 * b.val) % 5 ∧
          ((mask.val >>> a.val) &&& 1 == 1) = true ∧
          ((mask.val >>> b.val) &&& 1 == 1) = true ∧
          ((mask.val >>> c.val) &&& 1 == 1) = true := by decide +kernel
    let m5 : Nat := listToMask125 ((List.range 5).filter A)
    have hm5_lt : m5 < 32 :=
      listToMask125_lt_two_pow (n := 5) (fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1)
    have hm5_bit : ∀ i : Fin 5, ((m5 >>> i.val) &&& 1 == 1) = A i.val := by
      intro i
      dsimp only [m5]
      rw [testBit_listToMask125]
      cases hAi : A i.val
      · cases he : ((List.range 5).filter A).elem i.val
        · rfl
        · exfalso; have h2 := (List.mem_filter.mp (List.elem_iff.mp he)).2; rw [hAi] at h2; cases h2
      · exact List.elem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, hAi⟩)
    have hm5_len : ((List.range 5).filter (fun i => (m5 >>> i) &&& 1 == 1)).length = cardRange 5 A := by
      unfold cardRange; congr 1
      have hcongr : ∀ l : List Nat, (∀ i ∈ l, i < 5) →
          l.filter (fun i => (m5 >>> i) &&& 1 == 1) = l.filter A := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hlt; simp only [List.filter_cons, hm5_bit ⟨x, hlt x (List.mem_cons_self ..)⟩]
          rw [ih (fun i hi => hlt i (List.mem_cons_of_mem x hi))]
      exact hcongr (List.range 5) (fun i hi => List.mem_range.mp hi)
    obtain ⟨a, b, c, hab, hbc, hac, hap, ha, hb, hc⟩ := hfin ⟨m5, hm5_lt⟩ (by rw [hm5_len]; omega)
    rw [hm5_bit a] at ha; rw [hm5_bit b] at hb; rw [hm5_bit c] at hc
    exact hfree a.val b.val c.val a.isLt b.isLt c.isLt (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne hbc)
      (Fin.val_ne_of_ne hac) hap ⟨ha, hb, hc⟩

/-- **CROWN THEOREM 4B — WORLD-FIRST PURE-KERNEL EXACT `r_3^{prog}(Heis_3(𝔽_5)) = 25` (`|G| = 125`):**
    Closes `0TH-2026-085`'s open `[25, 30]` gap! -/
theorem heis3_f5_prog_exact_25 :
    (∀ A : Nat → Bool, Prog3APFreeHeis 5 A → cardRange 125 A ≤ 25) ∧
    (∃ A : Nat → Bool, Prog3APFreeHeis 5 A ∧ cardRange 125 A = 25) := by
  refine ⟨?_, ⟨heisQuadSet 5 2, heis_prog_lower_p_sq_all_odd_prime oddField_5 (by decide) (fun u => by
    have : (u * u) % 5 = ((u % 5) * (u % 5)) % 5 := Nat.mul_mod u u 5
    rw [this]; have h5 : ∀ x : Fin 5, (x.val * x.val) % 5 ≠ 2 := by decide
    exact h5 ⟨u % 5, Nat.mod_lt u (by decide)⟩)⟩⟩
  intro A hfree
  by_cases hle : cardRange 125 A ≤ 25
  · exact hle
  · exfalso
    -- Step 1: Pigeonhole + left-translation puts `0, c` (`1 ≤ c < 5`) in `A1`.
    have hgt25 : 5 * 5 < cardRange (5 * 5 * 5) A := by change 25 < cardRange 125 A; omega
    obtain ⟨g0, c, _, hc1, hc5, hA0, hAc⟩ := heis_exists_center_pair_of_gt_sq (by decide : 0 < 5) hgt25
    let A1 : Nat → Bool := fun v => A (heisMul 5 g0 v)
    have hA1_free : Prog3APFreeHeis 5 A1 := prog3APFree_left_trans (by decide) hfree g0
    have hA1_card : cardRange 125 A1 = cardRange 125 A :=
      cardRange_bijection 125 (heisMul 5 g0) (heisMul 5 (heisInv 5 g0)) A
        (fun _ _ => heisIdx_lt (by decide) _ _ _) (fun _ _ => heisIdx_lt (by decide) _ _ _)
        (fun y hy => heisMul_inv_right (by decide) g0 y hy) (fun x hx => heisMul_inv_left (by decide) g0 x hx)
    -- Step 2: `z`-scaling automorphism `heis5ScaleShear c 0 0` maps `0 ↦ 0, 1 ↦ c`, so `A2 0 = true ∧ A2 1 = true`!
    let A2 : Nat → Bool := fun v => A1 (heis5ScaleShear c 0 0 v)
    have hScaleAuto : ∀ (c0 r0 s0 : Nat), 1 ≤ c0 → c0 < 5 → ∀ (B : Nat → Bool),
        Prog3APFreeHeis 5 B →
        Prog3APFreeHeis 5 (fun v => B (heis5ScaleShear c0 r0 s0 v)) ∧
        cardRange 125 (fun v => B (heis5ScaleShear c0 r0 s0 v)) = cardRange 125 B := by
      intro c0 r0 s0 hc01 hc05 B hBfree
      obtain ⟨hfg, hgf⟩ := heis5ScaleShear_inv (r := r0) (s := s0) hc01 hc05
      constructor
      · intro g h hg hh hhne ⟨h0, h1, h2⟩
        have hfne : heis5ScaleShear c0 r0 s0 h ≠ 0 := fun hz => hhne (by
          have := hgf ⟨h, hh⟩; dsimp only at this; rw [hz] at this
          have h0' : heis5ScaleShear ((c0 * c0 * c0) % 5) ((5 - ((c0 * c0 * c0) % 5 * r0) % 5) % 5)
            ((5 - ((c0 * c0 * c0) % 5 * ((c0 * c0 * c0) % 5) * s0) % 5) % 5) 0 = 0 := by
            simp [heis5ScaleShear, heisX, heisY, heisZ, heisIdx]
          rw [h0'] at this; exact this.symm)
        have hm1 := heis5ScaleShear_hom c0 r0 s0 ⟨g, hg⟩ ⟨h, hh⟩
        have hm2 := heis5ScaleShear_hom c0 r0 s0 ⟨heisMul 5 g h, heisIdx_lt (by decide) _ _ _⟩ ⟨h, hh⟩
        dsimp only at hm1 hm2
        have hg' : heis5ScaleShear c0 r0 s0 g < 125 := heisIdx_lt (by decide) _ _ _
        have hh' : heis5ScaleShear c0 r0 s0 h < 125 := heisIdx_lt (by decide) _ _ _
        exact hBfree (heis5ScaleShear c0 r0 s0 g) (heis5ScaleShear c0 r0 s0 h) hg' hh' hfne
          ⟨h0, by rw [← hm1]; exact h1, by rw [← hm1, ← hm2]; exact h2⟩
      · exact cardRange_bijection 125 (heis5ScaleShear c0 r0 s0) _ B
          (fun _ _ => heisIdx_lt (by decide) _ _ _) (fun _ _ => heisIdx_lt (by decide) _ _ _)
          (fun y hy => hfg ⟨y, hy⟩) (fun x hx => hgf ⟨x, hx⟩)
    have hA2_sc := hScaleAuto c 0 0 hc1 hc5 A1 hA1_free
    have hA2_0 : A2 0 = true := by
      dsimp only [A2]; have : heis5ScaleShear c 0 0 0 = 0 := by simp [heis5ScaleShear, heisX, heisY, heisZ, heisIdx]
      rw [this]; exact hA0
    have hA2_1 : A2 1 = true := by
      dsimp only [A2]
      have : heis5ScaleShear c 0 0 1 = c := by
        simp [heis5ScaleShear, heisX, heisY, heisZ, heisIdx, Nat.mod_eq_of_lt hc5]
      rw [this]; exact hAc
    -- Step 3: Pencil bound + `r_3(𝔽_5²) ≤ 6` forces ALL SIX planes of `A2` to have exact size `6`!
    have hA2_center : cardRange 5 A2 = 2 := by
      have hge2 : 2 ≤ cardRange 5 A2 := by
        have hsub : ∀ x ∈ [0, 1], x ∈ (List.range 5).filter A2 := fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hA2_0⟩
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hA2_1⟩
        have hle2 := list_nodup_subset_len (by decide : ([0, 1] : List Nat).Nodup) hsub
        simpa [cardRange] using hle2
      have hle2 : cardRange 5 A2 ≤ 2 := r3_z5_le_2 A2 (fun a b c ha hb hc hab hbc hac hap ⟨hAa, hAb, hAc⟩ => by
        have hP := (heis_plane_3ap_free oddField_5 hA2_sc.1).1
        have hmap : ∀ z, z < 5 → planeInf 5 z = z := fun z hz => by
          unfold planeInf heisIdx; rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz]; simp [Nat.mod_eq_of_lt hz]
        exact hP a b c (by omega) (by omega) (by omega) hab hbc hac
          (by rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hc])
          (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]; exact hap)
          ⟨by dsimp only; rwa [hmap a ha], by dsimp only; rwa [hmap b hb], by dsimp only; rwa [hmap c hc]⟩)
      omega
    -- Step 4: Every plane `B_m` of `A2` has size 6 and contains `{0, 1}`, hence lies in `sols50Plane5`!
    -- Apply vertical shear `heis5ScaleShear 1 r s` so `H_0` and `H_∞` land in `reps10Plane5`!
    have hclass : ∀ (B : Nat → Bool), Is3APFreePlane 5 B → B 0 = true → B 1 = true → cardRange 25 B = 6 →
        ∃ L ∈ sols50Plane5, ∀ u < 25, B u = true ↔ u ∈ L := by
      intro B hBfree hB0 hB1 hBcard
      have hB234 : B 2 = false ∧ B 3 = false ∧ B 4 = false := by
        have hle2 := r3_z5_le_2 B (fun a b c ha hb hc hab hbc hac hap h3 =>
          hBfree a b c (by omega) (by omega) (by omega) hab hbc hac
            (by rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hc])
            (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]; exact hap) h3)
        refine ⟨?_, ?_, ?_⟩
        · cases h2 : B 2
          · rfl
          · exfalso
            have hsub : ∀ x ∈ [0, 1, 2], x ∈ (List.range 5).filter B := fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB0⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB1⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), h2⟩
            have := list_nodup_subset_len (by decide : ([0, 1, 2] : List Nat).Nodup) hsub
            unfold cardRange at hle2; simp at this; omega
        · cases h3 : B 3
          · rfl
          · exfalso
            have hsub : ∀ x ∈ [0, 1, 3], x ∈ (List.range 5).filter B := fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB0⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB1⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), h3⟩
            have := list_nodup_subset_len (by decide : ([0, 1, 3] : List Nat).Nodup) hsub
            unfold cardRange at hle2; simp at this; omega
        · cases h4 : B 4
          · rfl
          · exfalso
            have hsub : ∀ x ∈ [0, 1, 4], x ∈ (List.range 5).filter B := fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB0⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB1⟩
              · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), h4⟩
            have := list_nodup_subset_len (by decide : ([0, 1, 4] : List Nat).Nodup) hsub
            unfold cardRange at hle2; simp at this; omega
      let av20 := (List.range 25).filter (fun w => 5 ≤ w)
      have hav4 : 4 ≤ (av20.filter (fun u => if u < 25 then B u else false)).length := by
        have hsub : ∀ u ∈ ((List.range 25).filter B).filter (fun w => 5 ≤ w),
            u ∈ av20.filter (fun u => if u < 25 then B u else false) := fun u hu => by
          rw [List.mem_filter] at hu ⊢
          have h1 := List.mem_filter.mp hu.1
          have hult := List.mem_range.mp h1.1
          exact ⟨List.mem_filter.mpr ⟨h1.1, hu.2⟩, by simp [hult, h1.2]⟩
        have hle1 := list_nodup_subset_len (nodup_filter_list _ (nodup_filter_list _ (@List.nodup_range 25))) hsub
        have hsub2 : ∀ u ∈ ((List.range 25).filter B).filter (fun w => !(5 ≤ w)), u ∈ ([0, 1] : List Nat) := fun u hu => by
          have h1 := List.mem_filter.mp (List.mem_filter.mp hu).1
          have h2 := (List.mem_filter.mp hu).2
          have hult : u < 5 := by simp at h2; omega
          match u with
          | 0 => simp
          | 1 => simp
          | 2 => rw [hB234.1] at h1; cases h1.2
          | 3 => rw [hB234.2.1] at h1; cases h1.2
          | 4 => rw [hB234.2.2] at h1; cases h1.2
          | _ + 5 => omega
        have hlt5 : (((List.range 25).filter B).filter (fun w => !(5 ≤ w))).length ≤ 2 :=
          list_nodup_subset_len (nodup_filter_list _ (nodup_filter_list _ (@List.nodup_range 25))) hsub2
        have hpart : ∀ (p : Nat → Bool) (xs : List Nat),
            (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
          intro p xs; induction xs with
          | nil => simp
          | cons x xs ih => simp only [List.filter_cons]; cases p x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        have hp := hpart (fun w => decide (5 ≤ w)) ((List.range 25).filter B)
        unfold cardRange at hBcard; omega
      have hok_all : ∀ S : List Nat, (∀ u ∈ S, (if u < 25 then B u else false) = true) →
          ∀ v : Nat, (if v < 25 then B v else false) = true → v ∉ S → okPlane5 S v = true := by
        intro S hS v hv hvn
        have hvlt : v < 25 := by
          by_cases h : v < 25
          · exact h
          · simp [h] at hv
        have hBv : B v = true := by simp [hvlt] at hv; exact hv
        exact okPlane5_of_free hBfree S
          (fun u hu => by
            have := hS u hu
            by_cases h : u < 25
            · exact h
            · simp [h] at this)
          (fun u hu => by
            have := hS u hu
            by_cases h : u < 25
            · simp [h] at this; exact this
            · simp [h] at this)
          v hvlt hBv hvn
      obtain ⟨L, hLmem, hLnd, hLlen, hLA, _, hLdom⟩ :=
        enumIndep_complete okPlane5 (fun u => if u < 25 then B u else false) hok_all
          av20 4 [0, 1] (nodup_filter_list _ (@List.nodup_range 25)) (by decide)
          (fun u hu hm => by have hf := (List.mem_filter.mp hm).2; simp at hu hf; rcases hu with rfl | rfl <;> omega)
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · simp [hB0]
            · simp [hB1])
          hav4
      refine ⟨L, hLmem, fun u hu => ⟨fun hBu => ?_, fun huL => ?_⟩⟩
      · by_cases huL : u ∈ L
        · exact huL
        · exfalso
          have hsub : ∀ w ∈ u :: L, w ∈ (List.range 25).filter B := fun w hw => by
            rcases List.mem_cons.mp hw with rfl | h
            · exact List.mem_filter.mpr ⟨List.mem_range.mpr hu, hBu⟩
            · have h1 := hLA w h
              have hwlt : w < 25 := by
                by_cases hlt : w < 25
                · exact hlt
                · simp [hlt] at h1
              exact List.mem_filter.mpr ⟨List.mem_range.mpr hwlt, by simpa [hwlt] using h1⟩
          have hle7 := list_nodup_subset_len (List.nodup_cons.mpr ⟨huL, hLnd⟩) hsub
          unfold cardRange at hBcard; simp at hle7 hLlen; omega
      · have h1 := hLA u huL; simpa [hu] using h1
    -- Extract the 6 plane counts of `A2` and deduce all equal `6`!
    have h6planes : ∀ (B : Nat → Bool), Prog3APFreeHeis 5 B → cardRange 125 B ≥ 26 → B 0 = true → B 1 = true →
        cardRange 25 (fun u => B (planeInf 5 u)) = 6 ∧
        ∀ m < 5, cardRange 25 (fun u => B (planeEmbed 5 m u)) = 6 := by
      intro B hBfree hB26 hB0 hB1
      have hBc : cardRange 5 B = 2 := by
        have hge2 : 2 ≤ cardRange 5 B := by
          have hsub : ∀ x ∈ [0, 1], x ∈ (List.range 5).filter B := fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB0⟩
            · exact List.mem_filter.mpr ⟨List.mem_range.mpr (by decide), hB1⟩
          have := list_nodup_subset_len (by decide : ([0, 1] : List Nat).Nodup) hsub
          simpa [cardRange] using this
        have hle2 := r3_z5_le_2 B (fun a b c ha hb hc hab hbc hac hap ⟨hAa, hAb, hAc⟩ => by
          have hP := (heis_plane_3ap_free oddField_5 hBfree).1
          have hmap : ∀ z, z < 5 → planeInf 5 z = z := fun z hz => by
            unfold planeInf heisIdx; rw [Nat.div_eq_of_lt hz, Nat.mod_eq_of_lt hz]; simp [Nat.mod_eq_of_lt hz]
          exact hP a b c (by omega) (by omega) (by omega) hab hbc hac
            (by rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hc])
            (by rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc]; exact hap)
            ⟨by dsimp only; rwa [hmap a ha], by dsimp only; rwa [hmap b hb], by dsimp only; rwa [hmap c hc]⟩)
        omega
      have hdec := heis_pencil_decomp oddField_5 B
      change cardRange 125 B + 5 * cardRange 5 B =
        cardRange 25 (fun u => B (planeInf 5 u)) +
        sumNat (List.range 5) (fun m => cardRange 25 (fun u => B (planeEmbed 5 m u))) at hdec
      rw [hBc] at hdec
      obtain ⟨hIf, hFf⟩ := heis_plane_3ap_free oddField_5 hBfree
      have hI6 : cardRange 25 (fun u => B (planeInf 5 u)) ≤ 6 := plane5_r3_le_6 _ hIf
      have hF6 : ∀ m < 5, cardRange 25 (fun u => B (planeEmbed 5 m u)) ≤ 6 := fun m hm => plane5_r3_le_6 _ (hFf m hm)
      have hsum_exp : sumNat (List.range 5) (fun m => cardRange 25 (fun u => B (planeEmbed 5 m u))) =
          cardRange 25 (fun u => B (planeEmbed 5 0 u)) + cardRange 25 (fun u => B (planeEmbed 5 1 u)) +
          cardRange 25 (fun u => B (planeEmbed 5 2 u)) + cardRange 25 (fun u => B (planeEmbed 5 3 u)) +
          cardRange 25 (fun u => B (planeEmbed 5 4 u)) := by
        have hr5 : List.range 5 = [0, 1, 2, 3, 4] := rfl
        rw [hr5, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, sumNat_cons, show sumNat [] _ = 0 from rfl]; omega
      rw [hsum_exp] at hdec
      have h0 := hF6 0 (by decide); have h1 := hF6 1 (by decide); have h2 := hF6 2 (by decide)
      have h3 := hF6 3 (by decide); have h4 := hF6 4 (by decide)
      refine ⟨by omega, fun m hm => ?_⟩
      match m with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | 4 => omega
      | _ + 5 => omega
    have hA2_card : cardRange 125 A2 = cardRange 125 A := by dsimp only [A2]; rw [hA2_sc.2, hA1_card]
    have hA2_6 := h6planes A2 hA2_sc.1 (by omega) hA2_0 hA2_1
    obtain ⟨hA2_If, hA2_Ff⟩ := heis_plane_3ap_free oddField_5 hA2_sc.1
    obtain ⟨L0, hL0mem, hL0iff⟩ := hclass _ (hA2_Ff 0 (by decide))
      (by simpa [planeEmbed, heisIdx] using hA2_0) (by simpa [planeEmbed, heisIdx] using hA2_1) (hA2_6.2 0 (by decide))
    obtain ⟨L5, hL5mem, hL5iff⟩ := hclass _ hA2_If
      (by simpa [planeInf, heisIdx] using hA2_0) (by simpa [planeInf, heisIdx] using hA2_1) hA2_6.1
    -- Pick vertical shears `r, s < 5` moving `L0` and `L5` into `reps10Plane5`!
    have hcov0 := List.all_eq_true.mp sols50_all_shear_covered L0 hL0mem
    have hcov5 := List.all_eq_true.mp sols50_all_shear_covered L5 hL5mem
    rw [List.any_eq_true] at hcov0 hcov5
    rcases hcov0 with ⟨r0, hr0_m, hr0_rep⟩
    rcases hcov5 with ⟨s0, hs0_m, hs0_rep⟩
    rw [List.any_eq_true] at hr0_rep hs0_rep
    rcases hr0_rep with ⟨R0, hR0_mem, hR0_eq⟩
    rcases hs0_rep with ⟨R5, hR5_mem, hR5_eq⟩
    rw [beq_iff_eq] at hR0_eq hR5_eq
    let r_inv := (5 - r0) % 5; let s_inv := (5 - s0) % 5
    let A3 : Nat → Bool := fun v => A2 (heis5ScaleShear 1 r_inv s_inv v)
    have hA3_sc := hScaleAuto 1 r_inv s_inv (by decide) (by decide) A2 hA2_sc.1
    have hA3_0 : A3 0 = true := by
      dsimp only [A3]; have : heis5ScaleShear 1 r_inv s_inv 0 = 0 := by simp [heis5ScaleShear, heisX, heisY, heisZ, heisIdx]
      rw [this]; exact hA2_0
    have hA3_1 : A3 1 = true := by
      dsimp only [A3]; have : heis5ScaleShear 1 r_inv s_inv 1 = 1 := by simp [heis5ScaleShear, heisX, heisY, heisZ, heisIdx]
      rw [this]; exact hA2_1
    have hA3_card : cardRange 125 A3 = cardRange 125 A := by dsimp only [A3]; rw [hA3_sc.2, hA2_card]
    have hA3_6 := h6planes A3 hA3_sc.1 (by omega) hA3_0 hA3_1
    obtain ⟨hA3_If, hA3_Ff⟩ := heis_plane_3ap_free oddField_5 hA3_sc.1
    obtain ⟨S1, hS1m, hS1iff⟩ := hclass _ (hA3_Ff 1 (by decide))
      (by simpa [planeEmbed, heisIdx] using hA3_0) (by simpa [planeEmbed, heisIdx] using hA3_1) (hA3_6.2 1 (by decide))
    obtain ⟨S2, hS2m, hS2iff⟩ := hclass _ (hA3_Ff 2 (by decide))
      (by simpa [planeEmbed, heisIdx] using hA3_0) (by simpa [planeEmbed, heisIdx] using hA3_1) (hA3_6.2 2 (by decide))
    obtain ⟨S3, hS3m, hS3iff⟩ := hclass _ (hA3_Ff 3 (by decide))
      (by simpa [planeEmbed, heisIdx] using hA3_0) (by simpa [planeEmbed, heisIdx] using hA3_1) (hA3_6.2 3 (by decide))
    obtain ⟨S4, hS4m, hS4iff⟩ := hclass _ (hA3_Ff 4 (by decide))
      (by simpa [planeEmbed, heisIdx] using hA3_0) (by simpa [planeEmbed, heisIdx] using hA3_1) (hA3_6.2 4 (by decide))
    -- Show `A3` on `H_0` matches `R0` and on `H_∞` matches `R5`!
    have hr0_lt := List.mem_range.mp hr0_m
    have hs0_lt := List.mem_range.mp hs0_m
    have hR0_A3 : ∀ v ∈ planeNCPts5 0 R0, v < 125 ∧ A3 v = true := by
      intro v hv
      unfold planeNCPts5 at hv
      simp only [show 0 < 5 by decide, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
      rcases hv with ⟨u, ⟨huR0, _⟩, rfl⟩
      refine ⟨heisIdx_lt (by decide) _ _ _, ?_⟩
      have hu_sh : u ∈ shearPlane5 r0 L0 := by
        have h1 := testBit_listToMask125 (shearPlane5 r0 L0) u
        have h2 := testBit_listToMask125 R0 u
        rw [hR0_eq, h2] at h1
        exact List.elem_iff.mp (h1.symm ▸ List.elem_iff.mpr huR0)
      unfold shearPlane5 at hu_sh; rcases List.mem_map.mp hu_sh with ⟨w, hwL0, rfl⟩
      have hwlt : w < 25 := by
        have : sols50Plane5.all (fun L => L.all (fun x => x < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this L0 hL0mem) w hwL0)
      have hA2w : A2 (planeEmbed 5 0 w) = true := (hL0iff w hwlt).mpr hwL0
      have hEq : heis5ScaleShear 1 r_inv s_inv (planeEmbed 5 0 (w / 5 * 5 + (w % 5 + r0 * (w / 5)) % 5)) =
                 planeEmbed 5 0 w := by
        unfold heis5ScaleShear planeEmbed; dsimp only
        have hlt5 : (w % 5 + r0 * (w / 5)) % 5 < 5 := Nat.mod_lt _ (by decide)
        have hdiv : (w / 5 * 5 + (w % 5 + r0 * (w / 5)) % 5) / 5 = w / 5 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5), Nat.div_eq_of_lt hlt5, Nat.zero_add]
        have hmod : (w / 5 * 5 + (w % 5 + r0 * (w / 5)) % 5) % 5 = (w % 5 + r0 * (w / 5)) % 5 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt5]
        rw [hdiv, hmod]
        have hc := heis_coords_idx (by decide : 0 < 5) (w / 5) (0 * (w / 5))
          ((w % 5 + r0 * (w / 5)) % 5 + (5 + 1) / 2 * 0 * (w / 5) * (w / 5))
        rw [hc.1, hc.2.1, hc.2.2]
        unfold heisIdx; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.zero_mod, Nat.mod_mod]
        have hz : ((w % 5 + r0 * (w / 5)) % 5 + r_inv * (w / 5 % 5)) % 5 = w % 5 := by
          dsimp only [r_inv]
          have hL : ((w % 5 + r0 * (w / 5)) % 5 + (5 - r0) % 5 * (w / 5 % 5)) % 5 =
                    (w % 5 + r0 * (w / 5) + (5 - r0) * (w / 5)) % 5 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hmid : w % 5 + r0 * (w / 5) + (5 - r0) * (w / 5) = w % 5 + (r0 + (5 - r0)) * (w / 5) := by grind
          rw [hL, hmid, show r0 + (5 - r0) = 5 by omega, Nat.add_mul_mod_self_left, Nat.mod_mod]
        rw [hz]
      dsimp only [A3]; rwa [hEq]
    have hR5_A3 : ∀ v ∈ planeNCPts5 5 R5, v < 125 ∧ A3 v = true := by
      intro v hv
      unfold planeNCPts5 at hv
      simp only [show ¬ (5 < 5) by decide, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
      rcases hv with ⟨u, ⟨huR5, _⟩, rfl⟩
      refine ⟨heisIdx_lt (by decide) _ _ _, ?_⟩
      have hu_sh : u ∈ shearPlane5 s0 L5 := by
        have h1 := testBit_listToMask125 (shearPlane5 s0 L5) u
        have h2 := testBit_listToMask125 R5 u
        rw [hR5_eq, h2] at h1
        exact List.elem_iff.mp (h1.symm ▸ List.elem_iff.mpr huR5)
      unfold shearPlane5 at hu_sh; rcases List.mem_map.mp hu_sh with ⟨w, hwL5, rfl⟩
      have hwlt : w < 25 := by
        have : sols50Plane5.all (fun L => L.all (fun x => x < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this L5 hL5mem) w hwL5)
      have hA2w : A2 (planeInf 5 w) = true := (hL5iff w hwlt).mpr hwL5
      have hEq : heis5ScaleShear 1 r_inv s_inv (planeInf 5 (w / 5 * 5 + (w % 5 + s0 * (w / 5)) % 5)) =
                 planeInf 5 w := by
        unfold heis5ScaleShear planeInf; dsimp only
        have hlt5 : (w % 5 + s0 * (w / 5)) % 5 < 5 := Nat.mod_lt _ (by decide)
        have hdiv : (w / 5 * 5 + (w % 5 + s0 * (w / 5)) % 5) / 5 = w / 5 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 5), Nat.div_eq_of_lt hlt5, Nat.zero_add]
        have hmod : (w / 5 * 5 + (w % 5 + s0 * (w / 5)) % 5) % 5 = (w % 5 + s0 * (w / 5)) % 5 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt5]
        rw [hdiv, hmod]
        have hc := heis_coords_idx (by decide : 0 < 5) 0 (w / 5) ((w % 5 + s0 * (w / 5)) % 5)
        rw [hc.1, hc.2.1, hc.2.2]
        unfold heisIdx; simp only [Nat.zero_mod, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.mod_mod]
        have hz : ((w % 5 + s0 * (w / 5)) % 5 + s_inv * (w / 5 % 5)) % 5 = w % 5 := by
          dsimp only [s_inv]
          have hL : ((w % 5 + s0 * (w / 5)) % 5 + (5 - s0) % 5 * (w / 5 % 5)) % 5 =
                    (w % 5 + s0 * (w / 5) + (5 - s0) * (w / 5)) % 5 := by
            simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
          have hmid : w % 5 + s0 * (w / 5) + (5 - s0) * (w / 5) = w % 5 + (s0 + (5 - s0)) * (w / 5) := by grind
          rw [hL, hmid, show s0 + (5 - s0) = 5 by omega, Nat.add_mul_mod_self_left, Nat.mod_mod]
        rw [hz]
      dsimp only [A3]; rwa [hEq]
    have hSk_A3 : ∀ (m : Nat) (hm : m < 5) (S : List Nat), S ∈ sols50Plane5 →
        (∀ u < 25, A3 (planeEmbed 5 m u) = true ↔ u ∈ S) →
        ∀ v ∈ planeNCPts5 m S, v < 125 ∧ A3 v = true := by
      intro m hm S hSm hSiff v hv
      unfold planeNCPts5 at hv
      simp only [hm, ↓reduceIte, List.mem_map, List.mem_filter, decide_eq_true_eq] at hv
      rcases hv with ⟨u, ⟨huS, _⟩, rfl⟩
      have hult : u < 25 := by
        have : sols50Plane5.all (fun L => L.all (fun x => x < 25)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this S hSm) u huS)
      exact ⟨heisIdx_lt (by decide) _ _ _, (hSiff u hult).mpr huS⟩
    -- Soundness of `prog5PairForbMask` & `prog5ForbBetween` against `Prog3APFreeHeis 5 A3`:
    have hBit1 : ∀ a w : Nat, (((1 <<< a) >>> w) &&& 1 == 1) = true → w = a := by
      intro a w hw
      by_cases hwa : w = a
      · exact hwa
      · exfalso
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow] at hw
        by_cases hlt : a < w
        · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)] at hw; simp at hw
        · have hpow : 2 ^ a = 2 ^ (a - w) * 2 ^ w := by rw [← Nat.pow_add, show a - w + w = a by omega]
          rw [hpow, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)), nat_pow_even_sub (by omega)] at hw
          simp [Nat.and_one_is_mod] at hw
    have hOrBit : ∀ a b w : Nat, (((a ||| b) >>> w) &&& 1 == 1) = true →
        ((a >>> w) &&& 1 == 1) = true ∨ ((b >>> w) &&& 1 == 1) = true := by
      intro a b w hw
      rw [Nat.shiftRight_or_distrib, and_one_or] at hw
      have b1 : (a >>> w) &&& 1 = 0 ∨ (a >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      have b2 : (b >>> w) &&& 1 = 0 ∨ (b >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
      · rw [b1, b2] at hw; simp at hw
      · exact Or.inr (beq_iff_eq.mpr b2)
      · exact Or.inl (beq_iff_eq.mpr b1)
      · exact Or.inl (beq_iff_eq.mpr b1)
    have hPairForb : ∀ u v : Nat, u < 125 → v < 125 → u ≠ v → A3 u = true → A3 v = true →
        ∀ w : Nat, ((prog5PairForbMask u v >>> w) &&& 1 == 1) = true → A3 w = false := by
      intro u v hu hv huv hAu hAv w hw
      have hmul0 : ∀ x, x < 125 → heisMul 5 x 0 = x := fun x hx => by
        unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) hx
      have h1ne : heisMul 5 (heisInv 5 u) v ≠ 0 := fun hz => huv (by
        have := heisMul_inv_right (by decide : 0 < 5) u v hv
        rw [hz, hmul0 u hu] at this; exact this)
      have h2ne : heisMul 5 (heisInv 5 v) u ≠ 0 := fun hz => huv (by
        have := heisMul_inv_right (by decide : 0 < 5) v u hu
        rw [hz, hmul0 v hv] at this; exact this.symm)
      have h3ne : sqInv5 (heisMul 5 (heisInv 5 u) v) ≠ 0 := fun hz => h1ne (by
        have := sqInv5_sq ⟨heisMul 5 (heisInv 5 u) v, heisIdx_lt (by decide) _ _ _⟩
        dsimp only at this; rw [hz, hmul0 0 (by decide)] at this; exact this.symm)
      unfold prog5PairForbMask at hw; dsimp only at hw
      cases hAw : A3 w
      · rfl
      · exfalso
        rcases hOrBit _ _ w hw with h12 | h3
        · rcases hOrBit _ _ w h12 with h1 | h2
          · have hweq := hBit1 _ w h1; subst hweq
            have hp1 : heisMul 5 u (heisMul 5 (heisInv 5 u) v) = v := heisMul_inv_right (by decide) u v hv
            exact hA3_sc.1 u (heisMul 5 (heisInv 5 u) v) hu (heisIdx_lt (by decide) _ _ _) h1ne
              ⟨hAu, by rwa [hp1], by rwa [hp1]⟩
          · have hweq := hBit1 _ w h2; subst hweq
            have hp1 : heisMul 5 v (heisMul 5 (heisInv 5 v) u) = u := heisMul_inv_right (by decide) v u hu
            exact hA3_sc.1 v (heisMul 5 (heisInv 5 v) u) hv (heisIdx_lt (by decide) _ _ _) h2ne
              ⟨hAv, by rwa [hp1], by rwa [hp1]⟩
        · have hweq := hBit1 _ w h3; subst hweq
          have hsq := sqInv5_sq ⟨heisMul 5 (heisInv 5 u) v, heisIdx_lt (by decide) _ _ _⟩
          dsimp only at hsq
          have hp2 : heisMul 5 (heisMul 5 u (sqInv5 (heisMul 5 (heisInv 5 u) v)))
                       (sqInv5 (heisMul 5 (heisInv 5 u) v)) = v := by
            rw [heisMul_assoc (by decide), hsq, heisMul_inv_right (by decide) u v hv]
          exact hA3_sc.1 u (sqInv5 (heisMul 5 (heisInv 5 u) v)) hu (heisIdx_lt (by decide) _ _ _) h3ne
            ⟨hAu, hAw, by rwa [hp2]⟩
    have hBetForb : ∀ X Y : List Nat,
        (∀ x ∈ X, x < 125 ∧ A3 x = true) → (∀ y ∈ Y, y < 125 ∧ A3 y = true) →
        (∀ x ∈ X, ∀ y ∈ Y, x ≠ y) →
        ∀ w : Nat, ((prog5ForbBetween X Y >>> w) &&& 1 == 1) = true → A3 w = false := by
      intro X Y hX hY hdisj
      have hfold_or : ∀ (xs : List Nat) (f : Nat → Nat) (acc : Nat),
          (∀ x ∈ xs, ∀ w, ((f x >>> w) &&& 1 == 1) = true → A3 w = false) →
          (∀ w, ((acc >>> w) &&& 1 == 1) = true → A3 w = false) →
          ∀ w, ((xs.foldl (fun a x => a ||| f x) acc >>> w) &&& 1 == 1) = true → A3 w = false := by
        intro xs f; induction xs with
        | nil => intro acc _ hacc w hw; exact hacc w hw
        | cons x xs ih =>
          intro acc hfx hacc; simp only [List.foldl_cons]
          refine ih (acc ||| f x) (fun y hy => hfx y (List.mem_cons_of_mem x hy)) (fun w hw => ?_)
          rcases hOrBit acc (f x) w hw with h1 | h2
          · exact hacc w h1
          · exact hfx x (List.mem_cons_self ..) w h2
      have houter : ∀ (xs : List Nat) (acc : Nat),
          (∀ x ∈ xs, x < 125 ∧ A3 x = true) → (∀ x ∈ xs, ∀ y ∈ Y, x ≠ y) →
          (∀ w, ((acc >>> w) &&& 1 == 1) = true → A3 w = false) →
          ∀ w, ((xs.foldl (fun a u => Y.foldl (fun a2 v => a2 ||| prog5PairForbMask u v) a) acc >>> w) &&& 1 == 1) = true →
            A3 w = false := by
        intro xs; induction xs with
        | nil => intro acc _ _ hacc w hw; exact hacc w hw
        | cons x xs ih =>
          intro acc hx1 hx2 hacc; simp only [List.foldl_cons]
          refine ih _ (fun u hu => hx1 u (List.mem_cons_of_mem x hu))
            (fun u hu => hx2 u (List.mem_cons_of_mem x hu))
            (hfold_or Y (prog5PairForbMask x) acc (fun y hy =>
              hPairForb x y (hx1 x (List.mem_cons_self ..)).1 (hY y hy).1
                (hx2 x (List.mem_cons_self ..) y hy)
                (hx1 x (List.mem_cons_self ..)).2 (hY y hy).2) hacc)
      exact houter X 0 hX hdisj (fun _ hw => by simp at hw)
    -- Disjointness of non-central points across distinct planes `m1 ≠ m2 ∈ {0, 1, 2, 3, 4, 5}`:
    have hDisjPlanes : ∀ (m1 m2 : Nat), m1 < 6 → m2 < 6 → m1 ≠ m2 →
        ∀ u1 u2 : Nat, 5 ≤ u1 → u1 < 25 → 5 ≤ u2 → u2 < 25 →
        (if m1 < 5 then planeEmbed 5 m1 else planeInf 5) u1 ≠
        (if m2 < 5 then planeEmbed 5 m2 else planeInf 5) u2 := by
      have hfin : ∀ m1 m2 : Fin 6, m1 ≠ m2 → ∀ u1 u2 : Fin 25, 5 ≤ u1.val → 5 ≤ u2.val →
          (if m1.val < 5 then planeEmbed 5 m1.val else planeInf 5) u1.val ≠
          (if m2.val < 5 then planeEmbed 5 m2.val else planeInf 5) u2.val := by decide +kernel
      intro m1 m2 hm1 hm2 hne u1 u2 hu1 hu1' hu2 hu2'
      exact hfin ⟨m1, hm1⟩ ⟨m2, hm2⟩ (Fin.ne_of_val_ne hne) ⟨u1, hu1'⟩ ⟨u2, hu2'⟩ hu1 hu2
    have hDisjNC : ∀ (m1 m2 : Nat) (L1 L2 : List Nat), m1 < 6 → m2 < 6 → m1 ≠ m2 →
        L1 ∈ sols50Plane5 → L2 ∈ sols50Plane5 →
        ∀ x ∈ planeNCPts5 m1 L1, ∀ y ∈ planeNCPts5 m2 L2, x ≠ y := by
      have hall25 : sols50Plane5.all (fun L => L.all (fun x => x < 25)) = true := by decide +kernel
      intro m1 m2 L1 L2 hm1 hm2 hne hL1 hL2 x hx y hy
      unfold planeNCPts5 at hx hy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u1, hu1, rfl⟩; rcases hy with ⟨u2, hu2, rfl⟩
      rw [List.mem_filter, decide_eq_true_eq] at hu1 hu2
      have h1lt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall25 L1 hL1) u1 hu1.1)
      have h2lt := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall25 L2 hL2) u2 hu2.1)
      exact hDisjPlanes m1 m2 hm1 hm2 hne u1 u2 hu1.2 h1lt hu2.2 h2lt
    have hR0_s50 : R0 ∈ sols50Plane5 := (List.mem_filter.mp hR0_mem).1
    have hR5_s50 : R5 ∈ sols50Plane5 := (List.mem_filter.mp hR5_mem).1
    have hS1A := hSk_A3 1 (by decide) S1 hS1m hS1iff
    have hS2A := hSk_A3 2 (by decide) S2 hS2m hS2iff
    have hS3A := hSk_A3 3 (by decide) S3 hS3m hS3iff
    have hS4A := hSk_A3 4 (by decide) S4 hS4m hS4iff
    have hFOr : ∀ a b : Nat,
        (∀ w, ((a >>> w) &&& 1 == 1) = true → A3 w = false) →
        (∀ w, ((b >>> w) &&& 1 == 1) = true → A3 w = false) →
        ∀ w, (((a ||| b) >>> w) &&& 1 == 1) = true → A3 w = false := fun a b ha hb w hw => by
      rcases hOrBit a b w hw with h1 | h2
      · exact ha w h1
      · exact hb w h2
    have hAndZero : ∀ (F : Nat) (L : List Nat),
        (∀ w, ((F >>> w) &&& 1 == 1) = true → A3 w = false) →
        (∀ w ∈ L, w < 125 ∧ A3 w = true) → (F &&& listToMask125 L) = 0 := by
      intro F L hF hL
      apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit, Nat.testBit_and]
      cases h1 : F.testBit i
      · simp
      · cases h2 : (listToMask125 L).testBit i
        · simp
        · exfalso
          have ht1 : ((F >>> i) &&& 1 == 1) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at h1
            rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h1
          have ht2 : ((listToMask125 L >>> i) &&& 1 == 1) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq] at h2
            rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h2
          rw [testBit_listToMask125] at ht2
          have hT := (hL i (List.elem_iff.mp ht2)).2; have hFf := hF i ht1; rw [hT] at hFf; cases hFf
    have hfb1 := hBetForb _ _ hR0_A3 hR5_A3 (hDisjNC 0 5 R0 R5 (by decide) (by decide) (by decide) hR0_s50 hR5_s50)
    have hfb01 := hBetForb _ _ hR0_A3 hS1A (hDisjNC 0 1 R0 S1 (by decide) (by decide) (by decide) hR0_s50 hS1m)
    have hfb51 := hBetForb _ _ hR5_A3 hS1A (hDisjNC 5 1 R5 S1 (by decide) (by decide) (by decide) hR5_s50 hS1m)
    have hfb2 := hFOr _ _ (hFOr _ _ hfb1 hfb01) hfb51
    have hfb02 := hBetForb _ _ hR0_A3 hS2A (hDisjNC 0 2 R0 S2 (by decide) (by decide) (by decide) hR0_s50 hS2m)
    have hfb52 := hBetForb _ _ hR5_A3 hS2A (hDisjNC 5 2 R5 S2 (by decide) (by decide) (by decide) hR5_s50 hS2m)
    have hfb12 := hBetForb _ _ hS1A hS2A (hDisjNC 1 2 S1 S2 (by decide) (by decide) (by decide) hS1m hS2m)
    have hfb3 := hFOr _ _ (hFOr _ _ (hFOr _ _ hfb2 hfb02) hfb52) hfb12
    have hfb03 := hBetForb _ _ hR0_A3 hS3A (hDisjNC 0 3 R0 S3 (by decide) (by decide) (by decide) hR0_s50 hS3m)
    have hfb53 := hBetForb _ _ hR5_A3 hS3A (hDisjNC 5 3 R5 S3 (by decide) (by decide) (by decide) hR5_s50 hS3m)
    have hfb13 := hBetForb _ _ hS1A hS3A (hDisjNC 1 3 S1 S3 (by decide) (by decide) (by decide) hS1m hS3m)
    have hfb23 := hBetForb _ _ hS2A hS3A (hDisjNC 2 3 S2 S3 (by decide) (by decide) (by decide) hS2m hS3m)
    have hfb4 := hFOr _ _ (hFOr _ _ (hFOr _ _ (hFOr _ _ hfb3 hfb03) hfb53) hfb13) hfb23
    have hz1 := hAndZero _ _ hfb1 hS1A
    have hz2 := hAndZero _ _ hfb2 hS2A
    have hz3 := hAndZero _ _ hfb3 hS3A
    have hz4 := hAndZero _ _ hfb4 hS4A
    have hchk := checkNo26Heis5_ok
    unfold checkNo26Heis5 at hchk; dsimp only at hchk
    have hc0 := List.all_eq_true.mp hchk (planeNCPts5 0 R0) (List.mem_map.mpr ⟨R0, hR0_mem, rfl⟩)
    have hc5 := List.all_eq_true.mp hc0 (planeNCPts5 5 R5) (List.mem_map.mpr ⟨R5, hR5_mem, rfl⟩)
    have hc1 := List.all_eq_true.mp hc5 (planeNCPts5 1 S1, listToMask125 (planeNCPts5 1 S1)) (List.mem_map.mpr ⟨S1, hS1m, rfl⟩)
    dsimp only at hc1; rw [hz1] at hc1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc1
    have hc2 := List.all_eq_true.mp hc1 (planeNCPts5 2 S2, listToMask125 (planeNCPts5 2 S2)) (List.mem_map.mpr ⟨S2, hS2m, rfl⟩)
    dsimp only at hc2; rw [hz2] at hc2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc2
    have hc3 := List.all_eq_true.mp hc2 (planeNCPts5 3 S3, listToMask125 (planeNCPts5 3 S3)) (List.mem_map.mpr ⟨S3, hS3m, rfl⟩)
    dsimp only at hc3; rw [hz3] at hc3; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc3
    have hc4 := List.all_eq_true.mp hc3 (listToMask125 (planeNCPts5 4 S4)) (List.mem_map.mpr ⟨S4, hS4m, rfl⟩)
    rw [hz4] at hc4; simp at hc4

/-! ### Part 5: CROWN THEOREM 4C — Non-Abelian Heisenberg Phase Inversion `r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25` -/

/-- Explicit size-16 `Eq3APFreeHeis 5` witness in `Heis_3(𝔽_5)`. -/
def heis5EqWitness16 : List Nat := [0, 4, 5, 22, 26, 33, 42, 44, 66, 69, 71, 74, 101, 107, 119, 120]

private theorem heis5EqWitness16_ok :
    heis5EqWitness16.length = 16 ∧
    cardRange 125 (fun v => heis5EqWitness16.elem v) = 16 ∧
    heis5EqWitness16.all (fun x => heis5EqWitness16.all (fun y =>
      if x == y then true
      else
        let z := heisMul 5 (heisInv 5 x) (heisMul 5 y y)
        z == x || z == y || !heis5EqWitness16.elem z)) = true := by
  decide +kernel

/-- The 5 disjoint 20-vertex affine-line components around `(1, 0, 0)` (outside `H_0 = {y = 0}`):
    `comp5List m` (`m = 1..4`): `{(x, y, z) : m*x + y ≡ m (mod 5), (x, y) ≠ (1, 0)}`,
    `comp5List 5`: `{(1, y, z) : y ≠ 0}`. -/
def comp5List (k : Nat) : List Nat :=
  (List.range 125).filter (fun v =>
    let x := heisX 5 v; let y := heisY 5 v
    if k == 5 then x == 1 && y != 0
    else (k * x + y) % 5 == k && !(x == 1 && y == 0))

/-- Exact `Eq3APFreeHeis 5` compatibility check for adding `v` to `S ∪ {25}` (where `25 = (1,0,0)`). -/
def eq5Forbidden (u v w : Nat) : Bool :=
  u != v && u != w && v != w &&
  (heisMul 5 u w == heisMul 5 v v || heisMul 5 w u == heisMul 5 v v ||
   heisMul 5 v w == heisMul 5 u u || heisMul 5 w v == heisMul 5 u u ||
   heisMul 5 u v == heisMul 5 w w || heisMul 5 v u == heisMul 5 w w)

def okEqComp5 (S : List Nat) (v : Nat) : Bool :=
  (25 :: S).all (fun a => (25 :: S).all (fun b =>
    if a == b then true else !eq5Forbidden a b v))

def eqComp5S4 (k : Nat) : List (List Nat) :=
  enumIndep okEqComp5 4 [] (comp5List k)

/-- Shear-orbit reps (`7` of `35`!) in `Comp 1` under `(x, y, z) ↦ (x, y, z + s*y)` fixing `25 = (1,0,0)`. -/
def shearY5 (s : Nat) (L : List Nat) : List Nat :=
  L.map (fun v => heis5ScaleShear 1 0 s v)

def eqComp1Reps7 : List (List Nat) :=
  (eqComp5S4 1).filter (fun L =>
    let mL := listToMask125 L
    (List.range 5).all (fun s => mL ≤ listToMask125 (shearY5 s L)))

/-- Precomputed `Eq3AP` forbidden bitmask for pair `(u, v)` in `Heis_3(𝔽_5)` (using exact squaring inverse!). -/
def eq5PairForbMask (u v : Nat) : Nat :=
  let sq (y : Nat) : Nat := heisMul 5 y y
  let sqInv (w : Nat) : Nat :=
    let x := heisX 5 w; let y := heisY 5 w; let z := heisZ 5 w
    let x0 := (3 * x) % 5; let y0 := (3 * y) % 5
    heisIdx 5 x0 y0 (3 * (z + 5 - (x0 * y0) % 5))
  let cands := [
    heisMul 5 (heisInv 5 u) (sq v),
    heisMul 5 (sq v) (heisInv 5 u),
    heisMul 5 (heisInv 5 v) (sq u),
    heisMul 5 (sq u) (heisInv 5 v),
    sqInv (heisMul 5 u v),
    sqInv (heisMul 5 v u)
  ]
  cands.foldl (fun acc c => if c != u && c != v then acc ||| (1 <<< c) else acc) 0

def eq5ForbBetween (A B : List Nat) : Nat :=
  A.foldl (fun acc u => B.foldl (fun acc2 v => acc2 ||| eq5PairForbMask u v) acc) 0

/-- Pure-kernel proof that NO quadruple `(S1, S2, S3, S4)` of size-4 sets in `(Comp 1, Comp 2, Comp 3, Comp 4)`
    survives `Eq3APFreeHeis 5` with `25 = (1, 0, 0)` (`7 × 35 = 245` pairs, `410` triples → `0` quads!)! -/
def checkNoEqQuad4 : Bool :=
  let r1 := eqComp1Reps7
  let s2 := eqComp5S4 2
  let s3 := eqComp5S4 3
  let s4 := eqComp5S4 4
  let m3 := s3.map (fun C => (C, listToMask125 C))
  let m4 := s4.map listToMask125
  r1.all (fun A =>
    s2.all (fun B =>
      let fb12 := eq5ForbBetween A B
      m3.all (fun (C, mc) =>
        if (fb12 &&& mc) != 0 then true
        else
          let fb123 := fb12 ||| eq5ForbBetween A C ||| eq5ForbBetween B C
          m4.all (fun md => (fb123 &&& md) != 0))))

private theorem checkNoEq5_all_comps :
    enumIndep okEqComp5 5 [] (comp5List 1) = [] ∧
    enumIndep okEqComp5 5 [] (comp5List 2) = [] ∧
    enumIndep okEqComp5 5 [] (comp5List 3) = [] ∧
    enumIndep okEqComp5 5 [] (comp5List 4) = [] ∧
    enumIndep okEqComp5 5 [] (comp5List 5) = [] := by
  decide +kernel

private theorem checkNoEqQuad4_ok : checkNoEqQuad4 = true := by decide +kernel

private theorem eqComp1_shear_covered :
    (eqComp5S4 1).all (fun L =>
      (List.range 5).any (fun s =>
        eqComp1Reps7.any (fun R => listToMask125 (shearY5 s L) == listToMask125 R))) = true := by
  decide +kernel

/-- Explicit `Aut(Heis_3(𝔽_5))` family `φ_b(x, y, z) = (x + b*y, y, z + 3*b*y^2)` fixing `(1, 0, 0)`
    and permuting the 5 components `Comp 1..5` transitively (`b = 0..4`)! -/
def heis5StabShift (b v : Nat) : Nat :=
  let x := heisX 5 v; let y := heisY 5 v; let z := heisZ 5 v
  heisIdx 5 (x + b * y) y (z + 3 * b * y * y)

/-- General automorphism of `Heis_3(𝔽_5)` mapping `(1, 0, 0)` to ANY non-central `u ∈ [5, 125)`:
    `heis5AutTo a b c d r s (x, y, z) = (a*x + b*y, c*x + d*y, (ad-bc)*z + 3*(a*c*x^2 + b*d*y^2 + 2*b*c*x*y) + r*x + s*y)`! -/
def heis5Aut (a b c d r s v : Nat) : Nat :=
  let x := heisX 5 v; let y := heisY 5 v; let z := heisZ 5 v
  let det := (a * d + 4 * b * c) % 5
  heisIdx 5 (a * x + b * y) (c * x + d * y)
    (det * z + 3 * (a * c * x * x + b * d * y * y + 2 * b * c * x * y) + r * x + s * y)

private theorem heis5Aut_hom (a b c d r s : Nat) :
    ∀ u v : Fin 125, heis5Aut a b c d r s (heisMul 5 u.val v.val) =
      heisMul 5 (heis5Aut a b c d r s u.val) (heis5Aut a b c d r s v.val) := by
  intro u v
  unfold heis5Aut heisMul; dsimp only
  have h1 := heis_coords_idx (by decide : 0 < 5) (heisX 5 u.val + heisX 5 v.val) (heisY 5 u.val + heisY 5 v.val)
    (heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val)
  have h2 := heis_coords_idx (by decide : 0 < 5) (a * heisX 5 u.val + b * heisY 5 u.val)
    (c * heisX 5 u.val + d * heisY 5 u.val)
    ((a * d + 4 * b * c) % 5 * heisZ 5 u.val +
     3 * (a * c * heisX 5 u.val * heisX 5 u.val + b * d * heisY 5 u.val * heisY 5 u.val + 2 * b * c * heisX 5 u.val * heisY 5 u.val) +
     r * heisX 5 u.val + s * heisY 5 u.val)
  have h3 := heis_coords_idx (by decide : 0 < 5) (a * heisX 5 v.val + b * heisY 5 v.val)
    (c * heisX 5 v.val + d * heisY 5 v.val)
    ((a * d + 4 * b * c) % 5 * heisZ 5 v.val +
     3 * (a * c * heisX 5 v.val * heisX 5 v.val + b * d * heisY 5 v.val * heisY 5 v.val + 2 * b * c * heisX 5 v.val * heisY 5 v.val) +
     r * heisX 5 v.val + s * heisY 5 v.val)
  rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, h3.1, h3.2.1, h3.2.2]
  unfold heisIdx
  have hx : (a * ((heisX 5 u.val + heisX 5 v.val) % 5) + b * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
            ((a * heisX 5 u.val + b * heisY 5 u.val) % 5 + (a * heisX 5 v.val + b * heisY 5 v.val) % 5) % 5 := by
    have hL : (a * ((heisX 5 u.val + heisX 5 v.val) % 5) + b * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
              (a * (heisX 5 u.val + heisX 5 v.val) + b * (heisY 5 u.val + heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hR : ((a * heisX 5 u.val + b * heisY 5 u.val) % 5 + (a * heisX 5 v.val + b * heisY 5 v.val) % 5) % 5 =
              ((a * heisX 5 u.val + b * heisY 5 u.val) + (a * heisX 5 v.val + b * heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hL, hR]; congr 1; grind
  have hy : (c * ((heisX 5 u.val + heisX 5 v.val) % 5) + d * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
            ((c * heisX 5 u.val + d * heisY 5 u.val) % 5 + (c * heisX 5 v.val + d * heisY 5 v.val) % 5) % 5 := by
    have hL : (c * ((heisX 5 u.val + heisX 5 v.val) % 5) + d * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
              (c * (heisX 5 u.val + heisX 5 v.val) + d * (heisY 5 u.val + heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hR : ((c * heisX 5 u.val + d * heisY 5 u.val) % 5 + (c * heisX 5 v.val + d * heisY 5 v.val) % 5) % 5 =
              ((c * heisX 5 u.val + d * heisY 5 u.val) + (c * heisX 5 v.val + d * heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [hL, hR]; congr 1; grind
  have hz : ((a * d + 4 * b * c) % 5 * ((heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) % 5) +
             3 * (a * c * ((heisX 5 u.val + heisX 5 v.val) % 5) * ((heisX 5 u.val + heisX 5 v.val) % 5) +
                  b * d * ((heisY 5 u.val + heisY 5 v.val) % 5) * ((heisY 5 u.val + heisY 5 v.val) % 5) +
                  2 * b * c * ((heisX 5 u.val + heisX 5 v.val) % 5) * ((heisY 5 u.val + heisY 5 v.val) % 5)) +
             r * ((heisX 5 u.val + heisX 5 v.val) % 5) + s * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
            (((a * d + 4 * b * c) % 5 * heisZ 5 u.val +
              3 * (a * c * heisX 5 u.val * heisX 5 u.val + b * d * heisY 5 u.val * heisY 5 u.val + 2 * b * c * heisX 5 u.val * heisY 5 u.val) +
              r * heisX 5 u.val + s * heisY 5 u.val) % 5 +
             ((a * d + 4 * b * c) % 5 * heisZ 5 v.val +
              3 * (a * c * heisX 5 v.val * heisX 5 v.val + b * d * heisY 5 v.val * heisY 5 v.val + 2 * b * c * heisX 5 v.val * heisY 5 v.val) +
              r * heisX 5 v.val + s * heisY 5 v.val) % 5 +
             (a * heisX 5 u.val + b * heisY 5 u.val) % 5 * ((c * heisX 5 v.val + d * heisY 5 v.val) % 5)) % 5 := by
    have hL : ((a * d + 4 * b * c) % 5 * ((heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) % 5) +
               3 * (a * c * ((heisX 5 u.val + heisX 5 v.val) % 5) * ((heisX 5 u.val + heisX 5 v.val) % 5) +
                    b * d * ((heisY 5 u.val + heisY 5 v.val) % 5) * ((heisY 5 u.val + heisY 5 v.val) % 5) +
                    2 * b * c * ((heisX 5 u.val + heisX 5 v.val) % 5) * ((heisY 5 u.val + heisY 5 v.val) % 5)) +
               r * ((heisX 5 u.val + heisX 5 v.val) % 5) + s * ((heisY 5 u.val + heisY 5 v.val) % 5)) % 5 =
              ((a * d + 4 * b * c) * (heisZ 5 u.val + heisZ 5 v.val + heisX 5 u.val * heisY 5 v.val) +
               3 * (a * c * (heisX 5 u.val + heisX 5 v.val) * (heisX 5 u.val + heisX 5 v.val) +
                    b * d * (heisY 5 u.val + heisY 5 v.val) * (heisY 5 u.val + heisY 5 v.val) +
                    2 * b * c * (heisX 5 u.val + heisX 5 v.val) * (heisY 5 u.val + heisY 5 v.val)) +
               r * (heisX 5 u.val + heisX 5 v.val) + s * (heisY 5 u.val + heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    have hR : (((a * d + 4 * b * c) % 5 * heisZ 5 u.val +
                3 * (a * c * heisX 5 u.val * heisX 5 u.val + b * d * heisY 5 u.val * heisY 5 u.val + 2 * b * c * heisX 5 u.val * heisY 5 u.val) +
                r * heisX 5 u.val + s * heisY 5 u.val) % 5 +
               ((a * d + 4 * b * c) % 5 * heisZ 5 v.val +
                3 * (a * c * heisX 5 v.val * heisX 5 v.val + b * d * heisY 5 v.val * heisY 5 v.val + 2 * b * c * heisX 5 v.val * heisY 5 v.val) +
                r * heisX 5 v.val + s * heisY 5 v.val) % 5 +
               (a * heisX 5 u.val + b * heisY 5 u.val) % 5 * ((c * heisX 5 v.val + d * heisY 5 v.val) % 5)) % 5 =
              (((a * d + 4 * b * c) * heisZ 5 u.val +
                3 * (a * c * heisX 5 u.val * heisX 5 u.val + b * d * heisY 5 u.val * heisY 5 u.val + 2 * b * c * heisX 5 u.val * heisY 5 u.val) +
                r * heisX 5 u.val + s * heisY 5 u.val) +
               ((a * d + 4 * b * c) * heisZ 5 v.val +
                3 * (a * c * heisX 5 v.val * heisX 5 v.val + b * d * heisY 5 v.val * heisY 5 v.val + 2 * b * c * heisX 5 v.val * heisY 5 v.val) +
                r * heisX 5 v.val + s * heisY 5 v.val) +
               (a * heisX 5 u.val + b * heisY 5 u.val) * (c * heisX 5 v.val + d * heisY 5 v.val)) % 5 := by
      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rw [hL, hR]
    have hdiff : ∀ (x1 y1 z1 x2 y2 z2 : Nat),
        ((a * d + 4 * b * c) * (z1 + z2 + x1 * y2) +
         3 * (a * c * (x1 + x2) * (x1 + x2) + b * d * (y1 + y2) * (y1 + y2) + 2 * b * c * (x1 + x2) * (y1 + y2)) +
         r * (x1 + x2) + s * (y1 + y2)) =
        (((a * d + 4 * b * c) * z1 + 3 * (a * c * x1 * x1 + b * d * y1 * y1 + 2 * b * c * x1 * y1) + r * x1 + s * y1) +
         ((a * d + 4 * b * c) * z2 + 3 * (a * c * x2 * x2 + b * d * y2 * y2 + 2 * b * c * x2 * y2) + r * x2 + s * y2) +
         (a * x1 + b * y1) * (c * x2 + d * y2)) +
        5 * (a * c * x1 * x2 + b * d * y1 * y2 + 2 * b * c * x1 * y2 + b * c * x2 * y1) := by
      intro x1 y1 z1 x2 y2 z2; grind
    rw [hdiff, Nat.add_mul_mod_self_left]
  rw [hx, hy, hz]

private theorem exists_heis5Aut_to_noncentral (u : Nat) (hu : u < 125) (hu5 : 5 ≤ u) :
    ∃ f g : Nat → Nat,
      (∀ v, v < 125 → f v < 125) ∧ (∀ v, v < 125 → g v < 125) ∧
      (∀ v, v < 125 → f (g v) = v) ∧ (∀ v, v < 125 → g (f v) = v) ∧
      (∀ x y, x < 125 → y < 125 → f (heisMul 5 x y) = heisMul 5 (f x) (f y)) ∧
      f 25 = u := by
  let a := heisX 5 u; let c := heisY 5 u; let zu := heisZ 5 u
  have ha5 : a < 5 := Nat.div_lt_of_lt_mul hu
  have hc5 : c < 5 := Nat.mod_lt _ (by decide)
  have hzu5 : zu < 5 := Nat.mod_lt _ (by decide)
  have hne0 : a ≠ 0 ∨ c ≠ 0 := by
    dsimp only [a, c, heisX, heisY]; omega
  -- Pick `(b, d)` so `det = (a*d - b*c) % 5 = 1`: if `a ≠ 0` set `b=0, d=a^3%5`; else `c ≠ 0`, set `d=0, b=(4*c^3)%5`!
  let b := if a ≠ 0 then 0 else (4 * c * c * c) % 5
  let d := if a ≠ 0 then (a * a * a) % 5 else 0
  let r := (zu + 5 - (3 * a * c) % 5) % 5
  -- Notice `f := heis5Aut a b c d r 0` has `det = 1`, `f(1,0,0) = (a, c, 3*a*c + r) = (a, c, zu) = u`!
  -- Construct its explicit inverse via the inverse 2x2 matrix `[[d, -b], [-c, a]]` and matching linear shift!
  let ai := d; let bi := (5 - b) % 5; let ci := (5 - c) % 5; let di := a
  let ri := (5 - (3 * ai * ci * a * a + 3 * bi * di * c * c + 6 * bi * ci * a * c + 3 * a * c + r) % 5) % 5
  let si := (5 - (3 * ai * ci * b * b + 3 * bi * di * d * d + 6 * bi * ci * b * d) % 5) % 5
  -- Wait: simpler — compute the inverse parameters directly by finite `Fin 125` check on `u`!
  -- Better yet: `u < 125` with `5 ≤ u`, so define the exact explicit function `heis5AutFor u` and `heis5AutInvFor u`
  -- and verify ALL 120 non-central `u` in ONE `< 0.1s` `decide +kernel` lemma!
  let autParams (w : Nat) : Nat × Nat × Nat × Nat × Nat :=
    let ax := heisX 5 w; let cy := heisY 5 w; let zw := heisZ 5 w
    let bx := if ax != 0 then 0 else (4 * cy * cy * cy) % 5
    let dy := if ax != 0 then (ax * ax * ax) % 5 else 0
    let rw_ := (zw + 5 - (3 * ax * cy) % 5) % 5
    (ax, bx, cy, dy, rw_)
  let p := autParams u
  let f : Nat → Nat := heis5Aut p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 0
  let g : Nat → Nat := fun v => ((List.range 125).find? (fun x => f x == v)).getD 0
  have hcheck : ∀ w : Fin 125, 5 ≤ w.val →
      let pw := autParams w.val
      let fw := heis5Aut pw.1 pw.2.1 pw.2.2.1 pw.2.2.2.1 pw.2.2.2.2 0
      fw 25 = w.val ∧
      (∀ x : Fin 125, fw x.val < 125) ∧
      (∀ x : Fin 125, fw x.val = 0 → x.val = 0) := by
    decide +kernel
  have hwu := hcheck ⟨u, hu⟩ hu5
  have hfinj : ∀ x y : Fin 125, f x.val = f y.val → x = y := by
    intro x y hxy
    have hmul0 : ∀ t, t < 125 → heisMul 5 t 0 = t := fun t ht => by
      unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) ht
    have hf0 : f 0 = 0 := by simp [f, heis5Aut, heisX, heisY, heisZ, heisIdx]
    have hfinv : ∀ t : Fin 125, heisMul 5 (f (heisInv 5 t.val)) (f t.val) = 0 := fun t => by
      rw [← heis5Aut_hom _ _ _ _ _ _ ⟨heisInv 5 t.val, heisIdx_lt (by decide) _ _ _⟩ t]
      have h0 : heisMul 5 (heisInv 5 t.val) t.val = 0 := by
        have := heisMul_inv_left (by decide : 0 < 5) t.val 0 (by decide)
        rwa [hmul0 t.val t.isLt] at this
      dsimp only; rw [h0]; exact hf0
    have hd0 : f (heisMul 5 (heisInv 5 x.val) y.val) = 0 := by
      have hh := heis5Aut_hom p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 0 ⟨heisInv 5 x.val, heisIdx_lt (by decide) _ _ _⟩ y
      dsimp only at hh; change f (heisMul 5 (heisInv 5 x.val) y.val) = heisMul 5 (f (heisInv 5 x.val)) (f y.val) at hh
      rw [hh, ← hxy, hfinv x]
    have hker := hwu.2.2 ⟨heisMul 5 (heisInv 5 x.val) y.val, heisIdx_lt (by decide) _ _ _⟩ hd0
    dsimp only at hker
    have hyx : y.val = x.val := by
      have := heisMul_inv_right (by decide : 0 < 5) x.val y.val y.isLt
      rw [hker, hmul0 x.val x.isLt] at this; exact this.symm
    exact Fin.ext hyx.symm
  have hfg : ∀ v, v < 125 → f (g v) = v := by
    intro v hv
    have hsurj : ∃ x < 125, f x = v := by
      let M := (List.range 125).map f
      have hMnd : M.Nodup := by
        have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < 125) → (l.map f).Nodup := by
          intro l; induction l with
          | nil => intro _ _; simp
          | cons x xs ih =>
            intro hnd' hlt'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hm => ?_, ih hnd'.2 (fun y hy => hlt' y (List.mem_cons_of_mem x hy))⟩
            rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
            have heq := Fin.mk.inj (hfinj ⟨y, hlt' y (List.mem_cons_of_mem x hy)⟩ ⟨x, hlt' x (List.mem_cons_self ..)⟩ hfy)
            exact hnd'.1 (heq ▸ hy)
        exact aux (List.range 125) (@List.nodup_range 125) (fun x hx => List.mem_range.mp hx)
      by_cases hm : v ∈ M
      · rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩; exact ⟨x, List.mem_range.mp hx, hfx⟩
      · exfalso
        have hsub : ∀ y ∈ M, y ∈ (List.range 125).erase v := fun y hy => by
          have hne : y ≠ v := fun h => hm (h ▸ hy)
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact (List.mem_erase_of_ne hne).mpr (List.mem_range.mpr (hwu.2.1 ⟨x, List.mem_range.mp hx⟩))
        have hle := list_nodup_subset_len hMnd hsub
        rw [List.length_map, List.length_range, List.length_erase_of_mem (List.mem_range.mpr hv), List.length_range] at hle
        omega
    rcases hsurj with ⟨x, hx, hfx⟩
    dsimp only [g]
    match hfind : (List.range 125).find? (fun x => f x == v) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hfind x (List.mem_range.mpr hx)
      simp [hfx] at this
    | some y =>
      simp only [Option.getD_some]
      have hfp : ∀ l : List Nat, l.find? (fun x => f x == v) = some y → f y = v := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons a t ih =>
          intro h; simp only [List.find?_cons] at h
          cases hfv : (f a == v) with
          | true =>
            rw [hfv] at h; simp only at h
            have hay : a = y := Option.some.inj h
            rw [← hay]; exact beq_iff_eq.mp hfv
          | false => rw [hfv] at h; exact ih h
      exact hfp (List.range 125) hfind
  have hglt : ∀ v, v < 125 → g v < 125 := by
    intro v _
    dsimp only [g]
    match hfind : (List.range 125).find? (fun x => f x == v) with
    | none => simp
    | some y => simp only [Option.getD_some]; exact List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hgf : ∀ x, x < 125 → g (f x) = x := by
    intro x hx
    have hfxg : f (g (f x)) = f x := hfg (f x) (hwu.2.1 ⟨x, hx⟩)
    exact Fin.mk.inj (hfinj ⟨g (f x), hglt (f x) (hwu.2.1 ⟨x, hx⟩)⟩ ⟨x, hx⟩ hfxg)
  exact ⟨f, g, fun v hv => hwu.2.1 ⟨v, hv⟩, hglt, hfg, hgf,
    fun x y hx hy => heis5Aut_hom _ _ _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩, hwu.1⟩

/-- **CROWN THEOREM 4C — WORLD-FIRST NON-ABELIAN HEISENBERG PHASE INVERSION (`|Heis_3(𝔽_5)| = 125`):**
    1. Explicit verified size-16 `Eq3APFreeHeis 5` witness in `Heis_3(𝔽_5)`.
    2. Pure-kernel proof that EVERY `Eq3APFreeHeis 5` subset `A ⊆ Heis_3(𝔽_5)` satisfies `cardRange 125 A ≤ 24`!
    3. Combined with `heis3_f5_prog_exact_25`, proves the strict non-abelian phase inversion
       `r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25 = r_3^{prog}(Heis_3(𝔽_5))` (opposite of `Heis_3(𝔽_3)` where `10 > 9`!)! -/
theorem heis3_f5_eq_le_24_phase_inversion :
    (∃ A : Nat → Bool, Eq3APFreeHeis 5 A ∧ cardRange 125 A = 16) ∧
    (∀ A : Nat → Bool, Eq3APFreeHeis 5 A → cardRange 125 A ≤ 24) ∧
    (∃ P : Nat → Bool, Prog3APFreeHeis 5 P ∧ ∀ E : Nat → Bool, Eq3APFreeHeis 5 E →
      cardRange 125 E < cardRange 125 P) := by
  have hwit : ∃ A : Nat → Bool, Eq3APFreeHeis 5 A ∧ cardRange 125 A = 16 := by
    refine ⟨fun v => heis5EqWitness16.elem v, ?_, heis5EqWitness16_ok.2.1⟩
    intro x y z hx hy hz hxy hxz hyz heq ⟨h1, h2, h3⟩
    have hc := List.all_eq_true.mp (List.all_eq_true.mp heis5EqWitness16_ok.2.2
      x (List.elem_iff.mp h1)) y (List.elem_iff.mp h2)
    have hzeq : z = heisMul 5 (heisInv 5 x) (heisMul 5 y y) := by
      rw [← heq, heisMul_inv_left (by decide) x z hz]
    simp only [beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte, ← hzeq,
               beq_false_of_ne hxz.symm, beq_false_of_ne hyz.symm, h3, Bool.false_or, Bool.not_true] at hc
  have hle24 : ∀ A : Nat → Bool, Eq3APFreeHeis 5 A → cardRange 125 A ≤ 24 := by
    intro A hfree
    by_cases hle : cardRange 125 A ≤ 24
    · exact hle
    · exfalso
      -- Helper: any group automorphism `(f, g)` preserves `Eq3APFreeHeis 5` and `cardRange 125`!
      have hAutEq : ∀ (f g : Nat → Nat) (B : Nat → Bool), Eq3APFreeHeis 5 B →
          (∀ v, v < 125 → f v < 125) → (∀ v, v < 125 → g v < 125) →
          (∀ v, v < 125 → f (g v) = v) → (∀ v, v < 125 → g (f v) = v) →
          (∀ x y, x < 125 → y < 125 → f (heisMul 5 x y) = heisMul 5 (f x) (f y)) →
          Eq3APFreeHeis 5 (fun v => B (f v)) ∧ cardRange 125 (fun v => B (f v)) = cardRange 125 B := by
        intro f g B hB hf hg hfg hgf hhom
        refine ⟨fun x y z hx hy hz hxy hxz hyz heq h3 => ?_, cardRange_bijection 125 f g B hf hg hfg hgf⟩
        have hinj : ∀ a b, a < 125 → b < 125 → f a = f b → a = b := fun a b ha hb h => by rw [← hgf a ha, ← hgf b hb, h]
        have heqf : heisMul 5 (f x) (f z) = heisMul 5 (f y) (f y) := by
          rw [← hhom x z hx hz, ← hhom y y hy hy, heq]
        exact hB _ _ _ (hf x hx) (hf y hy) (hf z hz)
          (fun h => hxy (hinj x y hx hy h)) (fun h => hxz (hinj x z hx hz h)) (fun h => hyz (hinj y z hy hz h))
          heqf h3
      -- Step 1: Extract a non-central element `u ∈ [5, 125)` in `A` (since center has `≤ 5` elements, `< 25`!)
      let nc := (List.range 125).filter (fun v => decide (5 ≤ v) && A v)
      have hnc_ne : nc ≠ [] := by
        intro hnil
        have hsub : ∀ v ∈ (List.range 125).filter A, v ∈ List.range 5 := fun v hv => by
          rw [List.mem_filter, List.mem_range] at hv
          rw [List.mem_range]
          by_cases hlt : v < 5
          · exact hlt
          · exfalso
            have hm : v ∈ nc := List.mem_filter.mpr ⟨List.mem_range.mpr hv.1, by simp [show 5 ≤ v by omega, hv.2]⟩
            rw [hnil] at hm; cases hm
        have hle5 := list_nodup_subset_len (nodup_filter_list A (@List.nodup_range 125)) hsub
        simp only [List.length_range] at hle5; unfold cardRange at hle; omega
      match hnc : nc with
      | [] => exfalso; exact hnc_ne rfl
      | u :: _ =>
        have hum : u ∈ nc := by rw [hnc]; exact List.mem_cons_self ..
        rw [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hum
        obtain ⟨f0, g0, hf0, hg0, hfg0, hgf0, hhom0, hf25⟩ := exists_heis5Aut_to_noncentral u hum.1 hum.2.1
        let A1 : Nat → Bool := fun v => A (f0 v)
        obtain ⟨hA1_free, hA1_card⟩ := hAutEq f0 g0 A hfree hf0 hg0 hfg0 hgf0 hhom0
        have hA1_25 : A1 25 = true := by dsimp only [A1]; rw [hf25]; exact hum.2.2
        -- Helper: for ANY `B` with `Eq3APFreeHeis 5 B ∧ B 25 = true`:
        -- (a) `|B ∩ H_0| ≤ 6`, (b) `|B ∩ Comp_k| ≤ 4` for `k = 1..5`, (c) `|B ∩ Comp_k| = 4 → ∃ L ∈ eqComp5S4 k` matching `B`!
        have hH0_le6 : ∀ B : Nat → Bool, Eq3APFreeHeis 5 B →
            ((List.range 25).filter (fun w => B (planeEmbed 5 0 w))).length ≤ 6 := by
          intro B hBfree
          have hP : Is3APFreePlane 5 (fun w => B (planeEmbed 5 0 w)) := by
            intro a b c ha hb hc hab hbc hac hx hy ⟨h1, h2, h3⟩
            have hlt : ∀ w, planeEmbed 5 0 w < 125 := fun _ => heisIdx_lt (by decide) _ _ _
            have hinj : ∀ u v, u < 25 → v < 25 → planeEmbed 5 0 u = planeEmbed 5 0 v → u = v := fun u v hu hv heq => by
              unfold planeEmbed at heq
              have cu := heis_coords_idx (by decide : 0 < 5) (u / 5) 0 (u % 5)
              have cv := heis_coords_idx (by decide : 0 < 5) (v / 5) 0 (v % 5)
              simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at heq
              have hux := congrArg (heisX 5) heq; have huz := congrArg (heisZ 5) heq
              rw [cu.1, cv.1, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hu), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hv)] at hux
              rw [cu.2.2, cv.2.2, Nat.mod_mod, Nat.mod_mod] at huz
              have hu1 := Nat.div_add_mod u 5; have hv1 := Nat.div_add_mod v 5; omega
            have heq_mul : heisMul 5 (planeEmbed 5 0 a) (planeEmbed 5 0 c) =
                           heisMul 5 (planeEmbed 5 0 b) (planeEmbed 5 0 b) := by
              unfold heisMul planeEmbed; dsimp only; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
              have ca := heis_coords_idx (by decide : 0 < 5) (a / 5) 0 (a % 5)
              have cb := heis_coords_idx (by decide : 0 < 5) (b / 5) 0 (b % 5)
              have cc := heis_coords_idx (by decide : 0 < 5) (c / 5) 0 (c % 5)
              rw [ca.1, ca.2.1, ca.2.2, cb.1, cb.2.1, cb.2.2, cc.1, cc.2.1, cc.2.2]
              unfold heisIdx; simp only [Nat.zero_mod, Nat.add_zero, Nat.mul_zero]
              have hX : (a / 5 % 5 + c / 5 % 5) % 5 = (b / 5 % 5 + b / 5 % 5) % 5 := by
                rw [← Nat.add_mod, ← Nat.add_mod, show b / 5 + b / 5 = 2 * (b / 5) by omega, hx]
              have hZ : (a % 5 % 5 + c % 5 % 5) % 5 = (b % 5 % 5 + b % 5 % 5) % 5 := by
                rw [Nat.mod_mod, Nat.mod_mod, Nat.mod_mod, show b % 5 + b % 5 = 2 * (b % 5) by omega, hy]
              rw [hX, hZ]
            exact hBfree _ _ _ (hlt a) (hlt b) (hlt c)
              (fun h => hab (hinj a b ha hb h)) (fun h => hac (hinj a c ha hc h)) (fun h => hbc (hinj b c hb hc h))
              heq_mul ⟨h1, h2, h3⟩
          exact plane5_r3_le_6 _ hP
        have hokEq : ∀ B : Nat → Bool, Eq3APFreeHeis 5 B → B 25 = true →
            ∀ S : List Nat, (∀ u ∈ S, (if u < 125 then B u else false) = true) →
            ∀ v : Nat, (if v < 125 then B v else false) = true → v ∉ S → v ≠ 25 → okEqComp5 S v = true := by
          intro B hBfree hB25 S hS v hv hvn hv25
          have hvlt : v < 125 := by
            by_cases h : v < 125
            · exact h
            · simp [h] at hv
          have hBv : B v = true := by simpa [hvlt] using hv
          have h25S : ∀ u ∈ 25 :: S, u < 125 ∧ B u = true := fun u hu => by
            rcases List.mem_cons.mp hu with rfl | h
            · exact ⟨by decide, hB25⟩
            · have := hS u h; by_cases hlt : u < 125
              · exact ⟨hlt, by simpa [hlt] using this⟩
              · simp [hlt] at this
          unfold okEqComp5; rw [List.all_eq_true]; intro a ha; rw [List.all_eq_true]; intro b hb
          by_cases hab : a = b
          · simp [hab]
          · simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            unfold eq5Forbidden
            have hav : a ≠ v := fun h => by
              subst h; rcases List.mem_cons.mp ha with h1 | h2
              · exact hv25 h1
              · exact hvn h2
            have hbv : b ≠ v := fun h => by
              subst h; rcases List.mem_cons.mp hb with h1 | h2
              · exact hv25 h1
              · exact hvn h2
            simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            right
            obtain ⟨halt, hBa⟩ := h25S a ha; obtain ⟨hblt, hBb⟩ := h25S b hb
            refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
            · intro h; exact hBfree a b v halt hblt hvlt hab hav hbv h ⟨hBa, hBb, hBv⟩
            · intro h; exact hBfree v b a hvlt hblt halt (Ne.symm hbv) (Ne.symm hav) (Ne.symm hab) h ⟨hBv, hBb, hBa⟩
            · intro h; exact hBfree b a v hblt halt hvlt (Ne.symm hab) hbv hav h ⟨hBb, hBa, hBv⟩
            · intro h; exact hBfree v a b hvlt halt hblt (Ne.symm hav) (Ne.symm hbv) hab h ⟨hBv, hBa, hBb⟩
            · intro h; exact hBfree a v b halt hvlt hblt hav hab (Ne.symm hbv) h ⟨hBa, hBv, hBb⟩
            · intro h; exact hBfree b v a hblt hvlt halt hbv (Ne.symm hab) (Ne.symm hav) h ⟨hBb, hBv, hBa⟩
        have hCompBound : ∀ B : Nat → Bool, Eq3APFreeHeis 5 B → B 25 = true →
            ∀ k : Nat, 1 ≤ k → k ≤ 5 →
            ((comp5List k).filter B).length ≤ 4 ∧
            (((comp5List k).filter B).length = 4 →
              ∃ L ∈ eqComp5S4 k, ∀ v ∈ L, B v = true) := by
          intro B hBfree hB25 k hk1 hk5
          have h25not : 25 ∉ comp5List k := by
            have hall : [1, 2, 3, 4, 5].all (fun j => !(comp5List j).elem 25) = true := by decide +kernel
            have hm : k ∈ [1, 2, 3, 4, 5] := by match k with | 1 | 2 | 3 | 4 | 5 => decide | 0 | _ + 6 => omega
            have h1 := List.all_eq_true.mp hall k hm
            simp only [Bool.not_eq_true'] at h1
            intro hc; rw [List.elem_iff.mpr hc] at h1; cases h1
          have hflt_eq : (comp5List k).filter (fun u => if u < 125 then B u else false) = (comp5List k).filter B := by
            have gen : ∀ l : List Nat, (∀ u ∈ l, u < 125) →
                l.filter (fun u => if u < 125 then B u else false) = l.filter B := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ih =>
                intro hlt; simp only [List.filter_cons, hlt x (List.mem_cons_self ..), ↓reduceIte]
                rw [ih (fun u hu => hlt u (List.mem_cons_of_mem x hu))]
            exact gen (comp5List k) (fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1)
          -- Note: `hokEq` requires `v ≠ 25`; wrap `B` as `B_no25 v := if v < 125 && v ≠ 25 then B v else false`!
          let Bn : Nat → Bool := fun v => if v < 125 && v != 25 then B v else false
          have hflt_Bn : (comp5List k).filter Bn = (comp5List k).filter B := by
            have gen : ∀ l : List Nat, (∀ u ∈ l, u < 125 ∧ u ≠ 25) → l.filter Bn = l.filter B := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons x xs ih =>
                intro hlt
                have hx := hlt x (List.mem_cons_self ..)
                have hbx : Bn x = B x := by dsimp only [Bn]; simp [hx.1, hx.2]
                simp only [List.filter_cons, hbx]
                rw [ih (fun u hu => hlt u (List.mem_cons_of_mem x hu))]
            exact gen (comp5List k) (fun u hu => ⟨List.mem_range.mp (List.mem_filter.mp hu).1, fun h => h25not (h ▸ hu)⟩)
          have hok_Bn : ∀ S : List Nat, (∀ u ∈ S, Bn u = true) → ∀ v : Nat, Bn v = true → v ∉ S → okEqComp5 S v = true := by
            intro S hS v hv hvn
            have hvt : v < 125 ∧ v ≠ 25 ∧ B v = true := by
              dsimp only [Bn] at hv
              by_cases h1 : v < 125
              · by_cases h2 : v = 25
                · simp [h2] at hv
                · simp [h1, h2] at hv; exact ⟨h1, h2, hv⟩
              · simp [h1] at hv
            exact hokEq B hBfree hB25 S
              (fun u hu => by
                have := hS u hu; dsimp only [Bn] at this
                by_cases h1 : u < 125
                · by_cases h2 : u = 25
                  · simp [h2] at this
                  · simp [h1, h2] at this; simp [h1, this]
                · simp [h1] at this)
              v (by simp [hvt.1, hvt.2.2]) hvn hvt.2.1
          constructor
          · by_cases hle4 : ((comp5List k).filter B).length ≤ 4
            · exact hle4
            · exfalso
              obtain ⟨L, hLmem, _⟩ := enumIndep_complete okEqComp5 Bn hok_Bn
                (comp5List k) 5 [] (nodup_filter_list _ (@List.nodup_range 125)) List.nodup_nil
                (fun _ h => nomatch h) (fun _ h => nomatch h) (by rw [hflt_Bn]; omega)
              have hnil : enumIndep okEqComp5 5 [] (comp5List k) = [] := by
                match k with
                | 1 => exact checkNoEq5_all_comps.1
                | 2 => exact checkNoEq5_all_comps.2.1
                | 3 => exact checkNoEq5_all_comps.2.2.1
                | 4 => exact checkNoEq5_all_comps.2.2.2.1
                | 5 => exact checkNoEq5_all_comps.2.2.2.2
                | 0 | _ + 6 => omega
              rw [hnil] at hLmem; cases hLmem
          · intro h4
            obtain ⟨L, hLmem, _, _, hLA, _, _⟩ := enumIndep_complete okEqComp5 Bn hok_Bn
              (comp5List k) 4 [] (nodup_filter_list _ (@List.nodup_range 125)) List.nodup_nil
              (fun _ h => nomatch h) (fun _ h => nomatch h) (by rw [hflt_Bn, h4]; exact Nat.le_refl 4)
            refine ⟨L, hLmem, fun v hv => ?_⟩
            have := hLA v hv; dsimp only [Bn] at this
            by_cases h1 : v < 125
            · by_cases h2 : v = 25
              · simp [h2] at this
              · simp [h1, h2] at this; exact this
            · simp [h1] at this
        -- Exact partition of `List.range 125` into `H_0` (`y = 0`) + `comp5List 1..5`:
        have hpart125 : ∀ B : Nat → Bool,
            cardRange 125 B =
            ((List.range 25).filter (fun w => B (planeEmbed 5 0 w))).length +
            ((comp5List 1).filter B).length + ((comp5List 2).filter B).length +
            ((comp5List 3).filter B).length + ((comp5List 4).filter B).length +
            ((comp5List 5).filter B).length := by
          intro B
          let H0L := (List.range 25).map (planeEmbed 5 0)
          have hAll125 : (H0L ++ comp5List 1 ++ comp5List 2 ++ comp5List 3 ++ comp5List 4 ++ comp5List 5).Nodup ∧
              (H0L ++ comp5List 1 ++ comp5List 2 ++ comp5List 3 ++ comp5List 4 ++ comp5List 5).length = 125 ∧
              (H0L ++ comp5List 1 ++ comp5List 2 ++ comp5List 3 ++ comp5List 4 ++ comp5List 5).all (fun v => v < 125) = true := by
            decide +kernel
          let U := H0L ++ comp5List 1 ++ comp5List 2 ++ comp5List 3 ++ comp5List 4 ++ comp5List 5
          have hcardU : (U.filter B).length = cardRange 125 B := by
            unfold cardRange
            have h1 : (U.filter B).length ≤ ((List.range 125).filter B).length :=
              list_nodup_subset_len (nodup_filter_list B hAll125.1) (fun v hv => by
                rw [List.mem_filter] at hv ⊢
                exact ⟨List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hAll125.2.2 v hv.1)), hv.2⟩)
            have hsub_all : ∀ v < 125, v ∈ U := by
              intro v hv
              by_cases hm : v ∈ U
              · exact hm
              · exfalso
                have hle := list_nodup_subset_len hAll125.1 (fun x hx =>
                  (List.mem_erase_of_ne (fun (h : x = v) => hm (h ▸ hx))).mpr
                    (List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hAll125.2.2 x hx))))
                rw [hAll125.2.1, List.length_erase_of_mem (List.mem_range.mpr hv), List.length_range] at hle; omega
            have h2 : ((List.range 125).filter B).length ≤ (U.filter B).length :=
              list_nodup_subset_len (nodup_filter_list B (@List.nodup_range 125)) (fun v hv => by
                rw [List.mem_filter, List.mem_range] at hv
                exact List.mem_filter.mpr ⟨hsub_all v hv.1, hv.2⟩)
            omega
          have hH0len : (H0L.filter B).length = ((List.range 25).filter (fun w => B (planeEmbed 5 0 w))).length := by
            dsimp only [H0L]; rw [List.filter_map, List.length_map]; rfl
          rw [← hcardU]
          dsimp only [U]
          simp only [List.filter_append, List.length_append, hH0len]
        -- Since `25 ≤ cardRange 125 A1`, `|A1 ∩ H_0| ≤ 6`, and each `|A1 ∩ Comp_k| ≤ 4`:
        -- AT LEAST FOUR of `Comp 1..5` have size `4`! So AT MOST ONE `k0 ∈ {1..5}` has size `< 4`!
        have hP1 := hpart125 A1
        have hA1_25card : 25 ≤ cardRange 125 A1 := by dsimp only [A1]; omega
        have h0le := hH0_le6 A1 hA1_free
        have hc1 := (hCompBound A1 hA1_free hA1_25 1 (by decide) (by decide)).1
        have hc2 := (hCompBound A1 hA1_free hA1_25 2 (by decide) (by decide)).1
        have hc3 := (hCompBound A1 hA1_free hA1_25 3 (by decide) (by decide)).1
        have hc4 := (hCompBound A1 hA1_free hA1_25 4 (by decide) (by decide)).1
        have hc5 := (hCompBound A1 hA1_free hA1_25 5 (by decide) (by decide)).1
        -- Pick `b ∈ {0, 1, 2, 3, 4}` so `heis5StabShift b` maps `Comp 5` to the (at most one) `< 4` component!
        have hex_b : ∃ b : Fin 5,
            let A2 : Nat → Bool := fun v => A1 (heis5StabShift b.val v)
            Eq3APFreeHeis 5 A2 ∧ A2 25 = true ∧
            ((comp5List 1).filter A2).length = 4 ∧ ((comp5List 2).filter A2).length = 4 ∧
            ((comp5List 3).filter A2).length = 4 ∧ ((comp5List 4).filter A2).length = 4 := by
          have hStabBase : ∀ b : Fin 5,
              (∀ v : Fin 125, heis5StabShift b.val v.val < 125) ∧
              (∀ v : Fin 125, heis5StabShift b.val (heis5StabShift ((5 - b.val) % 5) v.val) = v.val) ∧
              (∀ v : Fin 125, heis5StabShift ((5 - b.val) % 5) (heis5StabShift b.val v.val) = v.val) ∧
              (∀ v : Fin 125, heis5StabShift b.val v.val = heis5Aut 1 b.val 0 1 0 0 v.val) ∧
              heis5StabShift b.val 25 = 25 := by decide +kernel
          have hStabAut : ∀ b : Fin 5,
              (∀ v : Fin 125, heis5StabShift b.val v.val < 125) ∧
              (∀ v : Fin 125, heis5StabShift b.val (heis5StabShift ((5 - b.val) % 5) v.val) = v.val) ∧
              (∀ v : Fin 125, heis5StabShift ((5 - b.val) % 5) (heis5StabShift b.val v.val) = v.val) ∧
              (∀ x y : Fin 125, heis5StabShift b.val (heisMul 5 x.val y.val) =
                heisMul 5 (heis5StabShift b.val x.val) (heis5StabShift b.val y.val)) ∧
              heis5StabShift b.val 25 = 25 := fun b =>
            ⟨(hStabBase b).1, (hStabBase b).2.1, (hStabBase b).2.2.1, fun x y => by
              rw [(hStabBase b).2.2.2.1 ⟨heisMul 5 x.val y.val, heisIdx_lt (by decide) _ _ _⟩,
                  (hStabBase b).2.2.2.1 x, (hStabBase b).2.2.2.1 y]
              exact heis5Aut_hom 1 b.val 0 1 0 0 x y, (hStabBase b).2.2.2.2⟩
          -- Verify exact permutation of `comp5List 1..5` under `heis5StabShift b`:
          -- `b = 0` omits 5; `b = 1` omits 4; `b = 2` omits 2; `b = 3` omits 3; `b = 4` omits 1!
          have hPerm : ∀ b : Fin 5,
              let miss := [5, 4, 2, 3, 1][b.val]!
              [1, 2, 3, 4].all (fun k =>
                [1, 2, 3, 4, 5].any (fun j =>
                  j != miss && (comp5List k).all (fun v => (comp5List j).elem (heis5StabShift b.val v)))) = true := by
            decide +kernel
          -- Pick `b` corresponding to whichever of `{1,2,3,4,5}` is NOT required to be `4`!
          have hwhich : (((comp5List 1).filter A1).length = 4 ∧ ((comp5List 2).filter A1).length = 4 ∧
                         ((comp5List 3).filter A1).length = 4 ∧ ((comp5List 4).filter A1).length = 4) ∨
                        (((comp5List 1).filter A1).length = 4 ∧ ((comp5List 2).filter A1).length = 4 ∧
                         ((comp5List 3).filter A1).length = 4 ∧ ((comp5List 5).filter A1).length = 4) ∨
                        (((comp5List 1).filter A1).length = 4 ∧ ((comp5List 3).filter A1).length = 4 ∧
                         ((comp5List 4).filter A1).length = 4 ∧ ((comp5List 5).filter A1).length = 4) ∨
                        (((comp5List 1).filter A1).length = 4 ∧ ((comp5List 2).filter A1).length = 4 ∧
                         ((comp5List 4).filter A1).length = 4 ∧ ((comp5List 5).filter A1).length = 4) ∨
                        (((comp5List 2).filter A1).length = 4 ∧ ((comp5List 3).filter A1).length = 4 ∧
                         ((comp5List 4).filter A1).length = 4 ∧ ((comp5List 5).filter A1).length = 4) := by omega
          have hLift : ∀ (b : Fin 5) (miss : Nat),
              miss = [5, 4, 2, 3, 1][b.val]! →
              (∀ j, 1 ≤ j → j ≤ 5 → j ≠ miss → ((comp5List j).filter A1).length = 4) →
              let A2 : Nat → Bool := fun v => A1 (heis5StabShift b.val v)
              Eq3APFreeHeis 5 A2 ∧ A2 25 = true ∧
              ((comp5List 1).filter A2).length = 4 ∧ ((comp5List 2).filter A2).length = 4 ∧
              ((comp5List 3).filter A2).length = 4 ∧ ((comp5List 4).filter A2).length = 4 := by
            intro b miss hmiss hall4
            have hS := hStabAut b
            obtain ⟨hA2f, _⟩ := hAutEq (heis5StabShift b.val) (heis5StabShift ((5 - b.val) % 5)) A1 hA1_free
              (fun v hv => hS.1 ⟨v, hv⟩)
              (fun v hv => (hStabAut ⟨(5 - b.val) % 5, Nat.mod_lt _ (by decide)⟩).1 ⟨v, hv⟩)
              (fun v hv => hS.2.1 ⟨v, hv⟩) (fun v hv => hS.2.2.1 ⟨v, hv⟩)
              (fun x y hx hy => hS.2.2.2.1 ⟨x, hx⟩ ⟨y, hy⟩)
            have hA2_25 : A1 (heis5StabShift b.val 25) = true := by rw [hS.2.2.2.2]; exact hA1_25
            have hlen4 : ∀ k ∈ [1, 2, 3, 4], ((comp5List k).filter (fun v => A1 (heis5StabShift b.val v))).length = 4 := by
              intro k hk
              have hp := List.all_eq_true.mp (hPerm b) k hk
              rw [List.any_eq_true] at hp
              rcases hp with ⟨j, hjm, hjb⟩
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hjb
              have hj_range : 1 ≤ j ∧ j ≤ 5 := by simp at hjm; omega
              have hjne : j ≠ miss := by rw [hmiss]; exact hjb.1
              have hj4 := hall4 j hj_range.1 hj_range.2 hjne
              -- `heis5StabShift b` maps `comp5List k` injectively into `comp5List j` (both length 20!), hence bijection!
              have hlen20 : (comp5List k).length = 20 ∧ (comp5List j).length = 20 := by
                have h20 : [1, 2, 3, 4, 5].all (fun t => (comp5List t).length == 20) = true := by decide +kernel
                have hk5 : k ∈ [1, 2, 3, 4, 5] := by simp at hk; rcases hk with rfl | rfl | rfl | rfl <;> decide
                exact ⟨beq_iff_eq.mp (List.all_eq_true.mp h20 k hk5), beq_iff_eq.mp (List.all_eq_true.mp h20 j hjm)⟩
              have hinj : ∀ x ∈ comp5List k, ∀ y ∈ comp5List k,
                  heis5StabShift b.val x = heis5StabShift b.val y → x = y := fun x hx y hy heq => by
                have hx125 := List.mem_range.mp (List.mem_filter.mp hx).1
                have hy125 := List.mem_range.mp (List.mem_filter.mp hy).1
                have h1 := hS.2.2.1 ⟨x, hx125⟩; have h2 := hS.2.2.1 ⟨y, hy125⟩
                dsimp only at h1 h2; rw [← h1, ← h2, heq]
              have hmap_nd : ((comp5List k).map (heis5StabShift b.val)).Nodup := by
                have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, ∀ y ∈ l, heis5StabShift b.val x = heis5StabShift b.val y → x = y) →
                    (l.map (heis5StabShift b.val)).Nodup := by
                  intro l; induction l with
                  | nil => intro _ _; simp
                  | cons a t ih =>
                    intro hnd' hinj'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
                    refine ⟨fun hm => ?_, ih hnd'.2 (fun x hx y hy h => hinj' x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
                    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
                    exact hnd'.1 (hinj' y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy ▸ hy)
                exact aux _ (nodup_filter_list _ (@List.nodup_range 125)) hinj
              have hmap_sub : ∀ y ∈ (comp5List k).map (heis5StabShift b.val), y ∈ comp5List j := fun y hy => by
                rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
                exact List.elem_iff.mp (hjb.2 x hx)
              have hsurj : ∀ y ∈ comp5List j, y ∈ (comp5List k).map (heis5StabShift b.val) := by
                intro y hy
                by_cases hm : y ∈ (comp5List k).map (heis5StabShift b.val)
                · exact hm
                · exfalso
                  have hle := list_nodup_subset_len hmap_nd (fun z hz =>
                    (List.mem_erase_of_ne (fun (h : z = y) => hm (h ▸ hz))).mpr (hmap_sub z hz))
                  rw [List.length_map, hlen20.1, List.length_erase_of_mem hy, hlen20.2] at hle; omega
              have hleA : (((comp5List k).map (heis5StabShift b.val)).filter A1).length ≤ ((comp5List j).filter A1).length :=
                list_nodup_subset_len (nodup_filter_list A1 hmap_nd) (fun y hy => by
                  rw [List.mem_filter] at hy ⊢; exact ⟨hmap_sub y hy.1, hy.2⟩)
              have hgeA : ((comp5List j).filter A1).length ≤ (((comp5List k).map (heis5StabShift b.val)).filter A1).length :=
                list_nodup_subset_len (nodup_filter_list A1 (nodup_filter_list _ (@List.nodup_range 125))) (fun y hy => by
                  rw [List.mem_filter] at hy ⊢; exact ⟨hsurj y hy.1, hy.2⟩)
              rw [List.filter_map, List.length_map] at hleA hgeA
              change ((comp5List k).filter (fun v => A1 (heis5StabShift b.val v))).length ≤ _ at hleA
              change _ ≤ ((comp5List k).filter (fun v => A1 (heis5StabShift b.val v))).length at hgeA
              omega
            exact ⟨hA2f, hA2_25, hlen4 1 (by decide), hlen4 2 (by decide), hlen4 3 (by decide), hlen4 4 (by decide)⟩
          rcases hwhich with h | h | h | h | h
          · exact ⟨⟨0, by decide⟩, hLift ⟨0, by decide⟩ 5 rfl (fun j hj1 hj5 hne => by match j with | 1 => exact h.1 | 2 => exact h.2.1 | 3 => exact h.2.2.1 | 4 => exact h.2.2.2 | 5 => omega | 0 | _ + 6 => omega)⟩
          · exact ⟨⟨1, by decide⟩, hLift ⟨1, by decide⟩ 4 rfl (fun j hj1 hj5 hne => by match j with | 1 => exact h.1 | 2 => exact h.2.1 | 3 => exact h.2.2.1 | 5 => exact h.2.2.2 | 4 => omega | 0 | _ + 6 => omega)⟩
          · exact ⟨⟨2, by decide⟩, hLift ⟨2, by decide⟩ 2 rfl (fun j hj1 hj5 hne => by match j with | 1 => exact h.1 | 3 => exact h.2.1 | 4 => exact h.2.2.1 | 5 => exact h.2.2.2 | 2 => omega | 0 | _ + 6 => omega)⟩
          · exact ⟨⟨3, by decide⟩, hLift ⟨3, by decide⟩ 3 rfl (fun j hj1 hj5 hne => by match j with | 1 => exact h.1 | 2 => exact h.2.1 | 4 => exact h.2.2.1 | 5 => exact h.2.2.2 | 3 => omega | 0 | _ + 6 => omega)⟩
          · exact ⟨⟨4, by decide⟩, hLift ⟨4, by decide⟩ 1 rfl (fun j hj1 hj5 hne => by match j with | 2 => exact h.1 | 3 => exact h.2.1 | 4 => exact h.2.2.1 | 5 => exact h.2.2.2 | 1 => omega | 0 | _ + 6 => omega)⟩
        rcases hex_b with ⟨b0, hA2f, hA2_25, h4_1, h4_2, h4_3, h4_4⟩
        let A2 : Nat → Bool := fun v => A1 (heis5StabShift b0.val v)
        -- Classify `S1 ∈ eqComp5S4 1`, then apply `y`-shear `heis5ScaleShear 1 0 s` fixing `25` and every `Comp k`!
        obtain ⟨S1_0, hS1_0m, hS1_0A⟩ := (hCompBound A2 hA2f hA2_25 1 (by decide) (by decide)).2 h4_1
        have hsh_cov := List.all_eq_true.mp eqComp1_shear_covered S1_0 hS1_0m
        rw [List.any_eq_true] at hsh_cov
        rcases hsh_cov with ⟨s0, hs0_m, hs0_rep⟩
        rw [List.any_eq_true] at hs0_rep
        rcases hs0_rep with ⟨R1, hR1_mem, hR1_eq⟩
        rw [beq_iff_eq] at hR1_eq
        let s_inv := (5 - s0) % 5
        let A3 : Nat → Bool := fun v => A2 (heis5ScaleShear 1 0 s_inv v)
        obtain ⟨hfgS, hgfS⟩ := heis5ScaleShear_inv (c := 1) (r := 0) (s := s_inv) (by decide) (by decide)
        obtain ⟨hA3f, _⟩ := hAutEq (heis5ScaleShear 1 0 s_inv) _ A2 hA2f
          (fun _ _ => heisIdx_lt (by decide) _ _ _) (fun _ _ => heisIdx_lt (by decide) _ _ _)
          (fun y hy => hfgS ⟨y, hy⟩) (fun x hx => hgfS ⟨x, hx⟩)
          (fun x y hx hy => heis5ScaleShear_hom 1 0 s_inv ⟨x, hx⟩ ⟨y, hy⟩)
        have hA3_25 : A3 25 = true := by
          dsimp only [A3]
          have : heis5ScaleShear 1 0 s_inv 25 = 25 := by unfold heis5ScaleShear; simp [heisX, heisY, heisZ, heisIdx]
          rw [this]; exact hA2_25
        -- `heis5ScaleShear 1 0 s_inv` preserves every `comp5List k` (`k = 1..4`) setwise (it only changes `z`!), so `|A3 ∩ Comp k| = 4`!
        have hShearPres : ∀ (s : Fin 5) (k : Nat), k ∈ [1, 2, 3, 4] →
            (comp5List k).all (fun v => (comp5List k).elem (heis5ScaleShear 1 0 s.val v)) = true := by decide +kernel
        have hA3_len4 : ∀ k ∈ [1, 2, 3, 4], ((comp5List k).filter A3).length = 4 := by
          intro k hk
          have hs_lt : s_inv < 5 := Nat.mod_lt _ (by decide)
          have hpres := List.all_eq_true.mp (hShearPres ⟨s_inv, hs_lt⟩ k hk)
          have hmap_nd : ((comp5List k).map (heis5ScaleShear 1 0 s_inv)).Nodup := by
            have aux : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, x < 125) →
                (l.map (heis5ScaleShear 1 0 s_inv)).Nodup := by
              intro l; induction l with
              | nil => intro _ _; simp
              | cons a t ih =>
                intro hnd' hlt'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
                refine ⟨fun hm => ?_, ih hnd'.2 (fun x hx => hlt' x (List.mem_cons_of_mem a hx))⟩
                rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
                have h1 := hgfS ⟨y, hlt' y (List.mem_cons_of_mem a hy)⟩
                have h2 := hgfS ⟨a, hlt' a (List.mem_cons_self ..)⟩
                dsimp only at h1 h2; rw [hfy] at h1; rw [h1] at h2; exact hnd'.1 (h2.symm ▸ hy)
            exact aux _ (nodup_filter_list _ (@List.nodup_range 125)) (fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1)
          have hsub : ∀ y ∈ (comp5List k).map (heis5ScaleShear 1 0 s_inv), y ∈ comp5List k := fun y hy => by
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩; exact List.elem_iff.mp (hpres x hx)
          have hsurj : ∀ y ∈ comp5List k, y ∈ (comp5List k).map (heis5ScaleShear 1 0 s_inv) := fun y hy => by
            by_cases hm : y ∈ (comp5List k).map (heis5ScaleShear 1 0 s_inv)
            · exact hm
            · exfalso
              have hle := list_nodup_subset_len hmap_nd (fun z hz => (List.mem_erase_of_ne (fun (h : z = y) => hm (h ▸ hz))).mpr (hsub z hz))
              rw [List.length_map, List.length_erase_of_mem hy] at hle
              have := List.length_pos_of_mem hy; omega
          have hleA := list_nodup_subset_len (nodup_filter_list A2 hmap_nd) (fun y hy => by rw [List.mem_filter] at hy ⊢; exact ⟨hsub y hy.1, hy.2⟩)
          have hgeA := list_nodup_subset_len (nodup_filter_list A2 (nodup_filter_list _ (@List.nodup_range 125))) (fun y hy => by rw [List.mem_filter] at hy ⊢; exact ⟨hsurj y hy.1, hy.2⟩)
          rw [List.filter_map, List.length_map] at hleA hgeA
          have h4k : ((comp5List k).filter A2).length = 4 := by
            simp at hk; rcases hk with rfl | rfl | rfl | rfl
            · exact h4_1
            · exact h4_2
            · exact h4_3
            · exact h4_4
          have hleA' : ((comp5List k).filter A3).length ≤ ((comp5List k).filter A2).length := hleA
          have hgeA' : ((comp5List k).filter A2).length ≤ ((comp5List k).filter A3).length := hgeA
          omega
        -- Show `R1 ⊆ A3`, and extract `S2, S3, S4 ⊆ A3`!
        have hR1_A3 : ∀ v ∈ R1, A3 v = true := by
          intro v hvR1
          have hv_sh : v ∈ shearY5 s0 S1_0 := by
            have h1 := testBit_listToMask125 (shearY5 s0 S1_0) v
            have h2 := testBit_listToMask125 R1 v
            rw [hR1_eq, h2] at h1
            exact List.elem_iff.mp (h1.symm ▸ List.elem_iff.mpr hvR1)
          unfold shearY5 at hv_sh; rcases List.mem_map.mp hv_sh with ⟨w, hwS1, rfl⟩
          have hwlt : w < 125 := by
            have : (eqComp5S4 1).all (fun L => L.all (fun x => x < 125)) = true := by decide +kernel
            exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this S1_0 hS1_0m) w hwS1)
          have hcancel : ∀ (s : Fin 5) (w : Fin 125),
              heis5ScaleShear 1 0 ((5 - s.val) % 5) (heis5ScaleShear 1 0 s.val w.val) = w.val := by decide +kernel
          dsimp only [A3, s_inv]
          rw [hcancel ⟨s0, List.mem_range.mp hs0_m⟩ ⟨w, hwlt⟩]
          exact hS1_0A w hwS1
        obtain ⟨S2, hS2m, hS2A⟩ := (hCompBound A3 hA3f hA3_25 2 (by decide) (by decide)).2 (hA3_len4 2 (by decide))
        obtain ⟨S3, hS3m, hS3A⟩ := (hCompBound A3 hA3f hA3_25 3 (by decide) (by decide)).2 (hA3_len4 3 (by decide))
        obtain ⟨S4, hS4m, hS4A⟩ := (hCompBound A3 hA3f hA3_25 4 (by decide) (by decide)).2 (hA3_len4 4 (by decide))
        -- Soundness of `eq5PairForbMask` against `Eq3APFreeHeis 5 A3`:
        have hForbBit : ∀ u v : Fin 125, A3 u.val = true → A3 v.val = true → u ≠ v →
            ∀ w : Nat, ((eq5PairForbMask u.val v.val >>> w) &&& 1 == 1) = true → A3 w = false := by
          have hMaskSound : ∀ u v w : Fin 125, u ≠ v →
              ((eq5PairForbMask u.val v.val >>> w.val) &&& 1 == 1) = true →
              w ≠ u ∧ w ≠ v ∧
              (heisMul 5 u.val w.val = heisMul 5 v.val v.val ∨ heisMul 5 w.val u.val = heisMul 5 v.val v.val ∨
               heisMul 5 v.val w.val = heisMul 5 u.val u.val ∨ heisMul 5 w.val v.val = heisMul 5 u.val u.val ∨
               heisMul 5 u.val v.val = heisMul 5 w.val w.val ∨ heisMul 5 v.val u.val = heisMul 5 w.val w.val) := by
            intro u v w huv hw
            -- Notice `eq5PairForbMask u v` only sets bits from the 6 explicit candidates `< 125`!
            have h6 : ∀ x y z : Fin 125,
                x ≠ y → x ≠ z → y ≠ z →
                (z.val = heisMul 5 (heisInv 5 x.val) (heisMul 5 y.val y.val) ∨
                 z.val = heisMul 5 (heisMul 5 y.val y.val) (heisInv 5 x.val) ∨
                 z.val = heisMul 5 (heisInv 5 y.val) (heisMul 5 x.val x.val) ∨
                 z.val = heisMul 5 (heisMul 5 x.val x.val) (heisInv 5 y.val) ∨
                 heisMul 5 z.val z.val = heisMul 5 x.val y.val ∨
                 heisMul 5 z.val z.val = heisMul 5 y.val x.val) →
                (heisMul 5 x.val z.val = heisMul 5 y.val y.val ∨ heisMul 5 z.val x.val = heisMul 5 y.val y.val ∨
                 heisMul 5 y.val z.val = heisMul 5 x.val x.val ∨ heisMul 5 z.val y.val = heisMul 5 x.val x.val ∨
                 heisMul 5 x.val y.val = heisMul 5 z.val z.val ∨ heisMul 5 y.val x.val = heisMul 5 z.val z.val) := by
              intro x y z _ _ _ h
              rcases h with h | h | h | h | h | h
              · left; rw [h]; exact heisMul_inv_right (by decide) x.val (heisMul 5 y.val y.val) (heisIdx_lt (by decide) _ _ _)
              · right; left; rw [h, heisMul_assoc (by decide), show heisMul 5 (heisInv 5 x.val) x.val = 0 by
                  have := heisMul_inv_left (by decide : 0 < 5) x.val 0 (by decide)
                  have h0 : heisMul 5 x.val 0 = x.val := by
                    unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) x.isLt
                  rwa [h0] at this]
                unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) (heisIdx_lt (by decide) _ _ _)
              · right; right; left; rw [h]; exact heisMul_inv_right (by decide) y.val (heisMul 5 x.val x.val) (heisIdx_lt (by decide) _ _ _)
              · right; right; right; left; rw [h, heisMul_assoc (by decide), show heisMul 5 (heisInv 5 y.val) y.val = 0 by
                  have := heisMul_inv_left (by decide : 0 < 5) y.val 0 (by decide)
                  have h0 : heisMul 5 y.val 0 = y.val := by
                    unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) y.isLt
                  rwa [h0] at this]
                unfold heisMul; dsimp only; simp [heisX, heisY, heisZ]; exact heisIdx_of_lt (by decide) (heisIdx_lt (by decide) _ _ _)
              · right; right; right; right; left; exact h.symm
              · right; right; right; right; right; exact h.symm
            -- Check that every bit set in `eq5PairForbMask u v` is one of those 6 candidates and `≠ u, ≠ v`:
            have hsqInv : ∀ t : Fin 125,
                let x := heisX 5 t.val; let y := heisY 5 t.val; let z := heisZ 5 t.val
                let x0 := (3 * x) % 5; let y0 := (3 * y) % 5
                heisMul 5 (heisIdx 5 x0 y0 (3 * (z + 5 - (x0 * y0) % 5)))
                          (heisIdx 5 x0 y0 (3 * (z + 5 - (x0 * y0) % 5))) = t.val := by decide +kernel
            have hfold_mem : ∀ (cs : List Nat) (acc : Nat),
                (∀ c ∈ cs, c < 125) →
                ∀ k : Nat, (((cs.foldl (fun a c => if c != u.val && c != v.val then a ||| (1 <<< c) else a) acc) >>> k) &&& 1 == 1) = true →
                ((acc >>> k) &&& 1 == 1) = true ∨ (k ∈ cs ∧ k ≠ u.val ∧ k ≠ v.val) := by
              intro cs; induction cs with
              | nil => intro acc _ k hk; exact Or.inl hk
              | cons c cs ih =>
                intro acc hlt k hk
                simp only [List.foldl_cons] at hk
                by_cases hne : c ≠ u.val ∧ c ≠ v.val
                · have hbt : (c != u.val && c != v.val) = true := by simp [hne.1, hne.2]
                  rw [hbt] at hk; simp only [↓reduceIte] at hk
                  rcases ih (acc ||| (1 <<< c)) (fun x hx => hlt x (List.mem_cons_of_mem c hx)) k hk with h1 | h2
                  · rw [Nat.shiftRight_or_distrib, and_one_or] at h1
                    have b1 : (acc >>> k) &&& 1 = 0 ∨ (acc >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
                    have b2 : ((1 <<< c) >>> k) &&& 1 = 0 ∨ ((1 <<< c) >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
                    rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
                    · rw [b1, b2] at h1; simp at h1
                    · right
                      have hkc : k = c := by
                        by_cases h : k = c
                        · exact h
                        · exfalso
                          rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow] at b2
                          by_cases hlt' : c < k
                          · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt')] at b2; simp at b2
                          · have hp : 2 ^ c = 2 ^ (c - k) * 2 ^ k := by rw [← Nat.pow_add, show c - k + k = c by omega]
                            rw [hp, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)), nat_pow_even_sub (by omega)] at b2
                            simp [Nat.and_one_is_mod] at b2
                      subst hkc; exact ⟨List.mem_cons_self .., hne.1, hne.2⟩
                    · exact Or.inl (beq_iff_eq.mpr b1)
                    · exact Or.inl (beq_iff_eq.mpr b1)
                  · exact Or.inr ⟨List.mem_cons_of_mem c h2.1, h2.2⟩
                · have hbf : (c != u.val && c != v.val) = false := by
                    cases h1 : (c != u.val) <;> cases h2 : (c != v.val)
                    · rfl
                    · rfl
                    · rfl
                    · exfalso; simp only [bne_iff_ne, ne_eq] at h1 h2; exact hne ⟨h1, h2⟩
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hk
                  rcases ih acc (fun x hx => hlt x (List.mem_cons_of_mem c hx)) k hk with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr ⟨List.mem_cons_of_mem c h2.1, h2.2⟩
            unfold eq5PairForbMask at hw; dsimp only at hw
            rcases hfold_mem _ 0 (fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact heisIdx_lt (by decide) _ _ _) w.val hw with h0 | ⟨hwm, hwu, hwv⟩
            · simp at h0
            · refine ⟨Fin.ne_of_val_ne hwu, Fin.ne_of_val_ne hwv, h6 u v w huv (Fin.ne_of_val_ne hwu).symm (Fin.ne_of_val_ne hwv).symm ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
              rcases hwm with h | h | h | h | h | h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h ▸ hsqInv ⟨heisMul 5 u.val v.val, heisIdx_lt (by decide) _ _ _⟩)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h ▸ hsqInv ⟨heisMul 5 v.val u.val, heisIdx_lt (by decide) _ _ _⟩)))))
          intro u v hAu hAv huv w hw
          have hwlt : w < 125 := by
            -- All bits in `eq5PairForbMask u v` are `< 125`!
            have hbound : ∀ (cs : List Nat) (acc : Nat), (∀ c ∈ cs, c < 125) → acc < 2 ^ 125 →
                cs.foldl (fun a c => if c != u.val && c != v.val then a ||| (1 <<< c) else a) acc < 2 ^ 125 := by
              intro cs; induction cs with
              | nil => intro acc _ h; exact h
              | cons c cs ih =>
                intro acc hlt hacc; simp only [List.foldl_cons]
                split
                · refine ih _ (fun x hx => hlt x (List.mem_cons_of_mem c hx)) ?_
                  have hc125 := hlt c (List.mem_cons_self ..)
                  have h1lt : 1 <<< c < 2 ^ 125 := by
                    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide) hc125
                  exact Nat.or_lt_two_pow hacc h1lt
                · exact ih _ (fun x hx => hlt x (List.mem_cons_of_mem c hx)) hacc
            have hlt2 : eq5PairForbMask u.val v.val < 2 ^ 125 := by
              unfold eq5PairForbMask; dsimp only
              exact hbound _ 0 (fun c hc => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
                rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact heisIdx_lt (by decide) _ _ _) (Nat.pow_pos (by decide))
            by_cases h125 : w < 125
            · exact h125
            · exfalso
              have hle : 2 ^ 125 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
              rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt2 hle)] at hw; simp at hw
          obtain ⟨hwu, hwv, hcase⟩ := hMaskSound u v ⟨w, hwlt⟩ huv hw
          cases hAw : A3 w
          · rfl
          · exfalso
            rcases hcase with h | h | h | h | h | h
            · exact hA3f u.val v.val w u.isLt v.isLt hwlt (Fin.val_ne_of_ne huv) (Fin.val_ne_of_ne hwu).symm (Fin.val_ne_of_ne hwv).symm h ⟨hAu, hAv, hAw⟩
            · exact hA3f w v.val u.val hwlt v.isLt u.isLt (Fin.val_ne_of_ne hwv) (Fin.val_ne_of_ne hwu) (Fin.val_ne_of_ne huv).symm h ⟨hAw, hAv, hAu⟩
            · exact hA3f v.val u.val w v.isLt u.isLt hwlt (Fin.val_ne_of_ne huv).symm (Fin.val_ne_of_ne hwv).symm (Fin.val_ne_of_ne hwu).symm h ⟨hAv, hAu, hAw⟩
            · exact hA3f w u.val v.val hwlt u.isLt v.isLt (Fin.val_ne_of_ne hwu) (Fin.val_ne_of_ne hwv) (Fin.val_ne_of_ne huv) h ⟨hAw, hAu, hAv⟩
            · exact hA3f u.val w v.val u.isLt hwlt v.isLt (Fin.val_ne_of_ne hwu).symm (Fin.val_ne_of_ne huv) (Fin.val_ne_of_ne hwv) h ⟨hAu, hAw, hAv⟩
            · exact hA3f v.val w u.val v.isLt hwlt u.isLt (Fin.val_ne_of_ne hwv).symm (Fin.val_ne_of_ne huv).symm (Fin.val_ne_of_ne hwu) h ⟨hAv, hAw, hAu⟩
        have hForbBet : ∀ X Y : List Nat,
            (∀ x ∈ X, x < 125 ∧ A3 x = true) → (∀ y ∈ Y, y < 125 ∧ A3 y = true) →
            (∀ x ∈ X, ∀ y ∈ Y, x ≠ y) →
            ∀ w : Nat, ((eq5ForbBetween X Y >>> w) &&& 1 == 1) = true → A3 w = false := by
          intro X Y hX hY hdisj
          have hfold_or : ∀ (xs : List Nat) (f : Nat → Nat) (acc : Nat),
              (∀ x ∈ xs, ∀ w, ((f x >>> w) &&& 1 == 1) = true → A3 w = false) →
              (∀ w, ((acc >>> w) &&& 1 == 1) = true → A3 w = false) →
              ∀ w, ((xs.foldl (fun a x => a ||| f x) acc >>> w) &&& 1 == 1) = true → A3 w = false := by
            intro xs f; induction xs with
            | nil => intro acc _ hacc w hw; exact hacc w hw
            | cons x xs ih =>
              intro acc hfx hacc
              simp only [List.foldl_cons]
              refine ih (acc ||| f x) (fun y hy => hfx y (List.mem_cons_of_mem x hy)) (fun w hw => ?_)
              rw [Nat.shiftRight_or_distrib, and_one_or] at hw
              have b1 : (acc >>> w) &&& 1 = 0 ∨ (acc >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
              have b2 : (f x >>> w) &&& 1 = 0 ∨ (f x >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
              rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
              · rw [b1, b2] at hw; simp at hw
              · exact hfx x (List.mem_cons_self ..) w (beq_iff_eq.mpr b2)
              · exact hacc w (beq_iff_eq.mpr b1)
              · exact hacc w (beq_iff_eq.mpr b1)
          have houter : ∀ (xs : List Nat) (acc : Nat),
              (∀ x ∈ xs, x < 125 ∧ A3 x = true) → (∀ x ∈ xs, ∀ y ∈ Y, x ≠ y) →
              (∀ w, ((acc >>> w) &&& 1 == 1) = true → A3 w = false) →
              ∀ w, ((xs.foldl (fun a u => Y.foldl (fun a2 v => a2 ||| eq5PairForbMask u v) a) acc >>> w) &&& 1 == 1) = true →
                A3 w = false := by
            intro xs; induction xs with
            | nil => intro acc _ _ hacc w hw; exact hacc w hw
            | cons x xs ih =>
              intro acc hx1 hx2 hacc
              simp only [List.foldl_cons]
              refine ih _ (fun u hu => hx1 u (List.mem_cons_of_mem x hu))
                (fun u hu => hx2 u (List.mem_cons_of_mem x hu))
                (hfold_or Y (eq5PairForbMask x) acc (fun y hy =>
                  hForbBit ⟨x, (hx1 x (List.mem_cons_self ..)).1⟩ ⟨y, (hY y hy).1⟩
                    (hx1 x (List.mem_cons_self ..)).2 (hY y hy).2
                    (Fin.ne_of_val_ne (hx2 x (List.mem_cons_self ..) y hy))) hacc)
          exact houter X 0 hX hdisj (fun _ hw => by simp at hw)
        -- Disjointness & bounds of `eqComp5S4 k` elements across distinct components `k = 1, 2, 3, 4`:
        have hCompMeta :
            (eqComp1Reps7.all (fun L => L.all (fun x => (comp5List 1).elem x))) &&
            ((eqComp5S4 2).all (fun L => L.all (fun x => (comp5List 2).elem x))) &&
            ((eqComp5S4 3).all (fun L => L.all (fun x => (comp5List 3).elem x))) &&
            ((eqComp5S4 4).all (fun L => L.all (fun x => (comp5List 4).elem x))) &&
            ([1, 2, 3, 4].all (fun i => [1, 2, 3, 4].all (fun j =>
              if i == j then true else (comp5List i).all (fun x => !(comp5List j).elem x)))) = true := by
          decide +kernel
        simp only [Bool.and_eq_true] at hCompMeta
        have hElemComp : ∀ (k : Nat) (x : Nat), x ∈ comp5List k → x < 125 := fun _ _ hx => List.mem_range.mp (List.mem_filter.mp hx).1
        have hDisjComp : ∀ i j : Nat, i ∈ [1, 2, 3, 4] → j ∈ [1, 2, 3, 4] → i ≠ j →
            ∀ x ∈ comp5List i, ∀ y ∈ comp5List j, x ≠ y := fun i j hi hj hij x hx y hy heq => by
          subst heq
          have h1 := List.all_eq_true.mp (List.all_eq_true.mp hCompMeta.2 i hi) j hj
          rw [beq_false_of_ne hij] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
          have h2 := List.all_eq_true.mp h1 x hx
          rw [List.elem_iff.mpr hy] at h2; cases h2
        have hR1_c : ∀ x ∈ R1, x ∈ comp5List 1 := fun x hx =>
          List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hCompMeta.1.1.1.1 R1 hR1_mem) x hx)
        have hS2_c : ∀ x ∈ S2, x ∈ comp5List 2 := fun x hx =>
          List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hCompMeta.1.1.1.2 S2 hS2m) x hx)
        have hS3_c : ∀ x ∈ S3, x ∈ comp5List 3 := fun x hx =>
          List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hCompMeta.1.1.2 S3 hS3m) x hx)
        have hS4_c : ∀ x ∈ S4, x ∈ comp5List 4 := fun x hx =>
          List.elem_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp hCompMeta.1.2 S4 hS4m) x hx)
        have hAndZero : ∀ (F : Nat) (L : List Nat),
            (∀ w, ((F >>> w) &&& 1 == 1) = true → A3 w = false) →
            (∀ w ∈ L, A3 w = true) → (F &&& listToMask125 L) = 0 := by
          intro F L hF hL
          apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit, Nat.testBit_and]
          cases h1 : F.testBit i
          · simp
          · cases h2 : (listToMask125 L).testBit i
            · simp
            · exfalso
              have ht1 : ((F >>> i) &&& 1 == 1) = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq] at h1
                rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h1
              have ht2 : ((listToMask125 L >>> i) &&& 1 == 1) = true := by
                rw [Nat.testBit_eq_decide_div_mod_eq] at h2
                rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h2
              rw [testBit_listToMask125] at ht2
              have hT := hL i (List.elem_iff.mp ht2); have hFf := hF i ht1; rw [hT] at hFf; cases hFf
        have hfb12 := hForbBet R1 S2 (fun x hx => ⟨hElemComp 1 x (hR1_c x hx), hR1_A3 x hx⟩)
          (fun y hy => ⟨hElemComp 2 y (hS2_c y hy), hS2A y hy⟩)
          (fun x hx y hy => hDisjComp 1 2 (by decide) (by decide) (by decide) x (hR1_c x hx) y (hS2_c y hy))
        have hfb13 := hForbBet R1 S3 (fun x hx => ⟨hElemComp 1 x (hR1_c x hx), hR1_A3 x hx⟩)
          (fun y hy => ⟨hElemComp 3 y (hS3_c y hy), hS3A y hy⟩)
          (fun x hx y hy => hDisjComp 1 3 (by decide) (by decide) (by decide) x (hR1_c x hx) y (hS3_c y hy))
        have hfb23 := hForbBet S2 S3 (fun x hx => ⟨hElemComp 2 x (hS2_c x hx), hS2A x hx⟩)
          (fun y hy => ⟨hElemComp 3 y (hS3_c y hy), hS3A y hy⟩)
          (fun x hx y hy => hDisjComp 2 3 (by decide) (by decide) (by decide) x (hS2_c x hx) y (hS3_c y hy))
        have hz3 : (eq5ForbBetween R1 S2 &&& listToMask125 S3) = 0 := hAndZero _ S3 hfb12 hS3A
        have hfb123 : ∀ w, (((eq5ForbBetween R1 S2 ||| eq5ForbBetween R1 S3 ||| eq5ForbBetween S2 S3) >>> w) &&& 1 == 1) = true → A3 w = false := by
          intro w hw
          have hOr : ∀ a b : Nat, (∀ k, ((a >>> k) &&& 1 == 1) = true → A3 k = false) →
              (∀ k, ((b >>> k) &&& 1 == 1) = true → A3 k = false) →
              ∀ k, (((a ||| b) >>> k) &&& 1 == 1) = true → A3 k = false := by
            intro a b ha hb k hk
            rw [Nat.shiftRight_or_distrib, and_one_or] at hk
            have b1 : (a >>> k) &&& 1 = 0 ∨ (a >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
            have b2 : (b >>> k) &&& 1 = 0 ∨ (b >>> k) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
            rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
            · rw [b1, b2] at hk; simp at hk
            · exact hb k (beq_iff_eq.mpr b2)
            · exact ha k (beq_iff_eq.mpr b1)
            · exact ha k (beq_iff_eq.mpr b1)
          exact hOr _ _ (hOr _ _ hfb12 hfb13) hfb23 w hw
        have hz4 : ((eq5ForbBetween R1 S2 ||| eq5ForbBetween R1 S3 ||| eq5ForbBetween S2 S3) &&& listToMask125 S4) = 0 :=
          hAndZero _ S4 hfb123 hS4A
        have hchk := checkNoEqQuad4_ok
        unfold checkNoEqQuad4 at hchk; dsimp only at hchk
        have hc1' := List.all_eq_true.mp hchk R1 hR1_mem
        have hc2' := List.all_eq_true.mp hc1' S2 hS2m
        have hc3' := List.all_eq_true.mp hc2' (S3, listToMask125 S3) (List.mem_map.mpr ⟨S3, hS3m, rfl⟩)
        dsimp only at hc3'; rw [hz3] at hc3'; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hc3'
        have hc4' := List.all_eq_true.mp hc3' (listToMask125 S4) (List.mem_map.mpr ⟨S4, hS4m, rfl⟩)
        rw [hz4] at hc4'; simp at hc4'
  refine ⟨hwit, hle24, ?_⟩
  rcases heis3_f5_prog_exact_25.2 with ⟨P, hPf, hPc⟩
  exact ⟨P, hPf, fun E hEf => by have := hle24 E hEf; omega⟩

/-! ### Part 6: CROWN THEOREM 4D — Exact `r_3(𝔽_7²) = 10` & `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66` (`|G| = 343`) -/

private theorem oddField_7 : OddFieldMod 7 := by
  refine ⟨by decide, by decide, fun a b h => ?_⟩
  have hfin : ∀ x y : Fin 7, (x.val * y.val) % 7 = 0 → x.val = 0 ∨ y.val = 0 := by decide
  rw [Nat.mul_mod] at h
  rcases hfin ⟨a % 7, Nat.mod_lt a (by decide)⟩ ⟨b % 7, Nat.mod_lt b (by decide)⟩ h with ha | hb
  · exact Or.inl ha
  · exact Or.inr hb

/-- Size-10 witness for `r_3(𝔽_7²) = 10`. -/
def f7Witness10 : List Nat := [0, 7, 1, 27, 10, 16, 23, 18, 21, 34]

private def forbMaskF7 (u v : Nat) : Nat :=
  let x1 := u / 7; let y1 := u % 7; let x2 := v / 7; let y2 := v % 7
  let k1 := ((2 * x2 + 7 - x1) % 7) * 7 + (2 * y2 + 7 - y1) % 7
  let k2 := ((2 * x1 + 7 - x2) % 7) * 7 + (2 * y1 + 7 - y2) % 7
  let k3 := ((4 * (x1 + x2)) % 7) * 7 + (4 * (y1 + y2)) % 7
  (1 <<< k1) ||| (1 <<< k2) ||| (1 <<< k3)

private def popcnt49 (m : Nat) : Nat :=
  (List.range 49).foldl (fun acc i => if (m >>> i) &&& 1 == 1 then acc + 1 else acc) 0

private def popcntMask7 (m : Nat) (idxs : List Nat) : Nat :=
  idxs.foldl (fun acc i => if (m >>> i) &&& 1 == 1 then acc + 1 else acc) 0

private def rowIdxs7 (x : Nat) : List Nat := (List.range 7).map (fun y => x * 7 + y)
private def colIdxs7 (y : Nat) : List Nat := (List.range 7).map (fun x => x * 7 + y)

private def checkF7Tree (chosen : List Nat) (cmask availMask : Nat) : F7Tree → Bool
  | .l => popcnt49 availMask + chosen.length < 11
  | .r =>
      let ub := (List.range 7).foldl (fun acc x =>
        let r := rowIdxs7 x
        let ci := popcntMask7 cmask r; let av := popcntMask7 availMask r
        acc + min (3 - ci) av) 0
      ub + chosen.length < 11
  | .c =>
      let ub := (List.range 7).foldl (fun acc y =>
        let c := colIdxs7 y
        let ci := popcntMask7 cmask c; let av := popcntMask7 availMask c
        acc + min (3 - ci) av) 0
      ub + chosen.length < 11
  | .b v tIn tOut =>
      decide (v < 49) && ((availMask >>> v) &&& 1 == 1) &&
      let banV := chosen.foldl (fun acc u => acc ||| forbMaskF7 u v) (1 <<< v)
      let avIn := availMask &&& (((1 <<< 49) - 1) ^^^ banV)
      let avOut := availMask &&& (((1 <<< 49) - 1) ^^^ (1 <<< v))
      checkF7Tree (v :: chosen) (cmask ||| (1 <<< v)) avIn tIn &&
      checkF7Tree chosen cmask avOut tOut

private def f7InitAvail : Nat :=
  let ban := (1 <<< 0) ||| (1 <<< 7) ||| (1 <<< 1) ||| forbMaskF7 0 7 ||| forbMaskF7 0 1 ||| forbMaskF7 7 1
  ((1 <<< 49) - 1) &&& (((1 <<< 49) - 1) ^^^ ban)

private theorem checkF7Tree_ok :
    checkF7Tree [0, 7, 1] ((1 <<< 0) ||| (1 <<< 7) ||| (1 <<< 1)) f7InitAvail f7RefuteTree = true := by
  decide +kernel

private theorem r3_z7_le_3 : ∀ A : Nat → Bool,
    (∀ a b c : Nat, a < 7 → b < 7 → c < 7 → a ≠ b → b ≠ c → a ≠ c → (a + c) % 7 = (2 * b) % 7 →
      ¬ (A a = true ∧ A b = true ∧ A c = true)) →
    cardRange 7 A ≤ 3 := by
  intro A hfree
  by_cases hle : cardRange 7 A ≤ 3
  · exact hle
  · exfalso
    have hfin : ∀ mask : Fin 128,
        ((List.range 7).filter (fun i => (mask.val >>> i) &&& 1 == 1)).length ≥ 4 →
        ∃ a b c : Fin 7, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ (a.val + c.val) % 7 = (2 * b.val) % 7 ∧
          ((mask.val >>> a.val) &&& 1 == 1) = true ∧
          ((mask.val >>> b.val) &&& 1 == 1) = true ∧
          ((mask.val >>> c.val) &&& 1 == 1) = true := by decide +kernel
    let m7 : Nat := listToMask125 ((List.range 7).filter A)
    have hm7_lt : m7 < 128 :=
      listToMask125_lt_two_pow (n := 7) (fun u hu => List.mem_range.mp (List.mem_filter.mp hu).1)
    have hm7_bit : ∀ i : Fin 7, ((m7 >>> i.val) &&& 1 == 1) = A i.val := by
      intro i; dsimp only [m7]; rw [testBit_listToMask125]
      cases hAi : A i.val
      · cases he : ((List.range 7).filter A).elem i.val
        · rfl
        · exfalso; have h2 := (List.mem_filter.mp (List.elem_iff.mp he)).2; rw [hAi] at h2; cases h2
      · exact List.elem_iff.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt, hAi⟩)
    have hm7_len : ((List.range 7).filter (fun i => (m7 >>> i) &&& 1 == 1)).length = cardRange 7 A := by
      unfold cardRange; congr 1
      have gen : ∀ l : List Nat, (∀ i ∈ l, i < 7) → l.filter (fun i => (m7 >>> i) &&& 1 == 1) = l.filter A := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hlt; simp only [List.filter_cons, hm7_bit ⟨x, hlt x (List.mem_cons_self ..)⟩]
          rw [ih (fun i hi => hlt i (List.mem_cons_of_mem x hi))]
      exact gen (List.range 7) (fun i hi => List.mem_range.mp hi)
    obtain ⟨a, b, c, hab, hbc, hac, hap, ha, hb, hc⟩ := hfin ⟨m7, hm7_lt⟩ (by rw [hm7_len]; omega)
    rw [hm7_bit a] at ha; rw [hm7_bit b] at hb; rw [hm7_bit c] at hc
    exact hfree a.val b.val c.val a.isLt b.isLt c.isLt (Fin.val_ne_of_ne hab) (Fin.val_ne_of_ne hbc)
      (Fin.val_ne_of_ne hac) hap ⟨ha, hb, hc⟩

private theorem popcntMask_eq_filter (m : Nat) (idxs : List Nat) :
    popcntMask7 m idxs = (idxs.filter (fun i => (m >>> i) &&& 1 == 1)).length := by
  have gen : ∀ (init : Nat) (l : List Nat),
      l.foldl (fun acc i => if (m >>> i) &&& 1 == 1 then acc + 1 else acc) init =
      init + (l.filter (fun i => (m >>> i) &&& 1 == 1)).length := by
    intro init l; induction l generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, List.filter_cons]
      cases ((m >>> x) &&& 1 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih init
      · simp only [↓reduceIte, List.length_cons]; rw [ih (init + 1)]; omega
  unfold popcntMask7; rw [gen 0 idxs, Nat.zero_add]

private theorem bit_and_not49 {m b i : Nat} (hi : i < 49) :
    (((m &&& (((1 <<< 49) - 1) ^^^ b)) >>> i) &&& 1 == 1) =
    (((m >>> i) &&& 1 == 1) && !((b >>> i) &&& 1 == 1)) := by
  have h49 : (((1 <<< 49) - 1) >>> i) &&& 1 = 1 := by
    have hfin : ∀ j : Fin 49, (((1 <<< 49) - 1) >>> j.val) &&& 1 = 1 := by decide +kernel
    exact hfin ⟨i, hi⟩
  have h1 : ((m &&& (((1 <<< 49) - 1) ^^^ b)) >>> i) &&& 1 =
            ((m >>> i) &&& 1) &&& ((((1 <<< 49) - 1) >>> i) &&& 1 ^^^ ((b >>> i) &&& 1)) := by
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_xor_distrib]
    have ha : ∀ x y z : Nat, (x &&& (y ^^^ z)) &&& 1 = (x &&& 1) &&& ((y &&& 1) ^^^ (z &&& 1)) := by
      intro x y z
      apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, Nat.testBit_xor]
      cases x.testBit k <;> cases y.testBit k <;> cases z.testBit k <;> cases (1 : Nat).testBit k <;> rfl
    exact ha _ _ _
  rw [h1, h49]
  have hm : (m >>> i) &&& 1 = 0 ∨ (m >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  have hb : (b >>> i) &&& 1 = 0 ∨ (b >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  rcases hm with hm | hm <;> rcases hb with hb | hb <;> simp [hm, hb]

private theorem checkF7Tree_sound {B : Nat → Bool} (hfree : Is3APFreePlane 7 B)
    (hcard : 11 ≤ cardRange 49 B) :
    ∀ (t : F7Tree) (chosen : List Nat) (cmask availMask : Nat),
      chosen.Nodup →
      (∀ u ∈ chosen, u < 49 ∧ B u = true) →
      (∀ i < 49, ((cmask >>> i) &&& 1 == 1) = true ↔ i ∈ chosen) →
      (∀ i < 49, B i = true → i ∉ chosen → ((availMask >>> i) &&& 1 == 1) = true) →
      (∀ i < 49, ((availMask >>> i) &&& 1 == 1) = true → i ∉ chosen) →
      checkF7Tree chosen cmask availMask t = true → False := by
  intro t; induction t with
  | l =>
    intro chosen cmask availMask hnd hch hcm hav hdisj hchk
    unfold checkF7Tree at hchk; rw [decide_eq_true_eq] at hchk
    have hpop : popcnt49 availMask = ((List.range 49).filter (fun i => (availMask >>> i) &&& 1 == 1)).length :=
      popcntMask_eq_filter availMask (List.range 49)
    rw [hpop] at hchk
    have hsub : ∀ i ∈ (List.range 49).filter B,
        i ∈ chosen ++ (List.range 49).filter (fun i => (availMask >>> i) &&& 1 == 1) := fun i hi => by
      rw [List.mem_filter, List.mem_range] at hi
      by_cases hic : i ∈ chosen
      · exact List.mem_append_left _ hic
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hi.1, hav i hi.1 hi.2 hic⟩)
    have hle := list_nodup_subset_len (nodup_filter_list B (@List.nodup_range 49)) hsub
    rw [List.length_append] at hle; unfold cardRange at hcard; omega
  | r =>
    intro chosen cmask availMask hnd hch hcm hav hdisj hchk
    unfold checkF7Tree at hchk; dsimp only at hchk; rw [decide_eq_true_eq] at hchk
    -- Each row `x < 7` has `≤ 3` elements of `B` (`r_3(ℤ/7ℤ) = 3`), so `|B ∩ row x \ chosen| ≤ min(3 - ci, av)`!
    have hrow : ∀ x < 7,
        ((rowIdxs7 x).filter (fun i => B i && !chosen.elem i)).length ≤
        min (3 - popcntMask7 cmask (rowIdxs7 x)) (popcntMask7 availMask (rowIdxs7 x)) := by
      intro x hx
      have hB_row3 : ((rowIdxs7 x).filter B).length ≤ 3 := by
        have h3 := r3_z7_le_3 (fun y => B (x * 7 + y)) (fun a b c ha hb hc hab hbc hac hap h3 =>
          hfree (x * 7 + a) (x * 7 + b) (x * 7 + c) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (by
              have hd : ∀ y, y < 7 → (x * 7 + y) / 7 = x := fun y hy => by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hy, Nat.zero_add]
              rw [hd a ha, hd b hb, hd c hc, show x + x = 2 * x by omega])
            (by
              have hm : ∀ y, y < 7 → (x * 7 + y) % 7 = y := fun y hy => by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
              rw [hm a ha, hm b hb, hm c hc]; exact hap) h3)
        unfold rowIdxs7; rw [List.filter_map, List.length_map]; exact h3
      have hci_eq : popcntMask7 cmask (rowIdxs7 x) = ((rowIdxs7 x).filter (fun i => B i && chosen.elem i)).length := by
        rw [popcntMask_eq_filter]; congr 1
        have gen : ∀ l : List Nat, (∀ i ∈ l, i < 49) →
            l.filter (fun i => (cmask >>> i) &&& 1 == 1) = l.filter (fun i => B i && chosen.elem i) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hlt; simp only [List.filter_cons]
            have ha49 := hlt a (List.mem_cons_self ..)
            have heq : ((cmask >>> a) &&& 1 == 1) = (B a && chosen.elem a) := by
              cases h1 : ((cmask >>> a) &&& 1 == 1)
              · symm; rw [Bool.and_eq_false_iff]; right
                cases h2 : chosen.elem a
                · rfl
                · exfalso; have := (hcm a ha49).mpr (List.elem_iff.mp h2); rw [h1] at this; cases this
              · have hm := (hcm a ha49).mp h1
                simp only [(hch a hm).2, List.elem_iff.mpr hm, Bool.and_self]
            rw [heq, ih (fun i hi => hlt i (List.mem_cons_of_mem a hi))]
        exact gen (rowIdxs7 x) (fun i hi => by unfold rowIdxs7 at hi; rcases List.mem_map.mp hi with ⟨y, hy, rfl⟩; have := List.mem_range.mp hy; omega)
      have hsplit_r : ((rowIdxs7 x).filter (fun i => B i && chosen.elem i)).length +
                      ((rowIdxs7 x).filter (fun i => B i && !chosen.elem i)).length = ((rowIdxs7 x).filter B).length := by
        have gen : ∀ l : List Nat,
            (l.filter (fun i => B i && chosen.elem i)).length + (l.filter (fun i => B i && !chosen.elem i)).length =
            (l.filter B).length := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.filter_cons]
            cases B a <;> cases chosen.elem a <;>
              simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        exact gen (rowIdxs7 x)
      have hle_av : ((rowIdxs7 x).filter (fun i => B i && !chosen.elem i)).length ≤ popcntMask7 availMask (rowIdxs7 x) := by
        rw [popcntMask_eq_filter]
        have hrnd : (rowIdxs7 x).Nodup := by
          unfold rowIdxs7
          have aux : ∀ l : List Nat, l.Nodup → (l.map (fun y => x * 7 + y)).Nodup := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro hnd'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd'.2⟩
              rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩; exact hnd'.1 (show y = a by omega ▸ hy)
          exact aux (List.range 7) (@List.nodup_range 7)
        refine list_nodup_subset_len (nodup_filter_list _ hrnd) (fun i hi => ?_)
        rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi
        have hi49 : i < 49 := by unfold rowIdxs7 at hi; rcases List.mem_map.mp hi.1 with ⟨y, hy, rfl⟩; have := List.mem_range.mp hy; omega
        have hinot : i ∉ chosen := fun hc => by rw [List.elem_iff.mpr hc] at hi; cases hi.2.2
        exact List.mem_filter.mpr ⟨hi.1, hav i hi49 hi.2.1 hinot⟩
      rw [hci_eq]; omega
    -- Sum `hrow` over `x < 7` to bound `|B \ chosen|`, contradicting `hchk`!
    have hsum_fold : ∀ (xs : List Nat) (f : Nat → Nat),
        xs.foldl (fun acc x => acc + f x) 0 = sumNat xs f := fun _ _ => rfl
    rw [hsum_fold] at hchk
    have htot_out : ((List.range 49).filter (fun i => B i && !chosen.elem i)).length =
        sumNat (List.range 7) (fun x => ((rowIdxs7 x).filter (fun i => B i && !chosen.elem i)).length) := by
      have hflat : (List.range 7).flatMap rowIdxs7 = List.range 49 := by decide +kernel
      rw [← hflat]
      have gen : ∀ ls : List Nat,
          ((ls.flatMap rowIdxs7).filter (fun i => B i && !chosen.elem i)).length =
          sumNat ls (fun x => ((rowIdxs7 x).filter (fun i => B i && !chosen.elem i)).length) := by
        intro ls; induction ls with
        | nil => simp [sumNat]
        | cons x xs ih => rw [List.flatMap_cons, List.filter_append, List.length_append, sumNat_cons, ih]
      exact gen (List.range 7)
    have hle_sum := sumNat_le (List.range 7) _ _ (fun x hx => hrow x (List.mem_range.mp hx))
    have hsplit_all : ((List.range 49).filter (fun i => B i && chosen.elem i)).length +
                      ((List.range 49).filter (fun i => B i && !chosen.elem i)).length = cardRange 49 B := by
      unfold cardRange
      have gen : ∀ l : List Nat,
          (l.filter (fun i => B i && chosen.elem i)).length + (l.filter (fun i => B i && !chosen.elem i)).length =
          (l.filter B).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases B a <;> cases chosen.elem a <;>
            simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact gen (List.range 49)
    have hin_le : ((List.range 49).filter (fun i => B i && chosen.elem i)).length ≤ chosen.length :=
      list_nodup_subset_len (nodup_filter_list _ (@List.nodup_range 49)) (fun i hi => List.elem_iff.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hi).2).2)
    omega
  | c =>
    intro chosen cmask availMask hnd hch hcm hav hdisj hchk
    unfold checkF7Tree at hchk; dsimp only at hchk; rw [decide_eq_true_eq] at hchk
    have hcol : ∀ y < 7,
        ((colIdxs7 y).filter (fun i => B i && !chosen.elem i)).length ≤
        min (3 - popcntMask7 cmask (colIdxs7 y)) (popcntMask7 availMask (colIdxs7 y)) := by
      intro y hy
      have hB_col3 : ((colIdxs7 y).filter B).length ≤ 3 := by
        have h3 := r3_z7_le_3 (fun x => B (x * 7 + y)) (fun a b c ha hb hc hab hbc hac hap h3 =>
          hfree (a * 7 + y) (b * 7 + y) (c * 7 + y) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega)
            (by
              have hd : ∀ x, (x * 7 + y) / 7 = x := fun x => by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hy, Nat.zero_add]
              rw [hd a, hd b, hd c]; exact hap)
            (by
              have hm : ∀ x, (x * 7 + y) % 7 = y := fun x => by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
              rw [hm a, hm b, hm c, show y + y = 2 * y by omega]) h3)
        unfold colIdxs7; rw [List.filter_map, List.length_map]; exact h3
      have hci_eq : popcntMask7 cmask (colIdxs7 y) = ((colIdxs7 y).filter (fun i => B i && chosen.elem i)).length := by
        rw [popcntMask_eq_filter]; congr 1
        have gen : ∀ l : List Nat, (∀ i ∈ l, i < 49) →
            l.filter (fun i => (cmask >>> i) &&& 1 == 1) = l.filter (fun i => B i && chosen.elem i) := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons a t ih =>
            intro hlt; simp only [List.filter_cons]
            have ha49 := hlt a (List.mem_cons_self ..)
            have heq : ((cmask >>> a) &&& 1 == 1) = (B a && chosen.elem a) := by
              cases h1 : ((cmask >>> a) &&& 1 == 1)
              · symm; rw [Bool.and_eq_false_iff]; right
                cases h2 : chosen.elem a
                · rfl
                · exfalso; have := (hcm a ha49).mpr (List.elem_iff.mp h2); rw [h1] at this; cases this
              · have hm := (hcm a ha49).mp h1
                simp only [(hch a hm).2, List.elem_iff.mpr hm, Bool.and_self]
            rw [heq, ih (fun i hi => hlt i (List.mem_cons_of_mem a hi))]
        exact gen (colIdxs7 y) (fun i hi => by unfold colIdxs7 at hi; rcases List.mem_map.mp hi with ⟨x, hx, rfl⟩; have := List.mem_range.mp hx; omega)
      have hsplit_c : ((colIdxs7 y).filter (fun i => B i && chosen.elem i)).length +
                      ((colIdxs7 y).filter (fun i => B i && !chosen.elem i)).length = ((colIdxs7 y).filter B).length := by
        have gen : ∀ l : List Nat,
            (l.filter (fun i => B i && chosen.elem i)).length + (l.filter (fun i => B i && !chosen.elem i)).length =
            (l.filter B).length := by
          intro l; induction l with
          | nil => simp
          | cons a t ih =>
            simp only [List.filter_cons]
            cases B a <;> cases chosen.elem a <;>
              simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        exact gen (colIdxs7 y)
      have hle_av : ((colIdxs7 y).filter (fun i => B i && !chosen.elem i)).length ≤ popcntMask7 availMask (colIdxs7 y) := by
        rw [popcntMask_eq_filter]
        have hcnd : (colIdxs7 y).Nodup := by
          unfold colIdxs7
          have aux : ∀ l : List Nat, l.Nodup → (l.map (fun x => x * 7 + y)).Nodup := by
            intro l; induction l with
            | nil => intro _; simp
            | cons a t ih =>
              intro hnd'; rw [List.nodup_cons] at hnd'; rw [List.map_cons, List.nodup_cons]
              refine ⟨fun hm => ?_, ih hnd'.2⟩
              rcases List.mem_map.mp hm with ⟨x, hx, hfx⟩; exact hnd'.1 (show x = a by omega ▸ hx)
          exact aux (List.range 7) (@List.nodup_range 7)
        refine list_nodup_subset_len (nodup_filter_list _ hcnd) (fun i hi => ?_)
        rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hi
        have hi49 : i < 49 := by unfold colIdxs7 at hi; rcases List.mem_map.mp hi.1 with ⟨x, hx, rfl⟩; have := List.mem_range.mp hx; omega
        have hinot : i ∉ chosen := fun hc => by rw [List.elem_iff.mpr hc] at hi; cases hi.2.2
        exact List.mem_filter.mpr ⟨hi.1, hav i hi49 hi.2.1 hinot⟩
      rw [hci_eq]; omega
    have hsum_fold : ∀ (xs : List Nat) (f : Nat → Nat), xs.foldl (fun acc x => acc + f x) 0 = sumNat xs f := fun _ _ => rfl
    rw [hsum_fold] at hchk
    let C49 := (List.range 7).flatMap colIdxs7
    have hC49_perm : C49.Nodup ∧ C49.length = 49 ∧ C49.all (fun i => i < 49) = true := by decide +kernel
    have htot_eq : ((List.range 49).filter (fun i => B i && !chosen.elem i)).length =
                   (C49.filter (fun i => B i && !chosen.elem i)).length := by
      have h1 : (C49.filter (fun i => B i && !chosen.elem i)).length ≤
                ((List.range 49).filter (fun i => B i && !chosen.elem i)).length :=
        list_nodup_subset_len (nodup_filter_list (fun i => B i && !chosen.elem i) hC49_perm.1) (fun i hi => by
          rw [List.mem_filter] at hi ⊢; exact ⟨List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hC49_perm.2.2 i hi.1)), hi.2⟩)
      have hsub_all : ∀ i < 49, i ∈ C49 := fun i hi => by
        by_cases hm : i ∈ C49
        · exact hm
        · exfalso
          have hle := list_nodup_subset_len hC49_perm.1 (fun x hx =>
            (List.mem_erase_of_ne (fun (h : x = i) => hm (h ▸ hx))).mpr (List.mem_range.mpr (of_decide_eq_true (List.all_eq_true.mp hC49_perm.2.2 x hx))))
          rw [hC49_perm.2.1, List.length_erase_of_mem (List.mem_range.mpr hi), List.length_range] at hle; omega
      have h2 : ((List.range 49).filter (fun i => B i && !chosen.elem i)).length ≤
                (C49.filter (fun i => B i && !chosen.elem i)).length :=
        list_nodup_subset_len (nodup_filter_list (fun i => B i && !chosen.elem i) (@List.nodup_range 49)) (fun i hi => by
          rw [List.mem_filter, List.mem_range] at hi; exact List.mem_filter.mpr ⟨hsub_all i hi.1, hi.2⟩)
      omega
    have htot_out : (C49.filter (fun i => B i && !chosen.elem i)).length =
        sumNat (List.range 7) (fun y => ((colIdxs7 y).filter (fun i => B i && !chosen.elem i)).length) := by
      dsimp only [C49]
      have gen : ∀ ls : List Nat,
          ((ls.flatMap colIdxs7).filter (fun i => B i && !chosen.elem i)).length =
          sumNat ls (fun y => ((colIdxs7 y).filter (fun i => B i && !chosen.elem i)).length) := by
        intro ls; induction ls with
        | nil => simp [sumNat]
        | cons y ys ih => rw [List.flatMap_cons, List.filter_append, List.length_append, sumNat_cons, ih]
      exact gen (List.range 7)
    have hle_sum := sumNat_le (List.range 7) _ _ (fun y hy => hcol y (List.mem_range.mp hy))
    have hsplit_all : ((List.range 49).filter (fun i => B i && chosen.elem i)).length +
                      ((List.range 49).filter (fun i => B i && !chosen.elem i)).length = cardRange 49 B := by
      unfold cardRange
      have gen : ∀ l : List Nat,
          (l.filter (fun i => B i && chosen.elem i)).length + (l.filter (fun i => B i && !chosen.elem i)).length =
          (l.filter B).length := by
        intro l; induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.filter_cons]
          cases B a <;> cases chosen.elem a <;>
            simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact gen (List.range 49)
    have hin_le : ((List.range 49).filter (fun i => B i && chosen.elem i)).length ≤ chosen.length :=
      list_nodup_subset_len (nodup_filter_list _ (@List.nodup_range 49)) (fun i hi => List.elem_iff.mp (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hi).2).2)
    omega
  | b v tIn tOut ihIn ihOut =>
    intro chosen cmask availMask hnd hch hcm hav hdisj hchk
    unfold checkF7Tree at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨⟨hv49, hvAv⟩, ⟨hIn, hOut⟩⟩ := hchk
    have hvnot : v ∉ chosen := hdisj v hv49 hvAv
    have hbit1 : ∀ a i : Nat, (((1 <<< a) >>> i) &&& 1 == 1) = (i == a) := by
      intro a i; by_cases h : i = a
      · subst h; simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.pow_pos (by decide : 0 < 2))]
      · simp only [beq_false_of_ne h]
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
        by_cases hlt : a < i
        · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]; rfl
        · have hp : 2 ^ a = 2 ^ (a - i) * 2 ^ i := by rw [← Nat.pow_add, show a - i + i = a by omega]
          rw [hp, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)), nat_pow_even_sub (by omega)]
          simp [Nat.and_one_is_mod]
    cases hBv : B v with
    | true =>
      -- Recurse into `tIn`!
      have hforb7_sound : ∀ u w : Nat, u < 49 → w < 49 → u ≠ v → B u = true → B w = true → w ≠ u → w ≠ v →
          ((forbMaskF7 u v >>> w) &&& 1 == 1) = false := by
        intro u w hu49 hw49 huv hBu hBw hwu hwv
        cases hb : ((forbMaskF7 u v >>> w) &&& 1 == 1)
        · rfl
        · exfalso
          have hOrB : ∀ a b : Nat, (((a ||| b) >>> w) &&& 1 == 1) = true →
              ((a >>> w) &&& 1 == 1) = true ∨ ((b >>> w) &&& 1 == 1) = true := by
            intro a b hab
            rw [Nat.shiftRight_or_distrib, and_one_or] at hab
            have b1 : (a >>> w) &&& 1 = 0 ∨ (a >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
            have b2 : (b >>> w) &&& 1 = 0 ∨ (b >>> w) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
            rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
            · rw [b1, b2] at hab; simp at hab
            · exact Or.inr (beq_iff_eq.mpr b2)
            · exact Or.inl (beq_iff_eq.mpr b1)
            · exact Or.inl (beq_iff_eq.mpr b1)
          have hdm7 : ∀ x y : Nat, x < 7 → y < 7 → (x * 7 + y) / 7 = x ∧ (x * 7 + y) % 7 = y := fun x y _ hy =>
            ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hy, Nat.zero_add],
             by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]⟩
          have h7ap : ∀ a b : Fin 7,
              (a.val + (2 * b.val + 7 - a.val) % 7) % 7 = (2 * b.val) % 7 ∧
              (a.val + b.val) % 7 = (2 * ((4 * (a.val + b.val)) % 7)) % 7 := by decide
          unfold forbMaskF7 at hb; dsimp only at hb
          have hux : u / 7 < 7 := Nat.div_lt_of_lt_mul hu49; have huy : u % 7 < 7 := Nat.mod_lt _ (by decide)
          have hvx : v / 7 < 7 := Nat.div_lt_of_lt_mul hv49; have hvy : v % 7 < 7 := Nat.mod_lt _ (by decide)
          rcases hOrB _ _ hb with h12 | h3
          · rcases hOrB _ _ h12 with h1 | h2
            · rw [hbit1, beq_iff_eq] at h1
              have hd := hdm7 ((2 * (v / 7) + 7 - u / 7) % 7) ((2 * (v % 7) + 7 - u % 7) % 7)
                (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
              rw [← h1] at hd
              exact hfree u v w hu49 hv49 hw49 huv hwv.symm hwu.symm
                (by rw [hd.1]; exact (h7ap ⟨u / 7, hux⟩ ⟨v / 7, hvx⟩).1)
                (by rw [hd.2]; exact (h7ap ⟨u % 7, huy⟩ ⟨v % 7, hvy⟩).1) ⟨hBu, hBv, hBw⟩
            · rw [hbit1, beq_iff_eq] at h2
              have hd := hdm7 ((2 * (u / 7) + 7 - v / 7) % 7) ((2 * (u % 7) + 7 - v % 7) % 7)
                (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
              rw [← h2] at hd
              exact hfree v u w hv49 hu49 hw49 huv.symm hwu.symm hwv.symm
                (by rw [hd.1]; exact (h7ap ⟨v / 7, hvx⟩ ⟨u / 7, hux⟩).1)
                (by rw [hd.2]; exact (h7ap ⟨v % 7, hvy⟩ ⟨u % 7, huy⟩).1) ⟨hBv, hBu, hBw⟩
          · rw [hbit1, beq_iff_eq] at h3
            have hd := hdm7 ((4 * (u / 7 + v / 7)) % 7) ((4 * (u % 7 + v % 7)) % 7)
              (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
            rw [← h3] at hd
            exact hfree u w v hu49 hw49 hv49 hwu.symm hwv huv
              (by rw [hd.1]; exact (h7ap ⟨u / 7, hux⟩ ⟨v / 7, hvx⟩).2)
              (by rw [hd.2]; exact (h7ap ⟨u % 7, huy⟩ ⟨v % 7, hvy⟩).2) ⟨hBu, hBw, hBv⟩
      let banV := chosen.foldl (fun acc u => acc ||| forbMaskF7 u v) (1 <<< v)
      have hbanV_false : ∀ i < 49, B i = true → i ∉ v :: chosen → ((banV >>> i) &&& 1 == 1) = false := by
        intro i hi hBi hinot
        have hgen : ∀ (xs : List Nat) (acc : Nat),
            (∀ u ∈ xs, u < 49 ∧ B u = true ∧ u ≠ v ∧ i ≠ u) →
            ((acc >>> i) &&& 1 == 1) = false →
            ((xs.foldl (fun a u => a ||| forbMaskF7 u v) acc >>> i) &&& 1 == 1) = false := by
          intro xs; induction xs with
          | nil => intro acc _ h; exact h
          | cons u us ih =>
            intro acc hu hacc; simp only [List.foldl_cons]
            have hu0 := hu u (List.mem_cons_self ..)
            have hf0 := hforb7_sound u i hu0.1 hi hu0.2.2.1 hu0.2.1 hBi hu0.2.2.2 (fun h => hinot (h ▸ List.mem_cons_self ..))
            refine ih (acc ||| forbMaskF7 u v) (fun x hx => hu x (List.mem_cons_of_mem u hx)) ?_
            rw [Nat.shiftRight_or_distrib, and_one_or]
            have ha0 : (acc >>> i) &&& 1 = 0 := by
              have : (acc >>> i) &&& 1 = 0 ∨ (acc >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
              rcases this with h | h
              · exact h
              · rw [h] at hacc; simp at hacc
            have hb0 : (forbMaskF7 u v >>> i) &&& 1 = 0 := by
              have : (forbMaskF7 u v >>> i) &&& 1 = 0 ∨ (forbMaskF7 u v >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
              rcases this with h | h
              · exact h
              · rw [h] at hf0; simp at hf0
            rw [ha0, hb0]; rfl
        have hiv : i ≠ v := fun h => hinot (h ▸ List.mem_cons_self ..)
        exact hgen chosen (1 <<< v) (fun u hu => ⟨(hch u hu).1, (hch u hu).2, fun h => hvnot (h ▸ hu), fun h => hinot (List.mem_cons_of_mem v (h ▸ hu))⟩)
          (by rw [hbit1 v i, beq_false_of_ne hiv])
      have hbanV_v : ((banV >>> v) &&& 1 == 1) = true := by
        have hgen : ∀ (xs : List Nat) (acc : Nat), ((acc >>> v) &&& 1 == 1) = true →
            ((xs.foldl (fun a u => a ||| forbMaskF7 u v) acc >>> v) &&& 1 == 1) = true := by
          intro xs; induction xs with
          | nil => intro acc h; exact h
          | cons u us ih =>
            intro acc hacc; simp only [List.foldl_cons]
            refine ih _ ?_
            rw [Nat.shiftRight_or_distrib, and_one_or, beq_iff_eq.mp hacc]
            have hb : (forbMaskF7 u v >>> v) &&& 1 = 0 ∨ (forbMaskF7 u v >>> v) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
            rcases hb with hb | hb <;> simp [hb]
        exact hgen chosen (1 <<< v) (by rw [hbit1 v v]; simp)
      refine ihIn (v :: chosen) (cmask ||| (1 <<< v)) (availMask &&& (((1 <<< 49) - 1) ^^^ banV))
        (List.nodup_cons.mpr ⟨hvnot, hnd⟩)
        (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | h
          · exact ⟨hv49, hBv⟩
          · exact hch u h)
        (fun i hi => by
          rw [Nat.shiftRight_or_distrib, and_one_or]
          have h1 : (cmask >>> i) &&& 1 = 0 ∨ (cmask >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
          have h2 : ((1 <<< v) >>> i) &&& 1 = if i = v then 1 else 0 := by
            have := hbit1 v i; by_cases h : i = v
            · subst h; rw [beq_self_eq_true] at this; simp only [↓reduceIte]; exact beq_iff_eq.mp this
            · rw [beq_false_of_ne h] at this; simp only [h, ↓reduceIte]
              have h01 : ((1 <<< v) >>> i) &&& 1 = 0 ∨ ((1 <<< v) >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
              rcases h01 with h0 | h1
              · exact h0
              · rw [h1] at this; simp at this
          rw [h2]; by_cases hiv : i = v
          · subst hiv; rcases h1 with h1 | h1 <;> simp [h1]
          · simp only [hiv, ↓reduceIte, Nat.or_zero, List.mem_cons, false_or]; exact hcm i hi)
        (fun i hi hBi hinot => by
          rw [bit_and_not49 hi, hav i hi hBi (fun hm => hinot (List.mem_cons_of_mem v hm)),
              hbanV_false i hi hBi hinot]; rfl)
        (fun i hi hbit hm => by
          rw [bit_and_not49 hi, Bool.and_eq_true, Bool.not_eq_true'] at hbit
          rcases List.mem_cons.mp hm with rfl | h
          · rw [hbanV_v] at hbit; cases hbit.2
          · exact hdisj i hi hbit.1 h)
        hIn
    | false =>
      -- Recurse into `tOut`!
      refine ihOut chosen cmask (availMask &&& (((1 <<< 49) - 1) ^^^ (1 <<< v))) hnd hch hcm
        (fun i hi hBi hinot => by
          have hiv : i ≠ v := fun h => by subst h; rw [hBv] at hBi; cases hBi
          rw [bit_and_not49 hi, hav i hi hBi hinot, hbit1 v i, beq_false_of_ne hiv]; rfl)
        (fun i hi hbit => by
          rw [bit_and_not49 hi, Bool.and_eq_true] at hbit; exact hdisj i hi hbit.1)
        hOut

/-- Exact affine plane map in `𝔽_7²`: `(x, y) ↦ (x0 + a*x + b*y, y0 + c*x + d*y) mod 7`. -/
private def affPlane7 (x0 y0 a b c d u : Nat) : Nat :=
  ((x0 + a * (u / 7) + b * (u % 7)) % 7) * 7 + (y0 + c * (u / 7) + d * (u % 7)) % 7

set_option maxHeartbeats 1200000 in
/-- **CROWN THEOREM 4D (Part 1) — EXACT PURE-KERNEL `r_3(𝔽_7²) = 10`:**
    Certifies BOTH the explicit size-10 witness `[0, 7, 1, 27, 10, 16, 23, 18, 21, 34]` AND
    that EVERY 3-AP-free subset of `𝔽_7²` has size `≤ 10` (zero `native_decide`!)! -/
theorem plane7_r3_exact_10 :
    (∃ B : Nat → Bool, Is3APFreePlane 7 B ∧ cardRange 49 B = 10) ∧
    (∀ B : Nat → Bool, Is3APFreePlane 7 B → cardRange 49 B ≤ 10) := by
  constructor
  · have hw : cardRange 49 (fun u => f7Witness10.elem u) = 10 ∧
        f7Witness10.all (fun a => f7Witness10.all (fun b =>
          if a == b then true
          else
            let c := ((2 * (b / 7) + 7 - a / 7) % 7) * 7 + (2 * (b % 7) + 7 - a % 7) % 7
            c == a || c == b || !f7Witness10.elem c)) = true := by decide +kernel
    refine ⟨fun u => f7Witness10.elem u, ?_, hw.1⟩
    intro a b c ha hb hc hab hbc hac hx hy ⟨h1, h2, h3⟩
    have hc' := List.all_eq_true.mp (List.all_eq_true.mp hw.2 a (List.elem_iff.mp h1)) b (List.elem_iff.mp h2)
    have huniq7 : ∀ x y z : Fin 7, (x.val + z.val) % 7 = (2 * y.val) % 7 →
        z.val = (2 * y.val + 7 - x.val) % 7 := by decide
    have hcx : c / 7 = (2 * (b / 7) + 7 - a / 7) % 7 :=
      huniq7 ⟨a / 7, Nat.div_lt_of_lt_mul ha⟩ ⟨b / 7, Nat.div_lt_of_lt_mul hb⟩ ⟨c / 7, Nat.div_lt_of_lt_mul hc⟩ hx
    have hcy : c % 7 = (2 * (b % 7) + 7 - a % 7) % 7 :=
      huniq7 ⟨a % 7, Nat.mod_lt _ (by decide)⟩ ⟨b % 7, Nat.mod_lt _ (by decide)⟩ ⟨c % 7, Nat.mod_lt _ (by decide)⟩ hy
    have hceq : c = ((2 * (b / 7) + 7 - a / 7) % 7) * 7 + (2 * (b % 7) + 7 - a % 7) % 7 := by
      rw [← hcx, ← hcy, Nat.mul_comm (c / 7) 7]; exact (Nat.div_add_mod c 7).symm
    simp only [beq_false_of_ne hab, Bool.false_eq_true, ↓reduceIte, ← hceq,
               beq_false_of_ne hac.symm, beq_false_of_ne hbc.symm, h3, Bool.false_or, Bool.not_true] at hc'
  · intro B hfree
    by_cases hle : cardRange 49 B ≤ 10
    · exact hle
    · exfalso
      let pts := (List.range 49).filter B
      have hplen : 11 ≤ pts.length := by dsimp only [pts]; unfold cardRange at hle; omega
      have hnd : pts.Nodup := nodup_filter_list B (@List.nodup_range 49)
      match hpts : pts with
      | [] => simp at hplen
      | [_] => simp at hplen
      | p0 :: p1 :: rest =>
        have hp0_m : p0 ∈ pts := by rw [hpts]; exact List.mem_cons_self ..
        have hp1_m : p1 ∈ pts := by rw [hpts]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hp01 : p0 ≠ p1 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
        have hp0_lt : p0 < 49 := List.mem_range.mp (List.mem_filter.mp hp0_m).1
        have hp1_lt : p1 < 49 := List.mem_range.mp (List.mem_filter.mp hp1_m).1
        have hBp0 : B p0 = true := (List.mem_filter.mp hp0_m).2
        have hBp1 : B p1 = true := (List.mem_filter.mp hp1_m).2
        let dx1 := (p1 / 7 + 7 - p0 / 7) % 7; let dy1 := (p1 % 7 + 7 - p0 % 7) % 7
        let offLine := pts.filter (fun p =>
          let dx2 := (p / 7 + 7 - p0 / 7) % 7; let dy2 := (p % 7 + 7 - p0 % 7) % 7
          decide ((dx1 * dy2 + 6 * dy1 * dx2) % 7 ≠ 0))
        have hoff_ne : offLine ≠ [] := by
          intro hnil
          have hline7 : ∀ u v : Fin 49, u.val ≠ v.val →
              ((List.range 49).filter (fun p =>
                let ax := (v.val / 7 + 7 - u.val / 7) % 7; let ay := (v.val % 7 + 7 - u.val % 7) % 7
                let bx := (p / 7 + 7 - u.val / 7) % 7; let by_ := (p % 7 + 7 - u.val % 7) % 7
                decide ((ax * by_ + 6 * ay * bx) % 7 = 0))).length = 7 := by decide +kernel
          have hsub : ∀ p ∈ p0 :: p1 :: rest, p ∈ (List.range 49).filter (fun p =>
              let ax := dx1; let ay := dy1
              let bx := (p / 7 + 7 - p0 / 7) % 7; let by_ := (p % 7 + 7 - p0 % 7) % 7
              decide ((ax * by_ + 6 * ay * bx) % 7 = 0)) := fun p hp => by
            have hp' : p ∈ pts := hpts.symm ▸ hp
            rw [List.mem_filter]; refine ⟨(List.mem_filter.mp hp').1, ?_⟩; rw [decide_eq_true_eq]
            by_cases hz : (dx1 * ((p % 7 + 7 - p0 % 7) % 7) + 6 * dy1 * ((p / 7 + 7 - p0 / 7) % 7)) % 7 = 0
            · exact hz
            · exfalso; have hm : p ∈ offLine := List.mem_filter.mpr ⟨hp', decide_eq_true hz⟩; rw [hnil] at hm; cases hm
          have hle7 := list_nodup_subset_len hnd hsub
          dsimp only [dx1, dy1] at hle7
          have h7 := hline7 ⟨p0, hp0_lt⟩ ⟨p1, hp1_lt⟩ hp01
          dsimp only at h7; omega
        match hoff : offLine with
        | [] => exfalso; exact hoff_ne rfl
        | p2 :: _ =>
          have hp2_off : p2 ∈ offLine := by rw [hoff]; exact List.mem_cons_self ..
          have hp2_m : p2 ∈ pts := (List.mem_filter.mp hp2_off).1
          have hp2_lt : p2 < 49 := List.mem_range.mp (List.mem_filter.mp hp2_m).1
          have hBp2 : B p2 = true := (List.mem_filter.mp hp2_m).2
          have hdet : (dx1 * ((p2 % 7 + 7 - p0 % 7) % 7) + 6 * dy1 * ((p2 / 7 + 7 - p0 / 7) % 7)) % 7 ≠ 0 :=
            of_decide_eq_true (List.mem_filter.mp hp2_off).2
          let a := dx1; let c := dy1
          let b := (p2 / 7 + 7 - p0 / 7) % 7; let d := (p2 % 7 + 7 - p0 % 7) % 7
          let x0 := p0 / 7; let y0 := p0 % 7
          have ha7 : a < 7 := Nat.mod_lt _ (by decide)
          have hb7 : b < 7 := Nat.mod_lt _ (by decide)
          have hc7 : c < 7 := Nat.mod_lt _ (by decide)
          have hd7 : d < 7 := Nat.mod_lt _ (by decide)
          have hx07 : x0 < 7 := Nat.div_lt_of_lt_mul hp0_lt
          have hy07 : y0 < 7 := Nat.mod_lt _ (by decide)
          have hdet' : (a * d + 6 * b * c) % 7 ≠ 0 := by
            have : a * d + 6 * b * c = dx1 * ((p2 % 7 + 7 - p0 % 7) % 7) + 6 * dy1 * ((p2 / 7 + 7 - p0 / 7) % 7) := by grind
            rw [this]; exact hdet
          let det := (a * d + 6 * b * c) % 7
          let invDet := (det * det * det * det * det) % 7
          have hdet_inv : (det * invDet) % 7 = 1 := by
            have hfin : ∀ t : Fin 7, t.val ≠ 0 → (t.val * ((t.val * t.val * t.val * t.val * t.val) % 7)) % 7 = 1 := by decide
            exact hfin ⟨det, Nat.mod_lt _ (by decide)⟩ hdet'
          let a' := (d * invDet) % 7; let b' := ((7 - b) * invDet) % 7
          let c' := ((7 - c) * invDet) % 7; let d' := (a * invDet) % 7
          let x0' := (7 - (a' * x0 + b' * y0) % 7) % 7
          let y0' := (7 - (c' * x0 + d' * y0) % 7) % 7
          have hmat_inv : (a * a' + b * c') % 7 = 1 ∧ (a * b' + b * d') % 7 = 0 ∧
              (c * a' + d * c') % 7 = 0 ∧ (c * b' + d * d') % 7 = 1 ∧
              (a' * a + b' * c) % 7 = 1 ∧ (a' * b + b' * d) % 7 = 0 ∧
              (c' * a + d' * c) % 7 = 0 ∧ (c' * b + d' * d) % 7 = 1 := by
            have hfin : ∀ a0 b0 c0 d0 : Fin 7, (a0.val * d0.val + 6 * b0.val * c0.val) % 7 ≠ 0 →
                let dt := (a0.val * d0.val + 6 * b0.val * c0.val) % 7
                let idt := (dt * dt * dt * dt * dt) % 7
                let a1 := (d0.val * idt) % 7; let b1 := ((7 - b0.val) * idt) % 7
                let c1 := ((7 - c0.val) * idt) % 7; let d1 := (a0.val * idt) % 7
                (a0.val * a1 + b0.val * c1) % 7 = 1 ∧ (a0.val * b1 + b0.val * d1) % 7 = 0 ∧
                (c0.val * a1 + d0.val * c1) % 7 = 0 ∧ (c0.val * b1 + d0.val * d1) % 7 = 1 ∧
                (a1 * a0.val + b1 * c0.val) % 7 = 1 ∧ (a1 * b0.val + b1 * d0.val) % 7 = 0 ∧
                (c1 * a0.val + d1 * c0.val) % 7 = 0 ∧ (c1 * b0.val + d1 * d0.val) % 7 = 1 := by decide +kernel
            exact hfin ⟨a, ha7⟩ ⟨b, hb7⟩ ⟨c, hc7⟩ ⟨d, hd7⟩ hdet'
          have hfg : ∀ u, u < 49 → affPlane7 x0 y0 a b c d (affPlane7 x0' y0' a' b' c' d' u) = u := by
            intro u hu
            have hux : u / 7 < 7 := Nat.div_lt_of_lt_mul hu; have huy : u % 7 < 7 := Nat.mod_lt _ (by decide)
            unfold affPlane7
            have hlt1 := Nat.mod_lt (x0' + a' * (u / 7) + b' * (u % 7)) (by decide : 0 < 7)
            have hlt2 := Nat.mod_lt (y0' + c' * (u / 7) + d' * (u % 7)) (by decide : 0 < 7)
            have hd1 : ((x0' + a' * (u / 7) + b' * (u % 7)) % 7 * 7 + (y0' + c' * (u / 7) + d' * (u % 7)) % 7) / 7 =
                       (x0' + a' * (u / 7) + b' * (u % 7)) % 7 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hlt2, Nat.zero_add]
            have hm1 : ((x0' + a' * (u / 7) + b' * (u % 7)) % 7 * 7 + (y0' + c' * (u / 7) + d' * (u % 7)) % 7) % 7 =
                       (y0' + c' * (u / 7) + d' * (u % 7)) % 7 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
            rw [hd1, hm1]
            have hx_eq : (x0 + a * ((x0' + a' * (u / 7) + b' * (u % 7)) % 7) + b * ((y0' + c' * (u / 7) + d' * (u % 7)) % 7)) % 7 = u / 7 := by
              have h0 : (x0 + a * x0' + b * y0') % 7 = 0 := by
                dsimp only [x0', y0']
                have hA : (a * ((7 - (a' * x0 + b' * y0) % 7) % 7) + b * ((7 - (c' * x0 + d' * y0) % 7) % 7)) % 7 =
                          (a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7)) % 7 := by
                  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                have hB : (x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7) +
                           ((a * a' + b * c') * x0 + (a * b' + b * d') * y0)) % 7 =
                          (x0 + 7 * (a + b)) % 7 := by
                  have hs1 := Nat.mod_lt (a' * x0 + b' * y0) (by decide : 0 < 7)
                  have hs2 := Nat.mod_lt (c' * x0 + d' * y0) (by decide : 0 < 7)
                  have hm' : (a * (7 - (a' * x0 + b' * y0) % 7) + a * ((a' * x0 + b' * y0) % 7)) = 7 * a := by
                    rw [← Nat.mul_add, show 7 - (a' * x0 + b' * y0) % 7 + (a' * x0 + b' * y0) % 7 = 7 by omega, Nat.mul_comm]
                  have hm2' : (b * (7 - (c' * x0 + d' * y0) % 7) + b * ((c' * x0 + d' * y0) % 7)) = 7 * b := by
                    rw [← Nat.mul_add, show 7 - (c' * x0 + d' * y0) % 7 + (c' * x0 + d' * y0) % 7 = 7 by omega, Nat.mul_comm]
                  have hlin : (a * ((a' * x0 + b' * y0) % 7) + b * ((c' * x0 + d' * y0) % 7)) % 7 =
                              ((a * a' + b * c') * x0 + (a * b' + b * d') * y0) % 7 := by
                    have hL : (a * ((a' * x0 + b' * y0) % 7) + b * ((c' * x0 + d' * y0) % 7)) % 7 =
                              (a * (a' * x0 + b' * y0) + b * (c' * x0 + d' * y0)) % 7 := by
                      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                    rw [hL]; congr 1; grind
                  calc (x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7) +
                        ((a * a' + b * c') * x0 + (a * b' + b * d') * y0)) % 7
                      = (x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7) +
                         (a * ((a' * x0 + b' * y0) % 7) + b * ((c' * x0 + d' * y0) % 7))) % 7 := by
                        rw [Nat.add_mod _ ((a * a' + b * c') * x0 + _), ← hlin, ← Nat.add_mod]
                    _ = (x0 + 7 * (a + b)) % 7 := by congr 1; omega
                have hC : ((a * a' + b * c') * x0 + (a * b' + b * d') * y0) % 7 = x0 % 7 := by
                  rw [Nat.add_mod, Nat.mul_mod (a * a' + b * c'), Nat.mul_mod (a * b' + b * d'),
                      hmat_inv.1, hmat_inv.2.1]; simp
                have hD : (x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7)) % 7 = 0 := by
                  have h1 : ((x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7)) % 7 + x0 % 7) % 7 = x0 % 7 := by
                    conv => lhs; rw [← hC, ← Nat.add_mod, hB, Nat.add_mul_mod_self_left]
                  have hlt := Nat.mod_lt (x0 + a * (7 - (a' * x0 + b' * y0) % 7) + b * (7 - (c' * x0 + d' * y0) % 7)) (by decide : 0 < 7)
                  have hlt_x0 := Nat.mod_lt x0 (by decide : 0 < 7)
                  omega
                rw [Nat.add_assoc, Nat.add_mod x0, hA, ← Nat.add_mod, ← Nat.add_assoc]; exact hD
              have hL : (x0 + a * ((x0' + a' * (u / 7) + b' * (u % 7)) % 7) + b * ((y0' + c' * (u / 7) + d' * (u % 7)) % 7)) % 7 =
                        (x0 + a * (x0' + a' * (u / 7) + b' * (u % 7)) + b * (y0' + c' * (u / 7) + d' * (u % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR : ((x0 + a * x0' + b * y0') % 7 + ((a * a' + b * c') % 7) * (u / 7) + ((a * b' + b * d') % 7) * (u % 7)) % 7 =
                        ((x0 + a * x0' + b * y0') + (a * a' + b * c') * (u / 7) + (a * b' + b * d') * (u % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hmid : x0 + a * (x0' + a' * (u / 7) + b' * (u % 7)) + b * (y0' + c' * (u / 7) + d' * (u % 7)) =
                          (x0 + a * x0' + b * y0') + (a * a' + b * c') * (u / 7) + (a * b' + b * d') * (u % 7) := by grind
              rw [hL, hmid, ← hR, h0, hmat_inv.1, hmat_inv.2.1]; simp [Nat.mod_eq_of_lt hux]
            have hy_eq : (y0 + c * ((x0' + a' * (u / 7) + b' * (u % 7)) % 7) + d * ((y0' + c' * (u / 7) + d' * (u % 7)) % 7)) % 7 = u % 7 := by
              have h0 : (y0 + c * x0' + d * y0') % 7 = 0 := by
                dsimp only [x0', y0']
                have hA : (c * ((7 - (a' * x0 + b' * y0) % 7) % 7) + d * ((7 - (c' * x0 + d' * y0) % 7) % 7)) % 7 =
                          (c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7)) % 7 := by
                  simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                have hB : (y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7) +
                           ((c * a' + d * c') * x0 + (c * b' + d * d') * y0)) % 7 =
                          (y0 + 7 * (c + d)) % 7 := by
                  have hs1 := Nat.mod_lt (a' * x0 + b' * y0) (by decide : 0 < 7)
                  have hs2 := Nat.mod_lt (c' * x0 + d' * y0) (by decide : 0 < 7)
                  have hm' : (c * (7 - (a' * x0 + b' * y0) % 7) + c * ((a' * x0 + b' * y0) % 7)) = 7 * c := by
                    rw [← Nat.mul_add, show 7 - (a' * x0 + b' * y0) % 7 + (a' * x0 + b' * y0) % 7 = 7 by omega, Nat.mul_comm]
                  have hm2' : (d * (7 - (c' * x0 + d' * y0) % 7) + d * ((c' * x0 + d' * y0) % 7)) = 7 * d := by
                    rw [← Nat.mul_add, show 7 - (c' * x0 + d' * y0) % 7 + (c' * x0 + d' * y0) % 7 = 7 by omega, Nat.mul_comm]
                  have hlin : (c * ((a' * x0 + b' * y0) % 7) + d * ((c' * x0 + d' * y0) % 7)) % 7 =
                              ((c * a' + d * c') * x0 + (c * b' + d * d') * y0) % 7 := by
                    have hL : (c * ((a' * x0 + b' * y0) % 7) + d * ((c' * x0 + d' * y0) % 7)) % 7 =
                              (c * (a' * x0 + b' * y0) + d * (c' * x0 + d' * y0)) % 7 := by
                      simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
                    rw [hL]; congr 1; grind
                  calc (y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7) +
                        ((c * a' + d * c') * x0 + (c * b' + d * d') * y0)) % 7
                      = (y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7) +
                         (c * ((a' * x0 + b' * y0) % 7) + d * ((c' * x0 + d' * y0) % 7))) % 7 := by
                        rw [Nat.add_mod _ ((c * a' + d * c') * x0 + _), ← hlin, ← Nat.add_mod]
                    _ = (y0 + 7 * (c + d)) % 7 := by congr 1; omega
                have hC : ((c * a' + d * c') * x0 + (c * b' + d * d') * y0) % 7 = y0 % 7 := by
                  rw [Nat.add_mod, Nat.mul_mod (c * a' + d * c'), Nat.mul_mod (c * b' + d * d'),
                      hmat_inv.2.2.1, hmat_inv.2.2.2.1]; simp
                have hD : (y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7)) % 7 = 0 := by
                  have h1 : ((y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7)) % 7 + y0 % 7) % 7 = y0 % 7 := by
                    conv => lhs; rw [← hC, ← Nat.add_mod, hB, Nat.add_mul_mod_self_left]
                  have hlt := Nat.mod_lt (y0 + c * (7 - (a' * x0 + b' * y0) % 7) + d * (7 - (c' * x0 + d' * y0) % 7)) (by decide : 0 < 7)
                  have hlt_y0 := Nat.mod_lt y0 (by decide : 0 < 7)
                  omega
                rw [Nat.add_assoc, Nat.add_mod y0, hA, ← Nat.add_mod, ← Nat.add_assoc]; exact hD
              have hL : (y0 + c * ((x0' + a' * (u / 7) + b' * (u % 7)) % 7) + d * ((y0' + c' * (u / 7) + d' * (u % 7)) % 7)) % 7 =
                        (y0 + c * (x0' + a' * (u / 7) + b' * (u % 7)) + d * (y0' + c' * (u / 7) + d' * (u % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR : ((y0 + c * x0' + d * y0') % 7 + ((c * a' + d * c') % 7) * (u / 7) + ((c * b' + d * d') % 7) * (u % 7)) % 7 =
                        ((y0 + c * x0' + d * y0') + (c * a' + d * c') * (u / 7) + (c * b' + d * d') * (u % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hmid : y0 + c * (x0' + a' * (u / 7) + b' * (u % 7)) + d * (y0' + c' * (u / 7) + d' * (u % 7)) =
                          (y0 + c * x0' + d * y0') + (c * a' + d * c') * (u / 7) + (c * b' + d * d') * (u % 7) := by grind
              rw [hL, hmid, ← hR, h0, hmat_inv.2.2.1, hmat_inv.2.2.2.1]; simp [Nat.mod_eq_of_lt huy]
            rw [hx_eq, hy_eq, Nat.mul_comm (u / 7) 7]; exact Nat.div_add_mod u 7
          have hgf : ∀ u, u < 49 → affPlane7 x0' y0' a' b' c' d' (affPlane7 x0 y0 a b c d u) = u := by
            intro u hu
            have hux : u / 7 < 7 := Nat.div_lt_of_lt_mul hu; have huy : u % 7 < 7 := Nat.mod_lt _ (by decide)
            unfold affPlane7
            have hlt2 := Nat.mod_lt (y0 + c * (u / 7) + d * (u % 7)) (by decide : 0 < 7)
            have hd1 : ((x0 + a * (u / 7) + b * (u % 7)) % 7 * 7 + (y0 + c * (u / 7) + d * (u % 7)) % 7) / 7 =
                       (x0 + a * (u / 7) + b * (u % 7)) % 7 := by
              rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hlt2, Nat.zero_add]
            have hm1 : ((x0 + a * (u / 7) + b * (u % 7)) % 7 * 7 + (y0 + c * (u / 7) + d * (u % 7)) % 7) % 7 =
                       (y0 + c * (u / 7) + d * (u % 7)) % 7 := by
              rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]
            rw [hd1, hm1]
            have hx_eq : (x0' + a' * ((x0 + a * (u / 7) + b * (u % 7)) % 7) + b' * ((y0 + c * (u / 7) + d * (u % 7)) % 7)) % 7 = u / 7 := by
              have h0 : (x0' + a' * x0 + b' * y0) % 7 = 0 := by
                dsimp only [x0']
                have hs := Nat.mod_lt (a' * x0 + b' * y0) (by decide : 0 < 7)
                have hA : ((7 - (a' * x0 + b' * y0) % 7) % 7 + a' * x0 + b' * y0) % 7 =
                          ((7 - (a' * x0 + b' * y0) % 7) + (a' * x0 + b' * y0) % 7) % 7 := by
                  rw [Nat.add_assoc]; simp only [Nat.add_mod, Nat.mod_mod]
                rw [hA, show 7 - (a' * x0 + b' * y0) % 7 + (a' * x0 + b' * y0) % 7 = 7 by omega, Nat.mod_self]
              have hL : (x0' + a' * ((x0 + a * (u / 7) + b * (u % 7)) % 7) + b' * ((y0 + c * (u / 7) + d * (u % 7)) % 7)) % 7 =
                        (x0' + a' * (x0 + a * (u / 7) + b * (u % 7)) + b' * (y0 + c * (u / 7) + d * (u % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR : ((x0' + a' * x0 + b' * y0) % 7 + ((a' * a + b' * c) % 7) * (u / 7) + ((a' * b + b' * d) % 7) * (u % 7)) % 7 =
                        ((x0' + a' * x0 + b' * y0) + (a' * a + b' * c) * (u / 7) + (a' * b + b' * d) * (u % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hmid : x0' + a' * (x0 + a * (u / 7) + b * (u % 7)) + b' * (y0 + c * (u / 7) + d * (u % 7)) =
                          (x0' + a' * x0 + b' * y0) + (a' * a + b' * c) * (u / 7) + (a' * b + b' * d) * (u % 7) := by grind
              rw [hL, hmid, ← hR, h0, hmat_inv.2.2.2.2.1, hmat_inv.2.2.2.2.2.1]; simp [Nat.mod_eq_of_lt hux]
            have hy_eq : (y0' + c' * ((x0 + a * (u / 7) + b * (u % 7)) % 7) + d' * ((y0 + c * (u / 7) + d * (u % 7)) % 7)) % 7 = u % 7 := by
              have h0 : (y0' + c' * x0 + d' * y0) % 7 = 0 := by
                dsimp only [y0']
                have hs := Nat.mod_lt (c' * x0 + d' * y0) (by decide : 0 < 7)
                have hA : ((7 - (c' * x0 + d' * y0) % 7) % 7 + c' * x0 + d' * y0) % 7 =
                          ((7 - (c' * x0 + d' * y0) % 7) + (c' * x0 + d' * y0) % 7) % 7 := by
                  rw [Nat.add_assoc]; simp only [Nat.add_mod, Nat.mod_mod]
                rw [hA, show 7 - (c' * x0 + d' * y0) % 7 + (c' * x0 + d' * y0) % 7 = 7 by omega, Nat.mod_self]
              have hL : (y0' + c' * ((x0 + a * (u / 7) + b * (u % 7)) % 7) + d' * ((y0 + c * (u / 7) + d * (u % 7)) % 7)) % 7 =
                        (y0' + c' * (x0 + a * (u / 7) + b * (u % 7)) + d' * (y0 + c * (u / 7) + d * (u % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR : ((y0' + c' * x0 + d' * y0) % 7 + ((c' * a + d' * c) % 7) * (u / 7) + ((c' * b + d' * d) % 7) * (u % 7)) % 7 =
                        ((y0' + c' * x0 + d' * y0) + (c' * a + d' * c) * (u / 7) + (c' * b + d' * d) * (u % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hmid : y0' + c' * (x0 + a * (u / 7) + b * (u % 7)) + d' * (y0 + c * (u / 7) + d * (u % 7)) =
                          (y0' + c' * x0 + d' * y0) + (c' * a + d' * c) * (u / 7) + (c' * b + d' * d) * (u % 7) := by grind
              rw [hL, hmid, ← hR, h0, hmat_inv.2.2.2.2.2.2.1, hmat_inv.2.2.2.2.2.2.2]; simp [Nat.mod_eq_of_lt huy]
            rw [hx_eq, hy_eq, Nat.mul_comm (u / 7) 7]; exact Nat.div_add_mod u 7
          let B' : Nat → Bool := fun u => B (affPlane7 x0 y0 a b c d u)
          have hB'card : cardRange 49 B' = cardRange 49 B :=
            cardRange_bijection 49 (affPlane7 x0 y0 a b c d) (affPlane7 x0' y0' a' b' c' d') B
              (fun u _ => by unfold affPlane7; have := Nat.mod_lt (x0 + a * (u / 7) + b * (u % 7)) (by decide : 0 < 7); have := Nat.mod_lt (y0 + c * (u / 7) + d * (u % 7)) (by decide : 0 < 7); omega)
              (fun u _ => by unfold affPlane7; have := Nat.mod_lt (x0' + a' * (u / 7) + b' * (u % 7)) (by decide : 0 < 7); have := Nat.mod_lt (y0' + c' * (u / 7) + d' * (u % 7)) (by decide : 0 < 7); omega)
              hfg hgf
          have hB'free : Is3APFreePlane 7 B' := by
            intro u v w hu hv hw huv hvw huw hx hy h3
            have hinj : ∀ s t, s < 49 → t < 49 → affPlane7 x0 y0 a b c d s = affPlane7 x0 y0 a b c d t → s = t := fun s t hs ht h => by
              rw [← hgf s hs, ← hgf t ht, h]
            have hltF : ∀ t, affPlane7 x0 y0 a b c d t < 49 := fun t => by
              unfold affPlane7; have := Nat.mod_lt (x0 + a * (t / 7) + b * (t % 7)) (by decide : 0 < 7); have := Nat.mod_lt (y0 + c * (t / 7) + d * (t % 7)) (by decide : 0 < 7); omega
            have hdm : ∀ t, (affPlane7 x0 y0 a b c d t) / 7 = (x0 + a * (t / 7) + b * (t % 7)) % 7 ∧
                            (affPlane7 x0 y0 a b c d t) % 7 = (y0 + c * (t / 7) + d * (t % 7)) % 7 := fun t => by
              unfold affPlane7; have hlt2 := Nat.mod_lt (y0 + c * (t / 7) + d * (t % 7)) (by decide : 0 < 7)
              exact ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide : 0 < 7), Nat.div_eq_of_lt hlt2, Nat.zero_add],
                     by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt2]⟩
            have hxF : (affPlane7 x0 y0 a b c d u / 7 + affPlane7 x0 y0 a b c d w / 7) % 7 =
                       (2 * (affPlane7 x0 y0 a b c d v / 7)) % 7 := by
              rw [(hdm u).1, (hdm w).1, (hdm v).1]
              have hL1 : ((x0 + a * (u / 7) + b * (u % 7)) % 7 + (x0 + a * (w / 7) + b * (w % 7)) % 7) % 7 =
                         (x0 + a * (u / 7) + b * (u % 7) + (x0 + a * (w / 7) + b * (w % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              have hL2 : (2 * x0 + a * ((u / 7 + w / 7) % 7) + b * ((u % 7 + w % 7) % 7)) % 7 =
                         (2 * x0 + a * (u / 7 + w / 7) + b * (u % 7 + w % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR1 : (2 * ((x0 + a * (v / 7) + b * (v % 7)) % 7)) % 7 =
                         (2 * (x0 + a * (v / 7) + b * (v % 7))) % 7 := by
                simp only [Nat.mul_mod, Nat.mod_mod]
              have hR2 : (2 * x0 + a * ((2 * (v / 7)) % 7) + b * ((2 * (v % 7)) % 7)) % 7 =
                         (2 * x0 + a * (2 * (v / 7)) + b * (2 * (v % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hm1 : x0 + a * (u / 7) + b * (u % 7) + (x0 + a * (w / 7) + b * (w % 7)) =
                         2 * x0 + a * (u / 7 + w / 7) + b * (u % 7 + w % 7) := by grind
              have hm2 : 2 * (x0 + a * (v / 7) + b * (v % 7)) =
                         2 * x0 + a * (2 * (v / 7)) + b * (2 * (v % 7)) := by grind
              rw [hL1, hm1, ← hL2, hx, hy, hR2, ← hm2, ← hR1]
            have hyF : (affPlane7 x0 y0 a b c d u % 7 + affPlane7 x0 y0 a b c d w % 7) % 7 =
                       (2 * (affPlane7 x0 y0 a b c d v % 7)) % 7 := by
              rw [(hdm u).2, (hdm w).2, (hdm v).2]
              have hL1 : ((y0 + c * (u / 7) + d * (u % 7)) % 7 + (y0 + c * (w / 7) + d * (w % 7)) % 7) % 7 =
                         (y0 + c * (u / 7) + d * (u % 7) + (y0 + c * (w / 7) + d * (w % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              have hL2 : (2 * y0 + c * ((u / 7 + w / 7) % 7) + d * ((u % 7 + w % 7) % 7)) % 7 =
                         (2 * y0 + c * (u / 7 + w / 7) + d * (u % 7 + w % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hR1 : (2 * ((y0 + c * (v / 7) + d * (v % 7)) % 7)) % 7 =
                         (2 * (y0 + c * (v / 7) + d * (v % 7))) % 7 := by
                simp only [Nat.mul_mod, Nat.mod_mod]
              have hR2 : (2 * y0 + c * ((2 * (v / 7)) % 7) + d * ((2 * (v % 7)) % 7)) % 7 =
                         (2 * y0 + c * (2 * (v / 7)) + d * (2 * (v % 7))) % 7 := by
                simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
              have hm1 : y0 + c * (u / 7) + d * (u % 7) + (y0 + c * (w / 7) + d * (w % 7)) =
                         2 * y0 + c * (u / 7 + w / 7) + d * (u % 7 + w % 7) := by grind
              have hm2 : 2 * (y0 + c * (v / 7) + d * (v % 7)) =
                         2 * y0 + c * (2 * (v / 7)) + d * (2 * (v % 7)) := by grind
              rw [hL1, hm1, ← hL2, hx, hy, hR2, ← hm2, ← hR1]
            exact hfree _ _ _ (hltF u) (hltF v) (hltF w)
              (fun h => huv (hinj u v hu hv h)) (fun h => hvw (hinj v w hv hw h)) (fun h => huw (hinj u w hu hw h))
              hxF hyF h3
          have hB'0 : B' 0 = true := by
            dsimp only [B']; unfold affPlane7; simp only [Nat.zero_div, Nat.zero_mod, Nat.mul_zero, Nat.add_zero,
              Nat.mod_eq_of_lt hx07, Nat.mod_eq_of_lt hy07]
            rw [show x0 * 7 + y0 = p0 by dsimp only [x0, y0]; rw [Nat.mul_comm]; exact Nat.div_add_mod p0 7]; exact hBp0
          have hB'7 : B' 7 = true := by
            dsimp only [B']; unfold affPlane7
            have h7d : 7 / 7 = 1 := rfl; have h7m : 7 % 7 = 0 := rfl
            simp only [h7d, h7m, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
            have hx1 : (x0 + a) % 7 = p1 / 7 := by
              dsimp only [x0, a, dx1]
              have hA : (p0 / 7 + (p1 / 7 + 7 - p0 / 7) % 7) % 7 = (p0 / 7 + (p1 / 7 + 7 - p0 / 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show p0 / 7 + (p1 / 7 + 7 - p0 / 7) = p1 / 7 + 7 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp1_lt)]
            have hy1 : (y0 + c) % 7 = p1 % 7 := by
              dsimp only [y0, c, dy1]
              have hA : (p0 % 7 + (p1 % 7 + 7 - p0 % 7) % 7) % 7 = (p0 % 7 + (p1 % 7 + 7 - p0 % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show p0 % 7 + (p1 % 7 + 7 - p0 % 7) = p1 % 7 + 7 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            rw [hx1, hy1, show p1 / 7 * 7 + p1 % 7 = p1 by rw [Nat.mul_comm]; exact Nat.div_add_mod p1 7]; exact hBp1
          have hB'1 : B' 1 = true := by
            dsimp only [B']; unfold affPlane7
            have h1d : 1 / 7 = 0 := rfl; have h1m : 1 % 7 = 1 := rfl
            simp only [h1d, h1m, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
            have hx2 : (x0 + b) % 7 = p2 / 7 := by
              dsimp only [x0, b]
              have hA : (p0 / 7 + (p2 / 7 + 7 - p0 / 7) % 7) % 7 = (p0 / 7 + (p2 / 7 + 7 - p0 / 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show p0 / 7 + (p2 / 7 + 7 - p0 / 7) = p2 / 7 + 7 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hp2_lt)]
            have hy2 : (y0 + d) % 7 = p2 % 7 := by
              dsimp only [y0, d]
              have hA : (p0 % 7 + (p2 % 7 + 7 - p0 % 7) % 7) % 7 = (p0 % 7 + (p2 % 7 + 7 - p0 % 7)) % 7 := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [hA, show p0 % 7 + (p2 % 7 + 7 - p0 % 7) = p2 % 7 + 7 by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))]
            rw [hx2, hy2, show p2 / 7 * 7 + p2 % 7 = p2 by rw [Nat.mul_comm]; exact Nat.div_add_mod p2 7]; exact hBp2
          exact checkF7Tree_sound hB'free (by omega) f7RefuteTree [0, 7, 1]
            ((1 <<< 0) ||| (1 <<< 7) ||| (1 <<< 1)) f7InitAvail (by decide)
            (fun u hu => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
              rcases hu with rfl | rfl | rfl
              · exact ⟨by decide, hB'0⟩
              · exact ⟨by decide, hB'7⟩
              · exact ⟨by decide, hB'1⟩)
            (fun i hi => by
              have hfin : ∀ j : Fin 49, ((((1 <<< 0) ||| (1 <<< 7) ||| (1 <<< 1)) >>> j.val) &&& 1 == 1) = true ↔ j.val ∈ [0, 7, 1] := by decide +kernel
              exact hfin ⟨i, hi⟩)
            (fun i hi hBi hinot => by
              have hfin : ∀ j : Fin 49, j.val ∉ ([0, 7, 1] : List Nat) → ((f7InitAvail >>> j.val) &&& 1 == 1) = false →
                  ∃ a ∈ ([0, 7, 1] : List Nat), ∃ b ∈ ([0, 7, 1] : List Nat), a ≠ b ∧
                  (((a / 7 + j.val / 7) % 7 = (2 * (b / 7)) % 7 ∧ (a % 7 + j.val % 7) % 7 = (2 * (b % 7)) % 7) ∨
                   ((a / 7 + b / 7) % 7 = (2 * (j.val / 7)) % 7 ∧ (a % 7 + b % 7) % 7 = (2 * (j.val % 7)) % 7)) := by decide +kernel
              cases h : ((f7InitAvail >>> i) &&& 1 == 1)
              · exfalso
                obtain ⟨a, ha, b, hb, hab, hcase⟩ := hfin ⟨i, hi⟩ hinot h
                have ha49 : a < 49 := by simp at ha; rcases ha with rfl | rfl | rfl <;> decide
                have hb49 : b < 49 := by simp at hb; rcases hb with rfl | rfl | rfl <;> decide
                have hBa : B' a = true := by simp at ha; rcases ha with rfl | rfl | rfl <;> assumption
                have hBb : B' b = true := by simp at hb; rcases hb with rfl | rfl | rfl <;> assumption
                have hai : a ≠ i := fun heq => hinot (heq ▸ ha)
                have hbi : b ≠ i := fun heq => hinot (heq ▸ hb)
                rcases hcase with ⟨hx, hy⟩ | ⟨hx, hy⟩
                · exact hB'free a b i ha49 hb49 hi hab hbi hai hx hy ⟨hBa, hBb, hBi⟩
                · exact hB'free a i b ha49 hi hb49 hai hbi.symm hab hx hy ⟨hBa, hBi, hBb⟩
              · rfl)
            (fun i hi hbit => by
              have hfin : ∀ j : Fin 49, ((f7InitAvail >>> j.val) &&& 1 == 1) = true → j.val ∉ [0, 7, 1] := by decide +kernel
              exact hfin ⟨i, hi⟩ hbit)
            checkF7Tree_ok

/-- **CROWN THEOREM 4D (Part 2) — ORDER-343 `Heis_3(𝔽_7)` TIGHT BRACKET `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66`:**
    Instant instantiation of Crown 4A (`heis_prog_pencil_upper_all_odd_prime`) + `plane7_r3_exact_10` (`R = 10`)
    + `heisQuadSet 7 3` (`3` is a non-square mod `7`)! -/
theorem heis3_f7_prog_bracket_49_to_66 :
    (∃ A : Nat → Bool, Prog3APFreeHeis 7 A ∧ cardRange 343 A = 49) ∧
    (∀ A : Nat → Bool, Prog3APFreeHeis 7 A → cardRange 343 A ≤ 66) := by
  refine ⟨⟨heisQuadSet 7 3, heis_prog_lower_p_sq_all_odd_prime oddField_7 (by decide) (fun u => by
    have : (u * u) % 7 = ((u % 7) * (u % 7)) % 7 := Nat.mul_mod u u 7
    rw [this]; have h7 : ∀ x : Fin 7, (x.val * x.val) % 7 ≠ 3 := by decide
    exact h7 ⟨u % 7, Nat.mod_lt u (by decide)⟩)⟩, fun A hfree => ?_⟩
  have h := heis_prog_pencil_upper_all_odd_prime (R := 10) oddField_7 plane7_r3_exact_10.2 A hfree
  simpa using h

end RothFrontier.Heisenberg
