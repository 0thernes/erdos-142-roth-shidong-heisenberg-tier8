/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Pure-Integer Zero-Mathlib Entropic Marton / PFR Core over 𝔽₂ⁿ (GGMT 2023):

ZERO logarithms, ZERO `Real`, ZERO floats, ZERO Mathlib! Every Shannon entropy inequality
is formulated and proved in EXACT `Nat` multiplicative form via `selfPowProd M w = ∏ w_i^{w_i}`
(`2^{W * H(X)} = W^W / selfPowProd M w`):

  1. Exact Pure-Integer Gibbs / KL-Divergence Inequality (`nat_gibbs_kl_nonneg`):
     `W^W * ∏ q_i^{w_i} ≤ Q^W * ∏ w_i^{w_i}` whenever `w ≪ q`.
  2. Maximum Entropy (`H(X) ≤ log₂ |supp(X)|`), Non-Negativity (`0 ≤ H(X)`),
     Subadditivity (`I(X; Y) ≥ 0`), and **Strong Submodularity (`I(X; Z | Y) ≥ 0`)**:
     `selfPow(X, Y) * selfPow(Y, Z) ≤ selfPow(Y) * selfPow(X, Y, Z)`.
  3. Data Processing (`H(f(X)) ≤ H(X)`) and Bijection Invariance (`H(σ(X)) = H(X)`).
  4. Exact Ruzsa Entropy Distance Non-Negativity (`d[X; Y] ≥ 0`) and
     **Entropic Ruzsa Triangle Inequality (`H(X ⊕ Z) + H(Y) ≤ H(X ⊕ Y) + H(Y ⊕ Z)`)**
     for ALL independent distributions `X, Y, Z` on `𝔽₂ⁿ` (all `n : Nat`)!
  5. **GGMT (2023) 4-Variable Marton Fibring Submodularity Inequality** on `(𝔽₂ⁿ)^4`:
     For `X₁, X₂ ~ u` and `Y₁, Y₂ ~ v` independent, with `U₀ = X₁ ⊕ X₂`, `W₀ = X₁ ⊕ Y₁`,
     `S = X₁ ⊕ X₂ ⊕ Y₁ ⊕ Y₂`:
     `H(U₀, W₀, S) + H(S) ≤ H(X₁ ⊕ X₂) + H(Y₁ ⊕ Y₂) + 2 H(X₁ ⊕ Y₁)` in exact `Nat` form!
  6. Combinatorial-to-Entropic Marton Bridge (`|A ⊕ A| ≤ K |A| ⇒ 2^{d[U_A; U_A]} ≤ K`),
     Zero-Doubling Coset Characterization (`|A ⊕ A| = |A| ↔` affine subspace of `𝔽₂ⁿ`),
     and **Sharp Freiman–Marton `3/2` Subgroup Closure on `𝔽₂ⁿ`**:
     `2 * |A ⊕ A| < 3 * |A| ⇒ H := A ⊕ A` is a subgroup of `𝔽₂ⁿ` with `A ⊆ a₀ ⊕ H`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import RothFrontier.FinSumCore

namespace RothFrontier.MartonPFREntropicF2

open RothFrontier.FinSumCore

/-! ### Section 1 — Pure-`Nat` Sum & Product Algebra (with Indicator-Swap Bijections) -/

theorem sumNat_zero (N : Nat) : sumNat N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ k ih => simp [sumNat, ih]

theorem sumNat_add (N : Nat) (f g : Nat → Nat) :
    sumNat N (fun i => f i + g i) = sumNat N f + sumNat N g := by
  induction N with | zero => rfl | succ k ih => simp only [sumNat, ih]; omega

theorem sumNat_mul_left (N c : Nat) (f : Nat → Nat) :
    sumNat N (fun i => c * f i) = c * sumNat N f := by
  induction N with | zero => simp [sumNat] | succ k ih => simp only [sumNat, ih, Nat.mul_add]

theorem sumNat_mul_right (N : Nat) (f : Nat → Nat) (c : Nat) :
    sumNat N (fun i => f i * c) = sumNat N f * c := by
  induction N with | zero => simp [sumNat] | succ k ih => simp only [sumNat, ih, Nat.add_mul]

theorem sumNat_congr (N : Nat) (f g : Nat → Nat) (h : ∀ i, i < N → f i = g i) :
    sumNat N f = sumNat N g := by
  induction N with | zero => rfl | succ k ih => simp only [sumNat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumNat_le (N : Nat) (f g : Nat → Nat) (h : ∀ i, i < N → f i ≤ g i) :
    sumNat N f ≤ sumNat N g := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumNat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumNat_swap (M N : Nat) (F : Nat → Nat → Nat) :
    sumNat M (fun i => sumNat N (fun j => F i j)) =
    sumNat N (fun j => sumNat M (fun i => F i j)) := by
  induction M with
  | zero => simp only [sumNat]; exact (sumNat_zero N).symm
  | succ m ih => simp only [sumNat, ih, ← sumNat_add]

theorem sumNat_ite_eq (N k : Nat) (hk : k < N) (v : Nat) :
    sumNat N (fun i => if i = k then v else 0) = v := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumNat k (fun i => if i = k then v else 0) = 0 := by
        rw [sumNat_congr k _ (fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi])]; exact sumNat_zero k
      simp [hz]
    · simp [show m ≠ k by omega, ih (by omega)]

theorem sumNat_le_of_mem (N k : Nat) (hk : k < N) (f : Nat → Nat) :
    f k ≤ sumNat N f := by
  have h : sumNat N (fun i => if i = k then f k else 0) ≤ sumNat N f := by
    apply sumNat_le; intro i _
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  rwa [sumNat_ite_eq N k hk (f k)] at h

theorem sumNat_bijection (N : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < N → σ i < N) (hτ : ∀ j, j < N → τ j < N)
    (hτσ : ∀ i, i < N → τ (σ i) = i) (hστ : ∀ j, j < N → σ (τ j) = j)
    (f : Nat → Nat) :
    sumNat N (fun i => f (σ i)) = sumNat N f := by
  calc sumNat N (fun i => f (σ i))
      = sumNat N (fun i => sumNat N (fun j => if σ i = j then f j else 0)) := by
          apply sumNat_congr; intro i hi
          rw [sumNat_congr N _ (fun j => if j = σ i then f (σ i) else 0) (fun j _ => by
            by_cases h : j = σ i
            · subst h; simp
            · simp [h, show σ i ≠ j from fun e => h e.symm])]
          exact (sumNat_ite_eq N (σ i) (hσ i hi) (f (σ i))).symm
    _ = sumNat N (fun j => sumNat N (fun i => if σ i = j then f j else 0)) := sumNat_swap N N _
    _ = sumNat N (fun j => sumNat N (fun i => if i = τ j then f j else 0)) := by
          apply sumNat_congr; intro j hj; apply sumNat_congr; intro i hi
          by_cases h : i = τ j
          · simp only [h, hστ j hj, ↓reduceIte]
          · have h2 : σ i ≠ j := fun e => h (by rw [← e, hτσ i hi])
            simp only [h, h2, ↓reduceIte]
    _ = sumNat N f := by
          apply sumNat_congr; intro j hj; exact sumNat_ite_eq N (τ j) (hτ j hj) (f j)

theorem sumNat_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun t => f (a + t)) := by
  induction b with
  | zero => simp [sumNat]
  | succ d ih => rw [Nat.add_succ, sumNat, sumNat, ih]; omega

theorem sumNat_mul_base (M N : Nat) (f : Nat → Nat) :
    sumNat (M * N) f = sumNat M (fun q => sumNat N (fun r => f (q * N + r))) := by
  induction M with
  | zero => simp [sumNat]
  | succ m ih => rw [Nat.add_mul, Nat.one_mul, sumNat_split, ih, sumNat]

theorem prodNat_one (N : Nat) : prodNat N (fun _ => 1) = 1 := by
  induction N with | zero => rfl | succ k ih => simp [prodNat, ih]

theorem prodNat_mul (N : Nat) (f g : Nat → Nat) :
    prodNat N (fun i => f i * g i) = prodNat N f * prodNat N g := by
  induction N with
  | zero => simp [prodNat]
  | succ k ih =>
    simp only [prodNat, ih]
    calc prodNat k f * prodNat k g * (f k * g k)
        = prodNat k f * (prodNat k g * f k) * g k := by rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (prodNat k g)]
      _ = prodNat k f * (f k * prodNat k g) * g k := by rw [Nat.mul_comm (prodNat k g) (f k)]
      _ = prodNat k f * f k * (prodNat k g * g k) := by rw [← Nat.mul_assoc, Nat.mul_assoc]

theorem prodNat_pow (N e : Nat) (f : Nat → Nat) :
    prodNat N (fun i => (f i) ^ e) = (prodNat N f) ^ e := by
  induction N with
  | zero => simp [prodNat]
  | succ k ih => simp only [prodNat, ih, Nat.mul_pow]

theorem prodNat_base_pow (N b : Nat) (e : Nat → Nat) :
    prodNat N (fun i => b ^ (e i)) = b ^ (sumNat N e) := by
  induction N with
  | zero => simp [prodNat, sumNat]
  | succ k ih => simp only [prodNat, sumNat, ih, Nat.pow_add]

theorem prodNat_congr (N : Nat) (f g : Nat → Nat) (h : ∀ i, i < N → f i = g i) :
    prodNat N f = prodNat N g := by
  induction N with | zero => rfl | succ k ih => simp only [prodNat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem prodNat_le (N : Nat) (f g : Nat → Nat) (h : ∀ i, i < N → f i ≤ g i) :
    prodNat N f ≤ prodNat N g := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ k ih => simp only [prodNat]; exact Nat.mul_le_mul (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prodNat_pos (N : Nat) (f : Nat → Nat) (h : ∀ i, i < N → 0 < f i) :
    0 < prodNat N f := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ k ih => simp only [prodNat]; exact Nat.mul_pos (ih (fun i hi => h i (by omega))) (h k (by omega))

theorem prodNat_swap (M N : Nat) (F : Nat → Nat → Nat) :
    prodNat M (fun i => prodNat N (fun j => F i j)) =
    prodNat N (fun j => prodNat M (fun i => F i j)) := by
  induction M with
  | zero => simp only [prodNat]; exact (prodNat_one N).symm
  | succ m ih => simp only [prodNat, ih, ← prodNat_mul]

theorem prodNat_ite_eq (N k : Nat) (hk : k < N) (v : Nat) :
    prodNat N (fun i => if i = k then v else 1) = v := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [prodNat]
    by_cases hkm : k = m
    · subst hkm
      have h1 : prodNat k (fun i => if i = k then v else 1) = 1 := by
        rw [prodNat_congr k _ (fun _ => 1) (fun i hi => by simp [Nat.ne_of_lt hi])]; exact prodNat_one k
      simp [h1]
    · simp [show m ≠ k by omega, ih (by omega)]

theorem prodNat_bijection (N : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < N → σ i < N) (hτ : ∀ j, j < N → τ j < N)
    (hτσ : ∀ i, i < N → τ (σ i) = i) (hστ : ∀ j, j < N → σ (τ j) = j)
    (f : Nat → Nat) :
    prodNat N (fun i => f (σ i)) = prodNat N f := by
  calc prodNat N (fun i => f (σ i))
      = prodNat N (fun i => prodNat N (fun j => if σ i = j then f j else 1)) := by
          apply prodNat_congr; intro i hi
          rw [prodNat_congr N _ (fun j => if j = σ i then f (σ i) else 1) (fun j _ => by
            by_cases h : j = σ i
            · subst h; simp
            · simp [h, show σ i ≠ j from fun e => h e.symm])]
          exact (prodNat_ite_eq N (σ i) (hσ i hi) (f (σ i))).symm
    _ = prodNat N (fun j => prodNat N (fun i => if σ i = j then f j else 1)) := prodNat_swap N N _
    _ = prodNat N (fun j => prodNat N (fun i => if i = τ j then f j else 1)) := by
          apply prodNat_congr; intro j hj; apply prodNat_congr; intro i hi
          by_cases h : i = τ j
          · simp only [h, hστ j hj, ↓reduceIte]
          · have h2 : σ i ≠ j := fun e => h (by rw [← e, hτσ i hi])
            simp only [h, h2, ↓reduceIte]
    _ = prodNat N f := by
          apply prodNat_congr; intro j hj; exact prodNat_ite_eq N (τ j) (hτ j hj) (f j)

theorem prodNat_split (a b : Nat) (f : Nat → Nat) :
    prodNat (a + b) f = prodNat a f * prodNat b (fun t => f (a + t)) := by
  induction b with
  | zero => simp [prodNat]
  | succ d ih => rw [Nat.add_succ, prodNat, prodNat, ih, Nat.mul_assoc]

theorem prodNat_mul_base (M N : Nat) (f : Nat → Nat) :
    prodNat (M * N) f = prodNat M (fun q => prodNat N (fun r => f (q * N + r))) := by
  induction M with
  | zero => simp [prodNat]
  | succ m ih => rw [Nat.add_mul, Nat.one_mul, prodNat_split, ih, prodNat]

theorem dvd_prodNat_of_mem (N k : Nat) (hk : k < N) (f : Nat → Nat) :
    f k ∣ prodNat N f := by
  induction N with
  | zero => omega
  | succ m ih =>
    simp only [prodNat]
    by_cases hkm : k = m
    · subst hkm; exact Nat.dvd_mul_left (f k) _
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) (f m)

/-! ### Section 2 — Pure-Integer Shannon Entropy, Gibbs KL Inequality & Strong Submodularity -/

/-- Exact multiplicative negentropy factor `∏_{i < M} w(i)^{w(i)}` (`2^{W H(X)} = W^W / selfPowProd M w`). -/
def selfPowProd (M : Nat) (w : Nat → Nat) : Nat :=
  prodNat M (fun i => (w i) ^ (w i))

/-- Support cardinality `|{i < M : w i > 0}|`. -/
def supportCard (M : Nat) (w : Nat → Nat) : Nat :=
  sumNat M (fun i => if w i = 0 then 0 else 1)

theorem selfPowProd_pos (M : Nat) (w : Nat → Nat) : 0 < selfPowProd M w := by
  apply prodNat_pos; intro i _
  by_cases h : w i = 0
  · rw [h]; decide
  · exact Nat.pow_pos (by omega)

/-- Build the `(w_i, v_i)` weighted-AM-GM list from `[0, M)`. -/
def mkWVList : Nat → (Nat → Nat) → (Nat → Nat) → List (Nat × Nat)
  | 0, _, _ => []
  | m + 1, w, v => (w m, v m) :: mkWVList m w v

theorem sumW_mkWVList (M : Nat) (w v : Nat → Nat) :
    sumW (mkWVList M w v) = sumNat M w := by
  induction M with | zero => rfl | succ k ih => simp only [mkWVList, sumW, sumNat, ih]; omega

theorem sumWV_mkWVList (M : Nat) (w v : Nat → Nat) :
    sumWV (mkWVList M w v) = sumNat M (fun i => w i * v i) := by
  induction M with | zero => rfl | succ k ih => simp only [mkWVList, sumWV, sumNat, ih]; omega

theorem prodVPowW_mkWVList (M : Nat) (w v : Nat → Nat) :
    prodVPowW (mkWVList M w v) = prodNat M (fun i => (v i) ^ (w i)) := by
  induction M with | zero => rfl | succ k ih => simp only [mkWVList, prodVPowW, prodNat, ih, Nat.mul_comm]

/-- **FUNDAMENTAL PURE-INTEGER GIBBS / KL-DIVERGENCE INEQUALITY (ZERO LOGARITHMS):**
    For ALL `M` and ALL `w, q : Nat → Nat` (even if `q i = 0` when `w i > 0`! Holds unconditionally!):
    `(∑ w_i)^(∑ w_i) * ∏ q_i^{w_i} ≤ (∑ q_i)^(∑ w_i) * ∏ w_i^{w_i}`. -/
theorem nat_gibbs_kl_nonneg (M : Nat) (w q : Nat → Nat) :
    (sumNat M w) ^ (sumNat M w) * prodNat M (fun i => (q i) ^ (w i))
    ≤ (sumNat M q) ^ (sumNat M w) * selfPowProd M w := by
  let P := prodNat M (fun i => if w i = 0 then 1 else w i)
  have hP_pos : 0 < P := prodNat_pos M _ (fun i _ => by split <;> omega)
  let v : Nat → Nat := fun i => if w i = 0 then 0 else (P / w i) * q i
  have hdiv : ∀ i, i < M → w i ≠ 0 → w i * (P / w i) = P := by
    intro i hi hne
    have hdvd : (if w i = 0 then 1 else w i) ∣ P := dvd_prodNat_of_mem M i hi _
    simp only [hne, ↓reduceIte] at hdvd
    exact Nat.mul_div_cancel' hdvd
  have hAMGM := nat_weighted_am_gm (mkWVList M w v)
  rw [sumW_mkWVList, sumWV_mkWVList, prodVPowW_mkWVList] at hAMGM
  have hsum_le : sumNat M (fun i => w i * v i) ≤ P * sumNat M q := by
    rw [← sumNat_mul_left]
    apply sumNat_le; intro i hi
    dsimp only [v]
    by_cases h0 : w i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← Nat.mul_assoc, hdiv i hi h0]
      exact Nat.le_refl _
  have hprod_eq : prodNat M (fun i => (v i) ^ (w i)) * selfPowProd M w
                = P ^ (sumNat M w) * prodNat M (fun i => (q i) ^ (w i)) := by
    unfold selfPowProd
    rw [← prodNat_mul, ← prodNat_base_pow, ← prodNat_mul]
    apply prodNat_congr; intro i hi
    dsimp only [v]
    by_cases h0 : w i = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      congr 1
      calc (P / w i) * q i * w i = (w i * (P / w i)) * q i := by grind
        _ = P * q i := by rw [hdiv i hi h0]
  have hmul : P ^ (sumNat M w) * ((sumNat M w) ^ (sumNat M w) * prodNat M (fun i => (q i) ^ (w i)))
            ≤ P ^ (sumNat M w) * ((sumNat M q) ^ (sumNat M w) * selfPowProd M w) := by
    calc P ^ (sumNat M w) * ((sumNat M w) ^ (sumNat M w) * prodNat M (fun i => (q i) ^ (w i)))
        = (sumNat M w) ^ (sumNat M w) * (P ^ (sumNat M w) * prodNat M (fun i => (q i) ^ (w i))) := by
            rw [Nat.mul_left_comm]
      _ = ((sumNat M w) ^ (sumNat M w) * prodNat M (fun i => (v i) ^ (w i))) * selfPowProd M w := by
            rw [← hprod_eq, Nat.mul_assoc]
      _ ≤ (sumNat M (fun i => w i * v i)) ^ (sumNat M w) * selfPowProd M w :=
            Nat.mul_le_mul_right _ hAMGM
      _ ≤ (P * sumNat M q) ^ (sumNat M w) * selfPowProd M w :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsum_le _)
      _ = P ^ (sumNat M w) * ((sumNat M q) ^ (sumNat M w) * selfPowProd M w) := by
            rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hP_pos)

/-- **Maximum Entropy (`H(X) ≤ log₂ |supp(X)|`):**
    `W^W ≤ |supp(w)|^W * ∏ w_i^{w_i}`. -/
theorem shannon_max_entropy (M : Nat) (w : Nat → Nat) :
    (sumNat M w) ^ (sumNat M w) ≤ (supportCard M w) ^ (sumNat M w) * selfPowProd M w := by
  have hg := nat_gibbs_kl_nonneg M w (fun i => if w i = 0 then 0 else 1)
  have h1 : prodNat M (fun i => (if w i = 0 then 0 else 1) ^ (w i)) = 1 := by
    rw [prodNat_congr M _ (fun _ => 1) (fun i _ => by
      by_cases h : w i = 0
      · simp [h]
      · simp [h])]
    exact prodNat_one M
  rw [h1, Nat.mul_one] at hg
  exact hg

/-- **Non-Negativity of Entropy (`0 ≤ H(X)`):** `∏ w_i^{w_i} ≤ W^W`. -/
theorem shannon_entropy_nonneg (M : Nat) (w : Nat → Nat) :
    selfPowProd M w ≤ (sumNat M w) ^ (sumNat M w) := by
  unfold selfPowProd
  rw [← prodNat_base_pow]
  exact prodNat_le M _ _ (fun i hi => Nat.pow_le_pow_left (sumNat_le_of_mem M i hi w) (w i))

/-- 2D joint negentropy `∏_{x<M} ∏_{y<N} w(x,y)^{w(x,y)}`. -/
def selfPow2 (M N : Nat) (w : Nat → Nat → Nat) : Nat :=
  prodNat M (fun x => prodNat N (fun y => (w x y) ^ (w x y)))

/-- 3D joint negentropy `∏_{x<A} ∏_{y<B} ∏_{z<C} w(x,y,z)^{w(x,y,z)}`. -/
def selfPow3 (A B C : Nat) (w : Nat → Nat → Nat → Nat) : Nat :=
  prodNat A (fun x => prodNat B (fun y => prodNat C (fun z => (w x y z) ^ (w x y z))))

/-- **SHANNON SUBADDITIVITY / NON-NEGATIVE MUTUAL INFORMATION (`I(X; Y) ≥ 0`, `H(X, Y) ≤ H(X) + H(Y)`):**
    `selfPow(X) * selfPow(Y) ≤ W^W * selfPow(X, Y)`. -/
theorem shannon_subadditivity (M N : Nat) (w : Nat → Nat → Nat) :
    let wx (x : Nat) := sumNat N (fun y => w x y)
    let wy (y : Nat) := sumNat M (fun x => w x y)
    let W := sumNat M wx
    selfPowProd M wx * selfPowProd N wy ≤ W ^ W * selfPow2 M N w := by
  intro wx wy W
  by_cases hN0 : N = 0
  · subst hN0
    have hwx0 : ∀ x, wx x = 0 := fun _ => rfl
    have hW0 : W = 0 := by dsimp only [W]; rw [sumNat_congr M wx (fun _ => 0) (fun x _ => hwx0 x)]; exact sumNat_zero M
    have hsx : selfPowProd M wx = 1 := by
      unfold selfPowProd; rw [prodNat_congr M _ (fun _ => 1) (fun x _ => by rw [hwx0 x])]; exact prodNat_one M
    have h2 : selfPow2 M 0 w = 1 := by unfold selfPow2; exact prodNat_one M
    rw [hW0, hsx, h2]; simp [selfPowProd, prodNat]
  · have hN_pos : 0 < N := by omega
    let wf : Nat → Nat := fun idx => w (idx / N) (idx % N)
    let qf : Nat → Nat := fun idx => wx (idx / N) * wy (idx % N)
    have hdiv_mod : ∀ x y, y < N → (x * N + y) / N = x ∧ (x * N + y) % N = y := fun x y hy =>
      ⟨by rw [Nat.mul_comm, Nat.mul_add_div hN_pos, Nat.div_eq_of_lt hy, Nat.add_zero],
       by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
    have hsumW : sumNat (M * N) wf = W := by
      rw [sumNat_mul_base]; apply sumNat_congr; intro x _
      apply sumNat_congr; intro y hy; dsimp only [wf]; rw [(hdiv_mod x y hy).1, (hdiv_mod x y hy).2]
    have hsumY : sumNat N wy = W := by
      dsimp only [W, wx, wy]; exact (sumNat_swap M N w).symm
    have hsumQ : sumNat (M * N) qf = W * W := by
      rw [sumNat_mul_base]
      have h1 : sumNat M (fun x => sumNat N (fun y => qf (x * N + y)))
              = sumNat M (fun x => wx x * sumNat N wy) := by
        apply sumNat_congr; intro x _
        rw [← sumNat_mul_left]; apply sumNat_congr; intro y hy
        dsimp only [qf]; rw [(hdiv_mod x y hy).1, (hdiv_mod x y hy).2]
      rw [h1, hsumY, sumNat_mul_right]
    have hselfW : selfPowProd (M * N) wf = selfPow2 M N w := by
      unfold selfPowProd selfPow2; rw [prodNat_mul_base]
      apply prodNat_congr; intro x _; apply prodNat_congr; intro y hy
      dsimp only [wf]; rw [(hdiv_mod x y hy).1, (hdiv_mod x y hy).2]
    have hprodQ : prodNat (M * N) (fun idx => (qf idx) ^ (wf idx))
                = selfPowProd M wx * selfPowProd N wy := by
      rw [prodNat_mul_base]
      have h1 : prodNat M (fun x => prodNat N (fun y => (qf (x * N + y)) ^ (wf (x * N + y))))
              = prodNat M (fun x => prodNat N (fun y => (wx x) ^ (w x y) * (wy y) ^ (w x y))) := by
        apply prodNat_congr; intro x _; apply prodNat_congr; intro y hy
        dsimp only [qf, wf]; rw [(hdiv_mod x y hy).1, (hdiv_mod x y hy).2, Nat.mul_pow]
      rw [h1]
      have h2 : prodNat M (fun x => prodNat N (fun y => (wx x) ^ (w x y) * (wy y) ^ (w x y)))
              = prodNat M (fun x => (wx x) ^ (wx x) * prodNat N (fun y => (wy y) ^ (w x y))) := by
        apply prodNat_congr; intro x _; rw [prodNat_mul, prodNat_base_pow]
      rw [h2, prodNat_mul, prodNat_swap]
      congr 1
      apply prodNat_congr; intro y _; exact prodNat_base_pow M (wy y) (fun x => w x y)
    have hg := nat_gibbs_kl_nonneg (M * N) wf qf
    rw [hsumW, hsumQ, hselfW, hprodQ, Nat.mul_pow, Nat.mul_assoc] at hg
    by_cases hW0 : W = 0
    · rw [hW0] at hg ⊢; simpa [Nat.pow_zero] using hg
    · exact Nat.le_of_mul_le_mul_left hg (Nat.pow_pos (by omega : 0 < W))

/-- **SHANNON STRONG SUBMODULARITY (`I(X; Z | Y) ≥ 0`, `H(X, Y, Z) + H(Y) ≤ H(X, Y) + H(Y, Z)`):**
    For EVERY 3-variable finite distribution `w` on `[0, A) × [0, B) × [0, C)`:
    `selfPow2 A B wXY * selfPow2 B C wYZ ≤ selfPowProd B wY * selfPow3 A B C w`. -/
theorem shannon_strong_submodularity (A B C : Nat) (w : Nat → Nat → Nat → Nat) :
    let wXY (x y : Nat) := sumNat C (fun z => w x y z)
    let wYZ (y z : Nat) := sumNat A (fun x => w x y z)
    let wY (y : Nat) := sumNat A (fun x => wXY x y)
    selfPow2 A B wXY * selfPow2 B C wYZ ≤ selfPowProd B wY * selfPow3 A B C w := by
  intro wXY wYZ wY
  have hslice : ∀ y, y < B →
      selfPowProd A (fun x => wXY x y) * selfPowProd C (fun z => wYZ y z)
      ≤ (wY y) ^ (wY y) * selfPow2 A C (fun x z => w x y z) := by
    intro y _
    exact shannon_subadditivity A C (fun x z => w x y z)
  have hprod := prodNat_le B _ _ hslice
  rw [prodNat_mul, prodNat_mul] at hprod
  have hXY : prodNat B (fun y => selfPowProd A (fun x => wXY x y)) = selfPow2 A B wXY := by
    unfold selfPowProd selfPow2; exact prodNat_swap B A _
  have hYZ : prodNat B (fun y => selfPowProd C (fun z => wYZ y z)) = selfPow2 B C wYZ := rfl
  have hXYZ : prodNat B (fun y => selfPow2 A C (fun x z => w x y z)) = selfPow3 A B C w := by
    unfold selfPow2 selfPow3; exact prodNat_swap B A _
  rwa [hXY, hYZ, hXYZ] at hprod

/-- **SHANNON DATA PROCESSING INEQUALITY (`H(f(X)) ≤ H(X)`):**
    For any map `f : [0, M) → [0, K)`, pushing forward `w` to `push y = ∑_{x: f x = y} w x`:
    `selfPowProd M w ≤ selfPowProd K (push)`. -/
theorem shannon_data_processing (M K : Nat) (w : Nat → Nat) (f : Nat → Nat)
    (hf : ∀ x, x < M → f x < K) :
    let push (y : Nat) := sumNat M (fun x => if f x = y then w x else 0)
    selfPowProd M w ≤ selfPowProd K push := by
  intro push
  have hle : ∀ x, x < M → w x ≤ push (f x) := by
    intro x hx
    have h1 := sumNat_le_of_mem M x hx (fun i => if f i = f x then w i else 0)
    simp only [↓reduceIte] at h1; exact h1
  have hstep1 : selfPowProd M w ≤ prodNat M (fun x => (push (f x)) ^ (w x)) :=
    prodNat_le M _ _ (fun x hx => Nat.pow_le_pow_left (hle x hx) (w x))
  have hstep2 : prodNat M (fun x => (push (f x)) ^ (w x)) = selfPowProd K push := by
    calc prodNat M (fun x => (push (f x)) ^ (w x))
        = prodNat M (fun x => prodNat K (fun y => if y = f x then (push y) ^ (w x) else 1)) := by
            apply prodNat_congr; intro x hx
            rw [prodNat_congr K _ (fun y => if y = f x then (push (f x)) ^ (w x) else 1) (fun y _ => by
              by_cases h : y = f x
              · subst h; simp
              · simp [h])]
            exact (prodNat_ite_eq K (f x) (hf x hx) _).symm
      _ = prodNat K (fun y => prodNat M (fun x => if y = f x then (push y) ^ (w x) else 1)) := prodNat_swap M K _
      _ = prodNat K (fun y => prodNat M (fun x => (push y) ^ (if f x = y then w x else 0))) := by
            apply prodNat_congr; intro y _; apply prodNat_congr; intro x _
            by_cases h : f x = y
            · subst h; simp
            · simp [h, show y ≠ f x from fun e => h e.symm]
      _ = selfPowProd K push := by
            unfold selfPowProd; apply prodNat_congr; intro y _; exact prodNat_base_pow M (push y) _
  rwa [hstep2] at hstep1

/-! ### Section 3 — Exact `𝔽₂ⁿ` Group Algebra (`Nat.xor`), Ruzsa Distance & Triangle Inequality -/

/-- Closure of `[0, 2^n)` under `Nat.xor`. -/
theorem xor_lt_two_pow (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) : x ^^^ y < 2 ^ n :=
  Nat.xor_lt_two_pow (n := n) (x := x) (y := y) hx hy

theorem xor_self_zero (x : Nat) : x ^^^ x = 0 := Nat.xor_self x
theorem xor_zero_right (x : Nat) : x ^^^ 0 = x := Nat.xor_zero x
theorem xor_zero_left (x : Nat) : 0 ^^^ x = x := Nat.zero_xor x
theorem xor_comm_f2 (x y : Nat) : x ^^^ y = y ^^^ x := Nat.xor_comm x y
theorem xor_assoc_f2 (x y z : Nat) : (x ^^^ y) ^^^ z = x ^^^ (y ^^^ z) := Nat.xor_assoc x y z
theorem xor_cancel_right (x y : Nat) : (x ^^^ y) ^^^ y = x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
theorem xor_cancel_left (x y : Nat) : x ^^^ (x ^^^ y) = y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- Bijection invariance of `sumNat (2^n)` under XOR translation `x ↦ x ^^^ a`. -/
theorem sumNat_xor_shift (n a : Nat) (ha : a < 2 ^ n) (f : Nat → Nat) :
    sumNat (2 ^ n) (fun x => f (x ^^^ a)) = sumNat (2 ^ n) f :=
  sumNat_bijection (2 ^ n) (fun x => x ^^^ a) (fun x => x ^^^ a)
    (fun x hx => xor_lt_two_pow n x a hx ha)
    (fun x hx => xor_lt_two_pow n x a hx ha)
    (fun x _ => xor_cancel_right x a)
    (fun x _ => xor_cancel_right x a) f

/-- Bijection invariance of `prodNat (2^n)` under XOR translation `x ↦ x ^^^ a`. -/
theorem prodNat_xor_shift (n a : Nat) (ha : a < 2 ^ n) (f : Nat → Nat) :
    prodNat (2 ^ n) (fun x => f (x ^^^ a)) = prodNat (2 ^ n) f :=
  prodNat_bijection (2 ^ n) (fun x => x ^^^ a) (fun x => x ^^^ a)
    (fun x hx => xor_lt_two_pow n x a hx ha)
    (fun x hx => xor_lt_two_pow n x a hx ha)
    (fun x _ => xor_cancel_right x a)
    (fun x _ => xor_cancel_right x a) f

/-- Exact XOR convolution (weight distribution of `X ⊕ Y` on `𝔽₂ⁿ`). -/
def xorConv (n : Nat) (u v : Nat → Nat) (s : Nat) : Nat :=
  sumNat (2 ^ n) (fun x => u x * v (x ^^^ s))

theorem sumNat_xorConv (n : Nat) (u v : Nat → Nat) :
    sumNat (2 ^ n) (xorConv n u v) = sumNat (2 ^ n) u * sumNat (2 ^ n) v := by
  unfold xorConv
  rw [sumNat_swap]
  have h1 : sumNat (2 ^ n) (fun x => sumNat (2 ^ n) (fun s => u x * v (x ^^^ s)))
          = sumNat (2 ^ n) (fun x => u x * sumNat (2 ^ n) v) := by
    apply sumNat_congr; intro x hx
    rw [sumNat_mul_left]
    congr 1
    have hcomm : sumNat (2 ^ n) (fun s => v (x ^^^ s)) = sumNat (2 ^ n) (fun s => v (s ^^^ x)) :=
      sumNat_congr (2 ^ n) _ _ (fun s _ => by rw [xor_comm_f2])
    rw [hcomm, sumNat_xor_shift n x hx v]
  rw [h1, sumNat_mul_right]

theorem xorConv_comm (n : Nat) (u v : Nat → Nat) (s : Nat) (hs : s < 2 ^ n) :
    xorConv n u v s = xorConv n v u s := by
  unfold xorConv
  calc sumNat (2 ^ n) (fun x => u x * v (x ^^^ s))
      = sumNat (2 ^ n) (fun y => u (y ^^^ s) * v ((y ^^^ s) ^^^ s)) :=
          (sumNat_xor_shift n s hs (fun x => u x * v (x ^^^ s))).symm
    _ = sumNat (2 ^ n) (fun y => v y * u (y ^^^ s)) := by
          apply sumNat_congr; intro y _; rw [xor_cancel_right, Nat.mul_comm]

/-- Helper: scaling a weight distribution `w` by a constant factor `c` multiplies `selfPowProd` by `c^(c * W) * (selfPowProd)^c`. -/
theorem selfPowProd_scale (M c : Nat) (w : Nat → Nat) :
    selfPowProd M (fun i => c * w i) = c ^ (c * sumNat M w) * (selfPowProd M w) ^ c := by
  unfold selfPowProd
  have h1 : prodNat M (fun i => (c * w i) ^ (c * w i))
          = prodNat M (fun i => c ^ (c * w i) * ((w i) ^ (w i)) ^ c) := by
    apply prodNat_congr; intro i _
    rw [Nat.mul_pow]; congr 1; rw [Nat.mul_comm c (w i), Nat.pow_mul]
  rw [h1, prodNat_mul, prodNat_base_pow, sumNat_mul_left, prodNat_pow]

/-- Helper: independent product `selfPow2` identity `selfPow2(X, Y) = selfPow(X)^V * selfPow(Y)^U`. -/
theorem selfPow2_indep (M N : Nat) (u v : Nat → Nat) :
    selfPow2 M N (fun x y => u x * v y)
    = (selfPowProd M u) ^ (sumNat N v) * (selfPowProd N v) ^ (sumNat M u) := by
  unfold selfPow2 selfPowProd
  have h1 : prodNat M (fun x => prodNat N (fun y => (u x * v y) ^ (u x * v y)))
          = prodNat M (fun x => prodNat N (fun y => ((u x) ^ (u x)) ^ (v y) * ((v y) ^ (v y)) ^ (u x))) := by
    apply prodNat_congr; intro x _; apply prodNat_congr; intro y _
    rw [Nat.mul_pow, ← Nat.pow_mul (u x) (u x) (v y), Nat.mul_comm (u x) (v y), ← Nat.pow_mul (v y) (v y) (u x)]
  rw [h1]
  have h2 : prodNat M (fun x => prodNat N (fun y => ((u x) ^ (u x)) ^ (v y) * ((v y) ^ (v y)) ^ (u x)))
          = prodNat M (fun x => ((u x) ^ (u x)) ^ (sumNat N v) * (prodNat N (fun y => (v y) ^ (v y))) ^ (u x)) := by
    apply prodNat_congr; intro x _
    rw [prodNat_mul, prodNat_base_pow, prodNat_pow]
  rw [h2, prodNat_mul, prodNat_pow, prodNat_base_pow]

/-- **ENTROPIC RUZSA DISTANCE NON-NEGATIVITY ON `𝔽₂ⁿ` (`d[X; Y] ≥ 0`, i.e., `2 H(X ⊕ Y) ≥ H(X) + H(Y)`):**
    For ALL `n` and ALL weight distributions `u, v` on `𝔽₂ⁿ` (`U = ∑ u`, `V = ∑ v`):
    `(selfPow(X ⊕ Y))^2 ≤ U^(U*V) * V^(U*V) * selfPow(X)^V * selfPow(Y)^U`. -/
theorem ruzsa_entropy_dist_nonneg_f2 (n : Nat) (u v : Nat → Nat) :
    let U := sumNat (2 ^ n) u
    let V := sumNat (2 ^ n) v
    (selfPowProd (2 ^ n) (xorConv n u v)) ^ 2
    ≤ U ^ (U * V) * V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V * (selfPowProd (2 ^ n) v) ^ U := by
  intro U V
  -- Apply `shannon_subadditivity` to the joint distribution `w(s, y) = u(s ^^^ y) * v(y)` of `(X ⊕ Y, Y)`!
  let w : Nat → Nat → Nat := fun s y => u (s ^^^ y) * v y
  have hsub := shannon_subadditivity (2 ^ n) (2 ^ n) w
  have hwx : ∀ s, s < 2 ^ n → sumNat (2 ^ n) (fun y => w s y) = xorConv n u v s := by
    intro s hs; dsimp only [w]
    rw [xorConv_comm n u v s hs]; unfold xorConv
    apply sumNat_congr; intro y _; rw [xor_comm_f2, Nat.mul_comm]
  have hwy : ∀ y, y < 2 ^ n → sumNat (2 ^ n) (fun s => w s y) = U * v y := by
    intro y hy; dsimp only [w]
    rw [sumNat_mul_right, sumNat_xor_shift n y hy u]
  have hW : sumNat (2 ^ n) (fun s => sumNat (2 ^ n) (fun y => w s y)) = U * V := by
    rw [sumNat_congr (2 ^ n) _ (xorConv n u v) hwx, sumNat_xorConv]
  have h2 : selfPow2 (2 ^ n) (2 ^ n) w = (selfPowProd (2 ^ n) u) ^ V * (selfPowProd (2 ^ n) v) ^ U := by
    unfold selfPow2
    rw [prodNat_swap]
    have hshift : prodNat (2 ^ n) (fun y => prodNat (2 ^ n) (fun s => (u (s ^^^ y) * v y) ^ (u (s ^^^ y) * v y)))
                = prodNat (2 ^ n) (fun y => prodNat (2 ^ n) (fun x => (u x * v y) ^ (u x * v y))) := by
      apply prodNat_congr; intro y hy
      exact prodNat_xor_shift n y hy (fun x => (u x * v y) ^ (u x * v y))
    rw [hshift, prodNat_swap]
    exact selfPow2_indep (2 ^ n) (2 ^ n) u v
  have hY : selfPowProd (2 ^ n) (fun y => sumNat (2 ^ n) (fun s => w s y))
          = U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U := by
    unfold selfPowProd; rw [prodNat_congr (2 ^ n) _ (fun y => (U * v y) ^ (U * v y)) (fun y hy => by dsimp only; rw [hwy y hy])]
    exact selfPowProd_scale (2 ^ n) U v
  have hX : selfPowProd (2 ^ n) (fun s => sumNat (2 ^ n) (fun y => w s y))
          = selfPowProd (2 ^ n) (xorConv n u v) :=
    prodNat_congr (2 ^ n) _ _ (fun s hs => by dsimp only; rw [hwx s hs])
  dsimp only at hsub
  rw [hX, hY, hW, h2] at hsub
  -- Cancel `U^(U*V) * selfPow(Y)^U`? That gives `selfPow(X⊕Y) ≤ V^(U*V) * selfPow(X)^V` (i.e. H(X⊕Y) ≥ H(X))!
  have hgeX : selfPowProd (2 ^ n) (xorConv n u v) ≤ V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V := by
    by_cases hU0 : U = 0
    · have hu0 : ∀ x, x < 2 ^ n → u x = 0 := fun x hx => by
        have := sumNat_le_of_mem (2 ^ n) x hx u; omega
      have hc0 : ∀ s, s < 2 ^ n → xorConv n u v s = 0 := fun s _ => by
        unfold xorConv; rw [sumNat_congr (2 ^ n) _ (fun _ => 0) (fun x hx => by rw [hu0 x hx]; simp)]; exact sumNat_zero _
      have hs1 : selfPowProd (2 ^ n) (xorConv n u v) = 1 := by
        unfold selfPowProd; rw [prodNat_congr (2 ^ n) _ (fun _ => 1) (fun s hs => by rw [hc0 s hs])]; exact prodNat_one _
      have hpos : 1 ≤ V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V :=
        Nat.mul_pos (by rw [hU0, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one) (Nat.pow_pos (selfPowProd_pos _ _))
      rw [hs1]; exact hpos
    · have hfac_pos : 0 < U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (selfPowProd_pos _ _))
      have hrearr : U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U * selfPowProd (2 ^ n) (xorConv n u v)
                  ≤ U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U * (V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V) := by
        rw [Nat.mul_comm _ (selfPowProd (2 ^ n) (xorConv n u v))]
        calc selfPowProd (2 ^ n) (xorConv n u v) * (U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U)
            ≤ (U * V) ^ (U * V) * ((selfPowProd (2 ^ n) u) ^ V * (selfPowProd (2 ^ n) v) ^ U) := hsub
          _ = U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U * (V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V) := by
              rw [Nat.mul_pow]; grind
      exact Nat.le_of_mul_le_mul_left hrearr hfac_pos
  -- Symmetric bound `selfPow(X⊕Y) ≤ U^(U*V) * selfPow(Y)^U` via `xorConv_comm`!
  have hgeY : selfPowProd (2 ^ n) (xorConv n u v) ≤ U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U := by
    have hcomm : selfPowProd (2 ^ n) (xorConv n u v) = selfPowProd (2 ^ n) (xorConv n v u) :=
      prodNat_congr (2 ^ n) _ _ (fun s hs => by rw [xorConv_comm n u v s hs])
    rw [hcomm]
    -- Re-run the same bound with `u` and `v` swapped!
    let w' : Nat → Nat → Nat := fun s x => v (s ^^^ x) * u x
    have hsub' := shannon_subadditivity (2 ^ n) (2 ^ n) w'
    have hwx' : ∀ s, s < 2 ^ n → sumNat (2 ^ n) (fun x => w' s x) = xorConv n v u s := by
      intro s hs; dsimp only [w']
      rw [xorConv_comm n v u s hs]; unfold xorConv
      apply sumNat_congr; intro x _; rw [xor_comm_f2, Nat.mul_comm]
    have hwy' : ∀ x, x < 2 ^ n → sumNat (2 ^ n) (fun s => w' s x) = V * u x := by
      intro x hx; dsimp only [w']; rw [sumNat_mul_right, sumNat_xor_shift n x hx v]
    have hW' : sumNat (2 ^ n) (fun s => sumNat (2 ^ n) (fun x => w' s x)) = V * U := by
      rw [sumNat_congr (2 ^ n) _ (xorConv n v u) hwx', sumNat_xorConv]
    have h2' : selfPow2 (2 ^ n) (2 ^ n) w' = (selfPowProd (2 ^ n) v) ^ U * (selfPowProd (2 ^ n) u) ^ V := by
      unfold selfPow2; rw [prodNat_swap]
      have hshift : prodNat (2 ^ n) (fun x => prodNat (2 ^ n) (fun s => (v (s ^^^ x) * u x) ^ (v (s ^^^ x) * u x)))
                  = prodNat (2 ^ n) (fun x => prodNat (2 ^ n) (fun y => (v y * u x) ^ (v y * u x))) := by
        apply prodNat_congr; intro x hx; exact prodNat_xor_shift n x hx (fun y => (v y * u x) ^ (v y * u x))
      rw [hshift, prodNat_swap]; exact selfPow2_indep (2 ^ n) (2 ^ n) v u
    have hY' : selfPowProd (2 ^ n) (fun x => sumNat (2 ^ n) (fun s => w' s x))
             = V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V := by
      unfold selfPowProd; rw [prodNat_congr (2 ^ n) _ (fun x => (V * u x) ^ (V * u x)) (fun x hx => by dsimp only; rw [hwy' x hx])]
      exact selfPowProd_scale (2 ^ n) V u
    have hX' : selfPowProd (2 ^ n) (fun s => sumNat (2 ^ n) (fun x => w' s x))
             = selfPowProd (2 ^ n) (xorConv n v u) :=
      prodNat_congr (2 ^ n) _ _ (fun s hs => by dsimp only; rw [hwx' s hs])
    dsimp only at hsub'
    rw [hX', hY', hW', h2'] at hsub'
    by_cases hV0 : V = 0
    · have hv0 : ∀ y, y < 2 ^ n → v y = 0 := fun y hy => by
        have := sumNat_le_of_mem (2 ^ n) y hy v; omega
      have hc0 : ∀ s, s < 2 ^ n → xorConv n v u s = 0 := fun s _ => by
        unfold xorConv; rw [sumNat_congr (2 ^ n) _ (fun _ => 0) (fun y hy => by rw [hv0 y hy]; simp)]; exact sumNat_zero _
      have hs1 : selfPowProd (2 ^ n) (xorConv n v u) = 1 := by
        unfold selfPowProd; rw [prodNat_congr (2 ^ n) _ (fun _ => 1) (fun s hs => by rw [hc0 s hs])]; exact prodNat_one _
      have hpos : 1 ≤ U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U :=
        Nat.mul_pos (by rw [hV0, Nat.mul_zero, Nat.pow_zero]; exact Nat.zero_lt_one) (Nat.pow_pos (selfPowProd_pos _ _))
      rw [hs1]; exact hpos
    · have hfac_pos : 0 < V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (selfPowProd_pos _ _))
      have hrearr : V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V * selfPowProd (2 ^ n) (xorConv n v u)
                  ≤ V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V * (U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U) := by
        rw [Nat.mul_comm _ (selfPowProd (2 ^ n) (xorConv n v u))]
        calc selfPowProd (2 ^ n) (xorConv n v u) * (V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V)
            ≤ (V * U) ^ (V * U) * ((selfPowProd (2 ^ n) v) ^ U * (selfPowProd (2 ^ n) u) ^ V) := hsub'
          _ = V ^ (V * U) * (selfPowProd (2 ^ n) u) ^ V * (U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U) := by
              rw [Nat.mul_pow, Nat.mul_comm V U]; grind
      exact Nat.le_of_mul_le_mul_left hrearr hfac_pos
  have hmul := Nat.mul_le_mul hgeX hgeY
  rw [Nat.pow_succ, Nat.pow_one]
  calc selfPowProd (2 ^ n) (xorConv n u v) * selfPowProd (2 ^ n) (xorConv n u v)
      ≤ V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V * (U ^ (U * V) * (selfPowProd (2 ^ n) v) ^ U) := hmul
    _ = U ^ (U * V) * V ^ (U * V) * (selfPowProd (2 ^ n) u) ^ V * (selfPowProd (2 ^ n) v) ^ U := by grind

/-- **TAO (2010) / GGMT (2023) ENTROPIC RUZSA TRIANGLE INEQUALITY ON `𝔽₂ⁿ` (ZERO LOGARITHMS):**
    For ALL `n` and ALL three independent distributions `u, v, t` on `[0, 2^n)` with positive
    masses `U, V, T`:
    `selfPow(X ⊕ Y)^T * selfPow(Y ⊕ Z)^U ≤ V^(U*V*T) * selfPow(X ⊕ Z)^V * selfPow(Y)^(U*T)`
    (equivalently **`H(X ⊕ Z) + H(Y) ≤ H(X ⊕ Y) + H(Y ⊕ Z)`**, i.e., **`d[X; Z] ≤ d[X; Y] + d[Y; Z]`**!!). -/
theorem ruzsa_entropy_triangle_f2 (n : Nat) (u v t : Nat → Nat)
    (hU : 0 < sumNat (2 ^ n) u) (hV : 0 < sumNat (2 ^ n) v) (hT : 0 < sumNat (2 ^ n) t) :
    let U := sumNat (2 ^ n) u
    let V := sumNat (2 ^ n) v
    let T := sumNat (2 ^ n) t
    (selfPowProd (2 ^ n) (xorConv n u v)) ^ T * (selfPowProd (2 ^ n) (xorConv n v t)) ^ U
    ≤ V ^ (U * V * T) * (selfPowProd (2 ^ n) (xorConv n u t)) ^ V * (selfPowProd (2 ^ n) v) ^ (U * T) := by
  intro U V T
  let G := 2 ^ n
  let W := U * V * T
  -- Joint 3-variable distribution of `(A, B, C) = (X ⊕ Y, X ⊕ Z, Z)`:
  -- Given `(a, b, c) ∈ G^3`, inverse map is `x = b ^^^ c`, `y = a ^^^ b ^^^ c`, `z = c`!
  let w : Nat → Nat → Nat → Nat := fun a b c => u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c
  have hsubmod := shannon_strong_submodularity G G G w
  -- Compute exact marginals `wAB`, `wBC`, `wB` and joint `selfPow3`!
  -- 1. `wBC(b, c) = ∑_a u(b^^^c) * v(a^^^b^^^c) * t(c) = V * u(b^^^c) * t(c)`!
  have hwBC : ∀ b c, b < G → c < G → sumNat G (fun a => w a b c) = V * (u (b ^^^ c) * t c) := by
    intro b c hb hc; dsimp only [w]
    have hre : sumNat G (fun a => u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c)
             = (u (b ^^^ c) * t c) * sumNat G (fun a => v (a ^^^ (b ^^^ c))) := by
      rw [← sumNat_mul_left]; apply sumNat_congr; intro a _; rw [xor_assoc_f2]; grind
    rw [hre, sumNat_xor_shift n (b ^^^ c) (xor_lt_two_pow n b c hb hc) v, Nat.mul_comm]
  -- 2. `wB(b) = ∑_c wBC(b, c) = V * xorConv n u t b`!
  have hwB : ∀ b, b < G → sumNat G (fun a => sumNat G (fun c => w a b c)) = V * xorConv n u t b := by
    intro b hb
    rw [sumNat_swap]
    have h1 : sumNat G (fun c => sumNat G (fun a => w a b c))
            = V * sumNat G (fun c => u (b ^^^ c) * t c) := by
      rw [← sumNat_mul_left]; apply sumNat_congr; intro c hc; exact hwBC b c hb hc
    rw [h1]; congr 1
    rw [xorConv_comm n u t b hb]; unfold xorConv
    apply sumNat_congr; intro c _; rw [xor_comm_f2, Nat.mul_comm]
  -- 3. `wAB(a, b) = ∑_c u(b^^^c) * v(a^^^b^^^c) * t(c)`!
  -- Under the bijection `(a, b) ↦ (a, a ^^^ b) = (X ⊕ Y, Y ⊕ Z)`:
  -- Let `wDual(a, d) := wAB(a, a ^^^ d) = ∑_c u(a ^^^ d ^^^ c) * v(d ^^^ c) * t(c)`!
  -- Wait: `wDual` has marginals:
  --   `∑_d wDual(a, d) = ∑_c t(c) * ∑_d u(a ^^^ d ^^^ c) * v(d ^^^ c) = T * xorConv n u v a`!
  --   `∑_a wDual(a, d) = ∑_c t(c) * v(d ^^^ c) * ∑_a u(a ^^^ d ^^^ c) = U * xorConv n v t d`!
  let wAB : Nat → Nat → Nat := fun a b => sumNat G (fun c => w a b c)
  let wDual : Nat → Nat → Nat := fun a d => wAB a (a ^^^ d)
  have hAB_eq_Dual : selfPow2 G G wAB = selfPow2 G G wDual := by
    unfold selfPow2; apply prodNat_congr; intro a ha
    exact (prodNat_xor_shift n a ha (fun b => (wAB a b) ^ (wAB a b))).symm |>.trans (by
      apply prodNat_congr; intro d _; dsimp only [wDual]; rw [xor_comm_f2])
  have hwDual_a : ∀ a, a < G → sumNat G (fun d => wDual a d) = T * xorConv n u v a := by
    intro a ha; dsimp only [wDual, wAB, w]
    rw [sumNat_swap]
    have h1 : sumNat G (fun c => sumNat G (fun d => u ((a ^^^ d) ^^^ c) * v ((a ^^^ (a ^^^ d)) ^^^ c) * t c))
            = sumNat G (fun c => t c * xorConv n u v a) := by
      apply sumNat_congr; intro c hc
      have hre : sumNat G (fun d => u ((a ^^^ d) ^^^ c) * v ((a ^^^ (a ^^^ d)) ^^^ c) * t c)
               = t c * sumNat G (fun d => u (a ^^^ (d ^^^ c)) * v (d ^^^ c)) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro d _
        rw [xor_cancel_left a d, xor_assoc_f2 a d c]; grind
      rw [hre]; congr 1
      rw [sumNat_xor_shift n c hc (fun y => u (a ^^^ y) * v y)]
      rw [xorConv_comm n u v a ha]; unfold xorConv
      apply sumNat_congr; intro y _; rw [xor_comm_f2, Nat.mul_comm]
    rw [h1, sumNat_mul_right]
  have hwDual_d : ∀ d, d < G → sumNat G (fun a => wDual a d) = U * xorConv n v t d := by
    intro d hd; dsimp only [wDual, wAB, w]
    rw [sumNat_swap]
    have h1 : sumNat G (fun c => sumNat G (fun a => u ((a ^^^ d) ^^^ c) * v ((a ^^^ (a ^^^ d)) ^^^ c) * t c))
            = sumNat G (fun c => U * (v (d ^^^ c) * t c)) := by
      apply sumNat_congr; intro c hc
      have hre : sumNat G (fun a => u ((a ^^^ d) ^^^ c) * v ((a ^^^ (a ^^^ d)) ^^^ c) * t c)
               = (v (d ^^^ c) * t c) * sumNat G (fun a => u (a ^^^ (d ^^^ c))) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro a _
        rw [xor_cancel_left a d, xor_assoc_f2 a d c]; grind
      rw [hre, sumNat_xor_shift n (d ^^^ c) (xor_lt_two_pow n d c hd hc) u, Nat.mul_comm]
    rw [h1, sumNat_mul_left]; congr 1
    rw [xorConv_comm n v t d hd]; unfold xorConv
    apply sumNat_congr; intro c _; rw [xor_comm_f2, Nat.mul_comm]
  have hsub_dual := shannon_subadditivity G G wDual
  have hW_dual : sumNat G (fun a => sumNat G (fun d => wDual a d)) = W := by
    rw [sumNat_congr G _ (fun a => T * xorConv n u v a) hwDual_a, sumNat_mul_left, sumNat_xorConv]
    dsimp only [W]; grind
  have hdual_X : selfPowProd G (fun a => sumNat G (fun d => wDual a d))
               = T ^ W * (selfPowProd G (xorConv n u v)) ^ T := by
    unfold selfPowProd
    rw [prodNat_congr G _ (fun a => (T * xorConv n u v a) ^ (T * xorConv n u v a)) (fun a ha => by dsimp only; rw [hwDual_a a ha])]
    have hs := selfPowProd_scale G T (xorConv n u v)
    rw [sumNat_xorConv] at hs
    have hTW : T * (U * V) = W := by dsimp only [W]; grind
    rwa [hTW] at hs
  have hdual_Y : selfPowProd G (fun d => sumNat G (fun a => wDual a d))
               = U ^ W * (selfPowProd G (xorConv n v t)) ^ U := by
    unfold selfPowProd
    rw [prodNat_congr G _ (fun d => (U * xorConv n v t d) ^ (U * xorConv n v t d)) (fun d hd => by dsimp only; rw [hwDual_d d hd])]
    have hs := selfPowProd_scale G U (xorConv n v t)
    rw [sumNat_xorConv] at hs
    have hUW : U * (V * T) = W := by dsimp only [W]; grind
    rwa [hUW] at hs
  dsimp only at hsub_dual hsubmod
  rw [hdual_X, hdual_Y, hW_dual, ← hAB_eq_Dual] at hsub_dual
  -- 4. Evaluate `selfPow2(B, C)` = `V^W * selfPow(X)^(V*T) * selfPow(Z)^(U*V)`!
  have hspBC : selfPow2 G G (fun b c => sumNat G (fun a => w a b c))
             = V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V) := by
    unfold selfPow2
    rw [prodNat_congr G _ (fun b => prodNat G (fun c => (V * (u (b ^^^ c) * t c)) ^ (V * (u (b ^^^ c) * t c))))
        (fun b hb => prodNat_congr G _ _ (fun c hc => by dsimp only; rw [hwBC b c hb hc]))]
    rw [prodNat_swap]
    have hsh : prodNat G (fun c => prodNat G (fun b => (V * (u (b ^^^ c) * t c)) ^ (V * (u (b ^^^ c) * t c))))
             = prodNat G (fun c => prodNat G (fun x => (V * (u x * t c)) ^ (V * (u x * t c)))) := by
      apply prodNat_congr; intro c hc
      exact prodNat_xor_shift n c hc (fun x => (V * (u x * t c)) ^ (V * (u x * t c)))
    rw [hsh, prodNat_swap]
    have hsc : prodNat G (fun x => prodNat G (fun c => (V * (u x * t c)) ^ (V * (u x * t c))))
             = prodNat G (fun x => V ^ (V * sumNat G (fun c => u x * t c)) * (prodNat G (fun c => (u x * t c) ^ (u x * t c))) ^ V) := by
      apply prodNat_congr; intro x _; exact selfPowProd_scale G V (fun c => u x * t c)
    rw [hsc, prodNat_mul, prodNat_base_pow, prodNat_pow]
    have hsum1 : sumNat G (fun x => V * sumNat G (fun c => u x * t c)) = W := by
      rw [sumNat_mul_left, sumNat_congr G _ (fun x => u x * T) (fun x _ => sumNat_mul_left G (u x) t), sumNat_mul_right]
      dsimp only [W]; grind
    rw [hsum1, show prodNat G (fun x => prodNat G (fun c => (u x * t c) ^ (u x * t c))) = selfPow2 G G (fun x c => u x * t c) from rfl,
        selfPow2_indep G G u t, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have h1 : T * V = V * T := Nat.mul_comm T V
    rw [h1, Nat.mul_assoc]
  -- 5. Evaluate `selfPowProd(B)` = `V^W * selfPow(X ⊕ Z)^V`!
  have hspB : selfPowProd G (fun b => sumNat G (fun a => sumNat G (fun c => w a b c)))
            = V ^ W * (selfPowProd G (xorConv n u t)) ^ V := by
    unfold selfPowProd
    rw [prodNat_congr G _ (fun b => (V * xorConv n u t b) ^ (V * xorConv n u t b)) (fun b hb => by dsimp only; rw [hwB b hb])]
    have hs := selfPowProd_scale G V (xorConv n u t)
    rw [sumNat_xorConv] at hs
    have hVW : V * (U * T) = W := by dsimp only [W]; grind
    rwa [hVW] at hs
  -- 6. Evaluate `selfPow3(A, B, C)` = `selfPow(X)^(V*T) * selfPow(Y)^(U*T) * selfPow(Z)^(U*V)`!
  have hsp3 : selfPow3 G G G w
            = (selfPowProd G u) ^ (V * T) * (selfPowProd G v) ^ (U * T) * (selfPowProd G t) ^ (U * V) := by
    unfold selfPow3; dsimp only [w]
    -- Reorder `(a, b, c) → (c, b, a)`, shift `a ↦ a ^^^ (b ^^^ c)`, then shift `b ↦ b ^^^ c`!
    rw [prodNat_swap G G (fun a b => prodNat G (fun c => (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c) ^ (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c)))]
    have hsh1 : prodNat G (fun b => prodNat G (fun a => prodNat G (fun c => (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c) ^ (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c))))
              = prodNat G (fun b => prodNat G (fun c => prodNat G (fun y => (u (b ^^^ c) * v y * t c) ^ (u (b ^^^ c) * v y * t c)))) := by
      apply prodNat_congr; intro b hb
      rw [prodNat_swap]
      apply prodNat_congr; intro c hc
      have hrew : prodNat G (fun a => (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c) ^ (u (b ^^^ c) * v (a ^^^ b ^^^ c) * t c))
                = prodNat G (fun a => (u (b ^^^ c) * v (a ^^^ (b ^^^ c)) * t c) ^ (u (b ^^^ c) * v (a ^^^ (b ^^^ c)) * t c)) :=
        prodNat_congr G _ _ (fun a _ => by rw [xor_assoc_f2])
      rw [hrew]
      exact prodNat_xor_shift n (b ^^^ c) (xor_lt_two_pow n b c hb hc) (fun y => (u (b ^^^ c) * v y * t c) ^ (u (b ^^^ c) * v y * t c))
    rw [hsh1, prodNat_swap]
    have hsh2 : prodNat G (fun c => prodNat G (fun b => prodNat G (fun y => (u (b ^^^ c) * v y * t c) ^ (u (b ^^^ c) * v y * t c))))
              = prodNat G (fun c => prodNat G (fun x => prodNat G (fun y => (u x * v y * t c) ^ (u x * v y * t c)))) := by
      apply prodNat_congr; intro c hc
      exact prodNat_xor_shift n c hc (fun x => prodNat G (fun y => (u x * v y * t c) ^ (u x * v y * t c)))
    rw [hsh2]
    -- Now factor `prodNat G (fun c => prodNat G (fun x => prodNat G (fun y => (t c * (u x * v y))^(...))))`!
    have hfac : prodNat G (fun c => prodNat G (fun x => prodNat G (fun y => (u x * v y * t c) ^ (u x * v y * t c))))
              = prodNat G (fun c => (t c) ^ (t c * (U * V)) * (selfPow2 G G (fun x y => u x * v y)) ^ (t c)) := by
      apply prodNat_congr; intro c _
      have hinner : prodNat G (fun x => prodNat G (fun y => (u x * v y * t c) ^ (u x * v y * t c)))
                  = prodNat G (fun x => (t c) ^ (t c * sumNat G (fun y => u x * v y))
                                        * (prodNat G (fun y => (u x * v y) ^ (u x * v y))) ^ (t c)) := by
        apply prodNat_congr; intro x _
        have hcomm : prodNat G (fun y => (u x * v y * t c) ^ (u x * v y * t c))
                   = prodNat G (fun y => (t c * (u x * v y)) ^ (t c * (u x * v y))) :=
          prodNat_congr G _ _ (fun y _ => by rw [Nat.mul_comm (u x * v y) (t c)])
        rw [hcomm]; exact selfPowProd_scale G (t c) (fun y => u x * v y)
      rw [hinner, prodNat_mul, prodNat_base_pow, prodNat_pow]
      congr 1; congr 1
      rw [sumNat_mul_left]; congr 1
      rw [sumNat_congr G _ (fun x => u x * V) (fun x _ => sumNat_mul_left G (u x) v), sumNat_mul_right]
    rw [hfac, prodNat_mul, prodNat_base_pow, selfPow2_indep G G u v, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    have hTpow : prodNat G (fun c => (t c) ^ (t c * (U * V))) = (selfPowProd G t) ^ (U * V) := by
      unfold selfPowProd; rw [← prodNat_pow]; apply prodNat_congr; intro c _; rw [Nat.pow_mul]
    rw [hTpow]
    have he1 : V * T = V * T := rfl
    have he2 : U * T = U * T := rfl
    grind
  -- 7. Combine `hsub_dual` and `hsubmod` and cancel the strictly positive common factor!
  rw [hspBC, hspB, hsp3] at hsubmod
  have hcomb : (T ^ W * (selfPowProd G (xorConv n u v)) ^ T) * (U ^ W * (selfPowProd G (xorConv n v t)) ^ U)
               * (V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V))
             ≤ W ^ W * (V ^ W * (selfPowProd G (xorConv n u t)) ^ V
               * ((selfPowProd G u) ^ (V * T) * (selfPowProd G v) ^ (U * T) * (selfPowProd G t) ^ (U * V))) := by
    calc (T ^ W * (selfPowProd G (xorConv n u v)) ^ T) * (U ^ W * (selfPowProd G (xorConv n v t)) ^ U)
         * (V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V))
        ≤ (W ^ W * selfPow2 G G wAB) * (V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V)) :=
          Nat.mul_le_mul_right _ hsub_dual
      _ = W ^ W * (selfPow2 G G wAB * (V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V))) :=
          Nat.mul_assoc _ _ _
      _ ≤ W ^ W * (V ^ W * (selfPowProd G (xorConv n u t)) ^ V
          * ((selfPowProd G u) ^ (V * T) * (selfPowProd G v) ^ (U * T) * (selfPowProd G t) ^ (U * V))) :=
          Nat.mul_le_mul_left _ hsubmod
  let Cfac := T ^ W * U ^ W * V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V)
  have hCfac_pos : 0 < Cfac :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hT) (Nat.pow_pos hU)) (Nat.pow_pos hV))
      (Nat.pow_pos (selfPowProd_pos G u))) (Nat.pow_pos (selfPowProd_pos G t))
  have hW_pow : W ^ W = U ^ W * V ^ W * T ^ W := by dsimp only [W]; rw [Nat.mul_pow, Nat.mul_pow]
  have hrearr : Cfac * ((selfPowProd G (xorConv n u v)) ^ T * (selfPowProd G (xorConv n v t)) ^ U)
              ≤ Cfac * (V ^ W * (selfPowProd G (xorConv n u t)) ^ V * (selfPowProd G v) ^ (U * T)) := by
    rw [hW_pow] at hcomb
    have hlhs : Cfac * ((selfPowProd G (xorConv n u v)) ^ T * (selfPowProd G (xorConv n v t)) ^ U)
              = (T ^ W * (selfPowProd G (xorConv n u v)) ^ T) * (U ^ W * (selfPowProd G (xorConv n v t)) ^ U)
                * (V ^ W * (selfPowProd G u) ^ (V * T) * (selfPowProd G t) ^ (U * V)) := by dsimp only [Cfac]; grind
    have hrhs : Cfac * (V ^ W * (selfPowProd G (xorConv n u t)) ^ V * (selfPowProd G v) ^ (U * T))
              = (U ^ W * V ^ W * T ^ W) * (V ^ W * (selfPowProd G (xorConv n u t)) ^ V
                * ((selfPowProd G u) ^ (V * T) * (selfPowProd G v) ^ (U * T) * (selfPowProd G t) ^ (U * V))) := by
      dsimp only [Cfac]; grind
    rw [hlhs, hrhs]; exact hcomb
  exact Nat.le_of_mul_le_mul_left hrearr hCfac_pos

/-! ### Section 4 — GGMT (2023) 4-Variable Marton Fibring Submodularity on `𝔽₂ⁿ` -/

/-- Joint 3-tuple weight of `(U₀, S, W₀) = (X₁ ⊕ X₂, X₁ ⊕ X₂ ⊕ Y₁ ⊕ Y₂, X₁ ⊕ Y₁)` for
    4 independent variables `X₁, X₂ ~ u` and `Y₁, Y₂ ~ v` on `𝔽₂ⁿ`. -/
def ggmtTripleWeight (n : Nat) (u v : Nat → Nat) (u0 s w0 : Nat) : Nat :=
  sumNat (2 ^ n) (fun x1 => u x1 * u (x1 ^^^ u0) * v (x1 ^^^ w0) * v (x1 ^^^ u0 ^^^ w0 ^^^ s))

/-- **GGMT (2023) 4-VARIABLE MARTON FIBRING SUBMODULARITY INEQUALITY ON `𝔽₂ⁿ` (ZERO LOGARITHMS):**
    For ALL `n` and ALL distributions `u, v` on `𝔽₂ⁿ` (`U = ∑ u`, `V = ∑ v`, `W = U^2 * V^2`),
    for 4 independent variables `X₁, X₂ ~ u`, `Y₁, Y₂ ~ v` with `U₀ = X₁ ⊕ X₂`, `W₀ = X₁ ⊕ Y₁`,
    `S = X₁ ⊕ X₂ ⊕ Y₁ ⊕ Y₂`:
    `(selfPow(X₁⊕X₂))^(V^2) * (selfPow(Y₁⊕Y₂))^(U^2) * (selfPow(X₁⊕Y₁))^(2 U V)`
    `≤ selfPow(S) * selfPow3(U₀, S, W₀)`
    (equivalently **`H(U₀, W₀, S) + H(S) ≤ H(X₁ ⊕ X₂) + H(Y₁ ⊕ Y₂) + 2 H(X₁ ⊕ Y₁)`**, i.e., `I(U₀; W₀ | S) ≥ 0`!!). -/
theorem ggmt_marton_4var_submodularity_f2 (n : Nat) (u v : Nat → Nat) :
    let G := 2 ^ n
    let U := sumNat G u
    let V := sumNat G v
    let cXX := xorConv n u u
    let cYY := xorConv n v v
    let cXY := xorConv n u v
    let cS := xorConv n cXX cYY
    (selfPowProd G cXX) ^ (V * V) * (selfPowProd G cYY) ^ (U * U) * (selfPowProd G cXY) ^ (2 * U * V)
    ≤ selfPowProd G cS * selfPow3 G G G (ggmtTripleWeight n u v) := by
  intro G U V cXX cYY cXY cS
  have hsub := shannon_strong_submodularity G G G (ggmtTripleWeight n u v)
  -- 1. Marginal `∑_{w0} ggmtTripleWeight u0 s w0 = cXX u0 * cYY (u0 ^^^ s)`!
  have hmUS : ∀ u0 s, u0 < G → s < G →
      sumNat G (fun w0 => ggmtTripleWeight n u v u0 s w0) = cXX u0 * cYY (u0 ^^^ s) := by
    intro u0 s hu0 hs; unfold ggmtTripleWeight
    rw [sumNat_swap]
    have h1 : sumNat G (fun x1 => sumNat G (fun w0 => u x1 * u (x1 ^^^ u0) * v (x1 ^^^ w0) * v (x1 ^^^ u0 ^^^ w0 ^^^ s)))
            = sumNat G (fun x1 => (u x1 * u (x1 ^^^ u0)) * cYY (u0 ^^^ s)) := by
      apply sumNat_congr; intro x1 hx1
      have hre : sumNat G (fun w0 => u x1 * u (x1 ^^^ u0) * v (x1 ^^^ w0) * v (x1 ^^^ u0 ^^^ w0 ^^^ s))
               = (u x1 * u (x1 ^^^ u0)) * sumNat G (fun w0 => v (w0 ^^^ x1) * v ((w0 ^^^ x1) ^^^ (u0 ^^^ s))) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro w0 _
        have hx1w : x1 ^^^ w0 = w0 ^^^ x1 := xor_comm_f2 x1 w0
        have hx2 : x1 ^^^ u0 ^^^ w0 ^^^ s = (w0 ^^^ x1) ^^^ (u0 ^^^ s) := by
          calc x1 ^^^ u0 ^^^ w0 ^^^ s
              = ((x1 ^^^ u0) ^^^ w0) ^^^ s := rfl
            _ = (x1 ^^^ (u0 ^^^ w0)) ^^^ s := by rw [xor_assoc_f2 x1 u0 w0]
            _ = (x1 ^^^ (w0 ^^^ u0)) ^^^ s := by rw [xor_comm_f2 u0 w0]
            _ = ((x1 ^^^ w0) ^^^ u0) ^^^ s := by rw [← xor_assoc_f2 x1 w0 u0]
            _ = (w0 ^^^ x1) ^^^ (u0 ^^^ s) := by rw [xor_comm_f2 x1 w0, xor_assoc_f2]
        rw [hx1w, hx2, Nat.mul_assoc]
      rw [hre, sumNat_xor_shift n x1 hx1 (fun y => v y * v (y ^^^ (u0 ^^^ s)))]; rfl
    rw [h1, sumNat_mul_right]; rfl
  -- 2. Marginal `∑_{u0} ggmtTripleWeight u0 s w0 = cXY w0 * cXY (w0 ^^^ s)`!
  have hmSW : ∀ s w0, s < G → w0 < G →
      sumNat G (fun u0 => ggmtTripleWeight n u v u0 s w0) = cXY w0 * cXY (w0 ^^^ s) := by
    intro s w0 hs hw0; unfold ggmtTripleWeight
    rw [sumNat_swap]
    have h1 : sumNat G (fun x1 => sumNat G (fun u0 => u x1 * u (x1 ^^^ u0) * v (x1 ^^^ w0) * v (x1 ^^^ u0 ^^^ w0 ^^^ s)))
            = sumNat G (fun x1 => (u x1 * v (x1 ^^^ w0)) * cXY (w0 ^^^ s)) := by
      apply sumNat_congr; intro x1 hx1
      have hre : sumNat G (fun u0 => u x1 * u (x1 ^^^ u0) * v (x1 ^^^ w0) * v (x1 ^^^ u0 ^^^ w0 ^^^ s))
               = (u x1 * v (x1 ^^^ w0)) * sumNat G (fun u0 => u (u0 ^^^ x1) * v ((u0 ^^^ x1) ^^^ (w0 ^^^ s))) := by
        rw [← sumNat_mul_left]; apply sumNat_congr; intro u0 _
        have hxu : x1 ^^^ u0 = u0 ^^^ x1 := xor_comm_f2 x1 u0
        have hx2 : (x1 ^^^ u0) ^^^ w0 ^^^ s = (u0 ^^^ x1) ^^^ (w0 ^^^ s) := by
          rw [hxu, xor_assoc_f2 (u0 ^^^ x1) w0 s]
        rw [hx2, hxu]; grind
      rw [hre, sumNat_xor_shift n x1 hx1 (fun x2 => u x2 * v (x2 ^^^ (w0 ^^^ s)))]; rfl
    rw [h1, sumNat_mul_right]; rfl
  -- 3. Marginal `∑_{u0} ∑_{w0} ggmtTripleWeight u0 s w0 = cS s`!
  have hmS : ∀ s, s < G → sumNat G (fun u0 => sumNat G (fun w0 => ggmtTripleWeight n u v u0 s w0)) = cS s := by
    intro s hs
    rw [sumNat_congr G _ (fun u0 => cXX u0 * cYY (u0 ^^^ s)) (fun u0 hu0 => hmUS u0 s hu0 hs)]
    rfl
  -- 4. Evaluate `selfPow2(U₀, S)` = `selfPow(cXX)^(V^2) * selfPow(cYY)^(U^2)`!
  have hspUS : selfPow2 G G (fun u0 s => sumNat G (fun w0 => ggmtTripleWeight n u v u0 s w0))
             = (selfPowProd G cXX) ^ (V * V) * (selfPowProd G cYY) ^ (U * U) := by
    unfold selfPow2
    rw [prodNat_congr G _ (fun u0 => prodNat G (fun s => (cXX u0 * cYY (u0 ^^^ s)) ^ (cXX u0 * cYY (u0 ^^^ s))))
        (fun u0 hu0 => prodNat_congr G _ _ (fun s hs => by dsimp only; rw [hmUS u0 s hu0 hs]))]
    have hsh : prodNat G (fun u0 => prodNat G (fun s => (cXX u0 * cYY (u0 ^^^ s)) ^ (cXX u0 * cYY (u0 ^^^ s))))
             = prodNat G (fun u0 => prodNat G (fun v0 => (cXX u0 * cYY v0) ^ (cXX u0 * cYY v0))) := by
      apply prodNat_congr; intro u0 hu0
      have hcomm : prodNat G (fun s => (cXX u0 * cYY (u0 ^^^ s)) ^ (cXX u0 * cYY (u0 ^^^ s)))
                 = prodNat G (fun s => (cXX u0 * cYY (s ^^^ u0)) ^ (cXX u0 * cYY (s ^^^ u0))) :=
        prodNat_congr G _ _ (fun s _ => by rw [xor_comm_f2])
      rw [hcomm]
      exact prodNat_xor_shift n u0 hu0 (fun v0 => (cXX u0 * cYY v0) ^ (cXX u0 * cYY v0))
    rw [hsh]
    have hi := selfPow2_indep G G cXX cYY
    rw [sumNat_xorConv, sumNat_xorConv] at hi
    exact hi
  -- 5. Evaluate `selfPow2(S, W₀)` = `selfPow(cXY)^(2 * U * V)`!
  have hspSW : selfPow2 G G (fun s w0 => sumNat G (fun u0 => ggmtTripleWeight n u v u0 s w0))
             = (selfPowProd G cXY) ^ (2 * U * V) := by
    unfold selfPow2
    rw [prodNat_congr G _ (fun s => prodNat G (fun w0 => (cXY w0 * cXY (w0 ^^^ s)) ^ (cXY w0 * cXY (w0 ^^^ s))))
        (fun s hs => prodNat_congr G _ _ (fun w0 hw0 => by dsimp only; rw [hmSW s w0 hs hw0]))]
    rw [prodNat_swap]
    have hsh : prodNat G (fun w0 => prodNat G (fun s => (cXY w0 * cXY (w0 ^^^ s)) ^ (cXY w0 * cXY (w0 ^^^ s))))
             = prodNat G (fun w0 => prodNat G (fun w2 => (cXY w0 * cXY w2) ^ (cXY w0 * cXY w2))) := by
      apply prodNat_congr; intro w0 hw0
      have hcomm : prodNat G (fun s => (cXY w0 * cXY (w0 ^^^ s)) ^ (cXY w0 * cXY (w0 ^^^ s)))
                 = prodNat G (fun s => (cXY w0 * cXY (s ^^^ w0)) ^ (cXY w0 * cXY (s ^^^ w0))) :=
        prodNat_congr G _ _ (fun s _ => by rw [xor_comm_f2])
      rw [hcomm]
      exact prodNat_xor_shift n w0 hw0 (fun w2 => (cXY w0 * cXY w2) ^ (cXY w0 * cXY w2))
    rw [hsh]
    have hi := selfPow2_indep G G cXY cXY
    rw [sumNat_xorConv] at hi
    rw [show prodNat G (fun w0 => prodNat G (fun w2 => (cXY w0 * cXY w2) ^ (cXY w0 * cXY w2))) = selfPow2 G G (fun w0 w2 => cXY w0 * cXY w2) from rfl,
        hi, ← Nat.pow_add]
    congr 1; grind
  -- 6. Evaluate `selfPowProd(S)` = `selfPowProd G cS`!
  have hspS : selfPowProd G (fun s => sumNat G (fun u0 => sumNat G (fun w0 => ggmtTripleWeight n u v u0 s w0)))
            = selfPowProd G cS :=
    prodNat_congr G _ _ (fun s hs => by dsimp only; rw [hmS s hs])
  dsimp only at hsub
  rw [hspUS, hspSW, hspS] at hsub
  exact hsub

/-! ### Section 5 — Combinatorial-to-Entropic Marton Bridge & Sharp `3/2` Subgroup Closure on `𝔽₂ⁿ` -/

/-- Cardinality of a subset `A : Nat → Bool` of `𝔽₂ⁿ = [0, 2^n)`. -/
def cardF2 (n : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 ^ n) (fun x => if A x then 1 else 0)

/-- Exact sumset indicator `A ⊕ A` on `𝔽₂ⁿ` (`s ∈ A ⊕ A ↔ ∃ x < 2^n, A x ∧ A (x ^^^ s)`). -/
def inSumsetF2 (n : Nat) (A : Nat → Bool) (s : Nat) : Bool :=
  0 < xorConv n (fun x => if A x then 1 else 0) (fun x => if A x then 1 else 0) s

/-- **COMBINATORIAL-TO-ENTROPIC MARTON BRIDGE ON `𝔽₂ⁿ`:**
    For EVERY `n` and EVERY `A ⊆ 𝔽₂ⁿ`, let `1_A` be its uniform weight distribution (`U = |A|`).
    If `|A ⊕ A| ≤ K * |A|`, then `|A|^(|A|^2) ≤ K^(|A|^2) * selfPow(U_A ⊕ U_A')`,
    literally `2^{d[U_A; U_A]} = 2^{H(U_A ⊕ U_A') - H(U_A)} ≤ K`! -/
theorem marton_comb_to_entropic_bridge (n K : Nat) (A : Nat → Bool)
    (hdbl : cardF2 n (inSumsetF2 n A) ≤ K * cardF2 n A) :
    let indA : Nat → Nat := fun x => if A x then 1 else 0
    let m := cardF2 n A
    m ^ (m * m) ≤ K ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA) := by
  intro indA m
  have hmax := shannon_max_entropy (2 ^ n) (xorConv n indA indA)
  have hsum : sumNat (2 ^ n) (xorConv n indA indA) = m * m := by
    rw [sumNat_xorConv]; rfl
  have hsupp : supportCard (2 ^ n) (xorConv n indA indA) = cardF2 n (inSumsetF2 n A) := by
    unfold supportCard cardF2 inSumsetF2
    apply sumNat_congr; intro s _
    dsimp only [indA]
    by_cases h0 : xorConv n (fun x => if A x then 1 else 0) (fun x => if A x then 1 else 0) s = 0
    · simp [h0]
    · have hpos : 0 < xorConv n (fun x => if A x then 1 else 0) (fun x => if A x then 1 else 0) s := by omega
      simp [h0, hpos]
  rw [hsum, hsupp] at hmax
  have hle : (cardF2 n (inSumsetF2 n A)) ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA)
           ≤ (K * m) ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA) :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdbl _)
  have htot := Nat.le_trans hmax hle
  rw [Nat.mul_pow, Nat.mul_pow] at htot
  by_cases hm0 : m = 0
  · rw [hm0]; simp only [Nat.mul_zero, Nat.pow_zero, Nat.one_mul]; exact selfPowProd_pos _ _
  · have hpos : 0 < m ^ (m * m) := Nat.pow_pos (by omega)
    have hrearr : m ^ (m * m) * m ^ (m * m) ≤ m ^ (m * m) * (K ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA)) := by
      calc m ^ (m * m) * m ^ (m * m)
          ≤ K ^ (m * m) * m ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA) := htot
        _ = m ^ (m * m) * (K ^ (m * m) * selfPowProd (2 ^ n) (xorConv n indA indA)) := by grind
    exact Nat.le_of_mul_le_mul_left hrearr hpos

theorem exists_of_sumNat_pos (M : Nat) (f : Nat → Nat) (h : 0 < sumNat M f) :
    ∃ i, i < M ∧ 0 < f i := by
  induction M with
  | zero => simp [sumNat] at h
  | succ k ih =>
    simp only [sumNat] at h
    by_cases hk : 0 < f k
    · exact ⟨k, by omega, hk⟩
    · obtain ⟨i, hi, hfi⟩ := ih (by omega)
      exact ⟨i, by omega, hfi⟩

theorem sumNat_pos_of_mem (M k : Nat) (hk : k < M) (f : Nat → Nat) (hf : 0 < f k) :
    0 < sumNat M f := by
  have := sumNat_le_of_mem M k hk f; omega

theorem inSumsetF2_iff (n s : Nat) (A : Nat → Bool) :
    inSumsetF2 n A s = true ↔ ∃ x, x < 2 ^ n ∧ A x = true ∧ A (x ^^^ s) = true := by
  unfold inSumsetF2 xorConv
  constructor
  · intro h
    have hpos : 0 < sumNat (2 ^ n) (fun x => (if A x then 1 else 0) * (if A (x ^^^ s) then 1 else 0)) :=
      of_decide_eq_true h
    obtain ⟨x, hx, hterm⟩ := exists_of_sumNat_pos (2 ^ n) _ hpos
    refine ⟨x, hx, ?_, ?_⟩
    · by_cases hAx : A x = true
      · exact hAx
      · simp [hAx] at hterm
    · by_cases hAxs : A (x ^^^ s) = true
      · exact hAxs
      · simp [hAxs] at hterm
  · rintro ⟨x, hx, hAx, hAxs⟩
    have hterm : 0 < (if A x then 1 else 0) * (if A (x ^^^ s) then 1 else 0) := by simp [hAx, hAxs]
    exact decide_eq_true (sumNat_pos_of_mem (2 ^ n) x hx _ hterm)

/-- **ZERO-DOUBLING SUBGROUP RIGIDITY ON `𝔽₂ⁿ`:**
    For any nonempty `A ⊆ 𝔽₂ⁿ`, `|A ⊕ A| = |A|` iff `A` is closed under triple-XOR `a ⊕ b ⊕ c`
    (an exact affine coset of a subgroup `H = A ⊕ A ≤ 𝔽₂ⁿ`)! -/
theorem marton_f2_zero_doubling_coset (n : Nat) (A : Nat → Bool) (a0 : Nat)
    (ha0 : a0 < 2 ^ n) (hAa0 : A a0 = true) :
    cardF2 n (inSumsetF2 n A) = cardF2 n A ↔
    (∀ a b c, a < 2 ^ n → b < 2 ^ n → c < 2 ^ n → A a = true → A b = true → A c = true →
      A (a ^^^ b ^^^ c) = true) := by
  have hsub : ∀ x, x < 2 ^ n → A (x ^^^ a0) = true → inSumsetF2 n A x = true := by
    intro x hx hA
    exact (inSumsetF2_iff n x A).mpr ⟨a0, ha0, hAa0, by rwa [xor_comm_f2]⟩
  have hshift_card : cardF2 n (fun x => A (x ^^^ a0)) = cardF2 n A :=
    sumNat_xor_shift n a0 ha0 (fun x => if A x then 1 else 0)
  constructor
  · intro heq a b c ha hb hc hAa hAb hAc
    -- Since `A (x ^^^ a0) ⊆ inSumsetF2 A` and both have the SAME cardinality, they are EQUAL!
    have hpoint : ∀ x, x < 2 ^ n → inSumsetF2 n A x = true → A (x ^^^ a0) = true := by
      intro x hx hS
      by_cases hA : A (x ^^^ a0) = true
      · exact hA
      · exfalso
        -- Then `cardF2 (A ⊕ a0) + 1 ≤ cardF2 (A ⊕ A)`!
        have hlt : sumNat (2 ^ n) (fun y => (if A (y ^^^ a0) then 1 else 0) + (if y = x then 1 else 0))
                 ≤ sumNat (2 ^ n) (fun y => if inSumsetF2 n A y then 1 else 0) := by
          apply sumNat_le; intro y hy
          by_cases hyx : y = x
          · subst hyx; simp [hA, hS]
          · simp only [hyx, ↓reduceIte, Nat.add_zero]
            by_cases hAy : A (y ^^^ a0) = true
            · simp [hAy, hsub y hy hAy]
            · simp [hAy]
        rw [sumNat_add, sumNat_ite_eq (2 ^ n) x hx 1] at hlt
        change cardF2 n (fun y => A (y ^^^ a0)) + 1 ≤ cardF2 n (inSumsetF2 n A) at hlt
        rw [hshift_card] at hlt; omega
    -- First show `a ^^^ b ∈ inSumsetF2 A`, hence `a ^^^ b ^^^ a0 ∈ A`!
    -- Apply to `x = a ^^^ b ^^^ c ^^^ a0`: Wait, `b ^^^ c ∈ A ⊕ A`, so `b ^^^ c ^^^ a0 ∈ A`!
    -- Even better: for ANY `c' ∈ A`, `a ^^^ c' ∈ A ⊕ A` ⇒ `a ^^^ c' ^^^ a0 ∈ A`!
    -- Apply to `c' = b ^^^ c ^^^ a0 ∈ A`! Then `a ^^^ (b ^^^ c ^^^ a0) ^^^ a0 = a ^^^ b ^^^ c ∈ A`!!
    have hbc_in : inSumsetF2 n A (b ^^^ c) = true :=
      (inSumsetF2_iff n (b ^^^ c) A).mpr ⟨b, hb, hAb, by rw [xor_cancel_left]; exact hAc⟩
    have hbc_a0 : A ((b ^^^ c) ^^^ a0) = true :=
      hpoint (b ^^^ c) (xor_lt_two_pow n b c hb hc) hbc_in
    have hbc_a0_lt : (b ^^^ c) ^^^ a0 < 2 ^ n :=
      xor_lt_two_pow n (b ^^^ c) a0 (xor_lt_two_pow n b c hb hc) ha0
    have habc_a0_in : inSumsetF2 n A (a ^^^ ((b ^^^ c) ^^^ a0)) = true :=
      (inSumsetF2_iff n _ A).mpr ⟨a, ha, hAa, by rw [xor_cancel_left]; exact hbc_a0⟩
    have hfin := hpoint (a ^^^ ((b ^^^ c) ^^^ a0)) (xor_lt_two_pow n a _ ha hbc_a0_lt) habc_a0_in
    have hrew : (a ^^^ ((b ^^^ c) ^^^ a0)) ^^^ a0 = a ^^^ b ^^^ c := by
      calc (a ^^^ ((b ^^^ c) ^^^ a0)) ^^^ a0
          = a ^^^ (((b ^^^ c) ^^^ a0) ^^^ a0) := xor_assoc_f2 a _ a0
        _ = a ^^^ (b ^^^ c) := by rw [xor_cancel_right]
        _ = a ^^^ b ^^^ c := (xor_assoc_f2 a b c).symm
    rwa [hrew] at hfin
  · intro hclosed
    have hle1 : cardF2 n A ≤ cardF2 n (inSumsetF2 n A) := by
      rw [← hshift_card]; unfold cardF2
      apply sumNat_le; intro x hx
      by_cases hA : A (x ^^^ a0) = true
      · simp [hA, hsub x hx hA]
      · simp [hA]
    have hle2 : cardF2 n (inSumsetF2 n A) ≤ cardF2 n A := by
      rw [← hshift_card]; unfold cardF2
      apply sumNat_le; intro x hx
      by_cases hS : inSumsetF2 n A x = true
      · obtain ⟨y, hy, hAy, hAyx⟩ := (inSumsetF2_iff n x A).mp hS
        have hA : A (x ^^^ a0) = true := by
          have h3 := hclosed y (y ^^^ x) a0 hy (xor_lt_two_pow n y x hy hx) ha0 hAy hAyx hAa0
          rwa [xor_cancel_left] at h3
        simp [hS, hA]
      · simp [hS]
    omega

/-- **SHARP FREIMAN–MARTON `3/2` SUBGROUP CLOSURE THEOREM ON `𝔽₂ⁿ` (ALL `n : Nat`):**
    If `A ⊆ 𝔽₂ⁿ` is nonempty (`a0 ∈ A`) and satisfies `2 * |A ⊕ A| < 3 * |A|` (`|A ⊕ A| < (3/2) |A|`),
    then `H := A ⊕ A` is an EXACT SUBGROUP of `𝔽₂ⁿ` (`0 ∈ H` and `∀ x y ∈ H, x ⊕ y ∈ H`),
    and `A` lies inside the single coset `a0 ⊕ H` (`∀ a ∈ A, a ⊕ a0 ∈ H`)! -/
theorem marton_f2_freiman_three_halves_subgroup (n : Nat) (A : Nat → Bool) (a0 : Nat)
    (ha0 : a0 < 2 ^ n) (hAa0 : A a0 = true)
    (hsmall : 2 * cardF2 n (inSumsetF2 n A) < 3 * cardF2 n A) :
    let H := inSumsetF2 n A
    H 0 = true ∧
    (∀ x y, x < 2 ^ n → y < 2 ^ n → H x = true → H y = true → H (x ^^^ y) = true) ∧
    (∀ a, a < 2 ^ n → A a = true → H (a ^^^ a0) = true) := by
  intro H
  -- Shift `A` to `A' x := A (x ^^^ a0)` so `0 ∈ A'`, `|A'| = |A|`, and `A' ⊕ A' = H`!
  let A' : Nat → Bool := fun x => A (x ^^^ a0)
  have hA'0 : A' 0 = true := by dsimp only [A']; rw [xor_zero_left]; exact hAa0
  have hcardA' : cardF2 n A' = cardF2 n A :=
    sumNat_xor_shift n a0 ha0 (fun x => if A x then 1 else 0)
  have hH_eq : ∀ s, s < 2 ^ n → (H s = true ↔ ∃ x, x < 2 ^ n ∧ A' x = true ∧ A' (x ^^^ s) = true) := by
    intro s hs; dsimp only [H]
    rw [inSumsetF2_iff]
    constructor
    · rintro ⟨x, hx, hAx, hAxs⟩
      refine ⟨x ^^^ a0, xor_lt_two_pow n x a0 hx ha0, ?_, ?_⟩
      · dsimp only [A']; rw [xor_cancel_right]; exact hAx
      · dsimp only [A']
        have : (x ^^^ a0) ^^^ s ^^^ a0 = x ^^^ s := by
          calc ((x ^^^ a0) ^^^ s) ^^^ a0
              = (x ^^^ a0) ^^^ (s ^^^ a0) := xor_assoc_f2 (x ^^^ a0) s a0
            _ = x ^^^ (a0 ^^^ (a0 ^^^ s)) := by rw [xor_comm_f2 s a0, xor_assoc_f2 x a0 (a0 ^^^ s)]
            _ = x ^^^ s := by rw [xor_cancel_left]
        rw [this]; exact hAxs
    · rintro ⟨x, hx, hAx, hAxs⟩
      refine ⟨x ^^^ a0, xor_lt_two_pow n x a0 hx ha0, hAx, ?_⟩
      dsimp only [A'] at hAxs
      have : (x ^^^ a0) ^^^ s = (x ^^^ s) ^^^ a0 := by
        rw [xor_assoc_f2, xor_comm_f2 a0 s, ← xor_assoc_f2]
      rw [this]; exact hAxs
  have hA'_sub_H : ∀ x, x < 2 ^ n → A' x = true → H x = true := fun x hx hAx =>
    (hH_eq x hx).mpr ⟨0, Nat.pow_pos (by decide), hA'0, by rw [xor_zero_left]; exact hAx⟩
  -- Key Step: Triple-sum closure! For ALL `b, c, d ∈ A'`, `b ^^^ c ^^^ d ∈ H`!
  have htriple : ∀ b c d, b < 2 ^ n → c < 2 ^ n → d < 2 ^ n →
      A' b = true → A' c = true → A' d = true → H (b ^^^ c ^^^ d) = true := by
    intro b c d hb hc hd hAb hAc hAd
    -- Define `S1(x) := A' x && A' (x ^^^ b)`:
    -- Every `x` with `A' x = true` has `x ∈ H`, and every `x` with `A' (x ^^^ b) = true` has `x ∈ H`!
    -- So `(if A' x then 1 else 0) + (if A' (x ^^^ b) then 1 else 0) ≤ (if H x then 1 else 0) + (if S1 x then 1 else 0)`!
    let S1 : Nat → Bool := fun x => A' x && A' (x ^^^ b)
    have hS1_size : 2 * cardF2 n A' ≤ cardF2 n H + cardF2 n S1 := by
      have hshift_b : cardF2 n (fun x => A' (x ^^^ b)) = cardF2 n A' :=
        sumNat_xor_shift n b hb (fun x => if A' x then 1 else 0)
      have hpt : ∀ x, x < 2 ^ n →
          (if A' x then 1 else 0) + (if A' (x ^^^ b) then 1 else 0)
          ≤ (if H x then 1 else 0) + (if S1 x then 1 else 0) := by
        intro x hx
        dsimp only [S1]
        by_cases h1 : A' x = true
        · have hHx := hA'_sub_H x hx h1
          by_cases h2 : A' (x ^^^ b) = true <;> simp [h1, h2, hHx]
        · by_cases h2 : A' (x ^^^ b) = true
          · have hHx : H x = true := (hH_eq x hx).mpr ⟨b, hb, hAb, by rw [xor_comm_f2]; exact h2⟩
            simp [h1, h2, hHx]
          · simp [h1, h2]
      have hsum := sumNat_le (2 ^ n) _ _ hpt
      rw [sumNat_add, sumNat_add] at hsum
      change cardF2 n A' + cardF2 n (fun x => A' (x ^^^ b)) ≤ cardF2 n H + cardF2 n S1 at hsum
      rw [hshift_b] at hsum; omega
    -- Now compare `S1 ⊕ c ⊆ H` and `A' ⊕ d ⊆ H`!
    -- Sum of their sizes is `|S1| + |A'| ≥ 3|A'| - |H| > |H|`!
    -- Therefore some `u < 2^n` satisfies `S1 (u ^^^ c) = true ∧ A' (u ^^^ d) = true`!
    have hex_u : ∃ u, u < 2 ^ n ∧ S1 (u ^^^ c) = true ∧ A' (u ^^^ d) = true := by
      by_cases hex : ∃ u, u < 2 ^ n ∧ S1 (u ^^^ c) = true ∧ A' (u ^^^ d) = true
      · exact hex
      · exfalso
        have hdisj : ∀ u, u < 2 ^ n →
            (if S1 (u ^^^ c) then 1 else 0) + (if A' (u ^^^ d) then 1 else 0)
            ≤ if H u then 1 else 0 := by
          intro u hu
          by_cases h1 : S1 (u ^^^ c) = true
          · by_cases h2 : A' (u ^^^ d) = true
            · exact absurd ⟨u, hu, h1, h2⟩ hex
            · have hA1 : A' (u ^^^ c) = true := by dsimp only [S1] at h1; cases h : A' (u ^^^ c) <;> simp [h] at h1; rfl
              have hHu : H u = true := (hH_eq u hu).mpr ⟨c, hc, hAc, by rw [xor_comm_f2]; exact hA1⟩
              simp [h1, h2, hHu]
          · by_cases h2 : A' (u ^^^ d) = true
            · have hHu : H u = true := (hH_eq u hu).mpr ⟨d, hd, hAd, by rw [xor_comm_f2]; exact h2⟩
              simp [h1, h2, hHu]
            · simp [h1, h2]
        have hsum := sumNat_le (2 ^ n) _ _ hdisj
        rw [sumNat_add] at hsum
        have hsc : cardF2 n (fun u => S1 (u ^^^ c)) = cardF2 n S1 :=
          sumNat_xor_shift n c hc (fun u => if S1 u then 1 else 0)
        have had : cardF2 n (fun u => A' (u ^^^ d)) = cardF2 n A' :=
          sumNat_xor_shift n d hd (fun u => if A' u then 1 else 0)
        change cardF2 n (fun u => S1 (u ^^^ c)) + cardF2 n (fun u => A' (u ^^^ d)) ≤ cardF2 n H at hsum
        rw [hsc, had] at hsum
        dsimp only [H] at hsum hS1_size
        omega
    obtain ⟨u, hu, hS1u, hA'ud⟩ := hex_u
    have hsb : A' ((u ^^^ c) ^^^ b) = true := by
      dsimp only [S1] at hS1u
      cases h1 : A' (u ^^^ c) <;> cases h2 : A' ((u ^^^ c) ^^^ b) <;> simp [h1, h2] at hS1u
      rfl
    have hlt_sb : (u ^^^ c) ^^^ b < 2 ^ n := xor_lt_two_pow n (u ^^^ c) b (xor_lt_two_pow n u c hu hc) hb
    have hkey : ((u ^^^ c) ^^^ b) ^^^ (b ^^^ c ^^^ d) = u ^^^ d := by
      calc ((u ^^^ c) ^^^ b) ^^^ (b ^^^ c ^^^ d)
          = (u ^^^ c) ^^^ (b ^^^ (b ^^^ (c ^^^ d))) := by rw [xor_assoc_f2 (u ^^^ c) b, xor_assoc_f2 b c d]
        _ = (u ^^^ c) ^^^ (c ^^^ d) := by rw [xor_cancel_left]
        _ = u ^^^ (c ^^^ (c ^^^ d)) := by rw [xor_assoc_f2]
        _ = u ^^^ d := by rw [xor_cancel_left]
    exact (hH_eq (b ^^^ c ^^^ d) (xor_lt_two_pow n (b ^^^ c) d (xor_lt_two_pow n b c hb hc) hd)).mpr
      ⟨(u ^^^ c) ^^^ b, hlt_sb, hsb, by rw [hkey]; exact hA'ud⟩
  -- Now prove `H` is a subgroup:
  refine ⟨?_, ?_, ?_⟩
  · exact (hH_eq 0 (Nat.pow_pos (by decide))).mpr ⟨0, Nat.pow_pos (by decide), hA'0, hA'0⟩
  · intro x y hx hy hHx hHy
    obtain ⟨b1, hb1, hAb1, hAb2⟩ := (hH_eq x hx).mp hHx
    obtain ⟨c1, hc1, hAc1, hAc2⟩ := (hH_eq y hy).mp hHy
    -- We have `x = b1 ^^^ (b1 ^^^ x)` with `b1, b2 ∈ A'` and `y = c1 ^^^ (c1 ^^^ y)` with `c1, c2 ∈ A'`.
    -- By `htriple`, `b1 ^^^ b2 ^^^ c1 ∈ H`, so `b1 ^^^ b2 ^^^ c1 = d1 ^^^ d2` for some `d1, d2 ∈ A'`!
    -- Then `x ^^^ y = (b1 ^^^ b2 ^^^ c1) ^^^ c2 = d1 ^^^ d2 ^^^ c2 ∈ H` by `htriple` again!!
    let b2 := b1 ^^^ x
    let c2 := c1 ^^^ y
    have hb2 : b2 < 2 ^ n := xor_lt_two_pow n b1 x hb1 hx
    have hc2 : c2 < 2 ^ n := xor_lt_two_pow n c1 y hc1 hy
    have h3in : H (b1 ^^^ b2 ^^^ c1) = true := htriple b1 b2 c1 hb1 hb2 hc1 hAb1 hAb2 hAc1
    obtain ⟨d1, hd1, hAd1, hAd2⟩ := (hH_eq (b1 ^^^ b2 ^^^ c1) (xor_lt_two_pow n (b1 ^^^ b2) c1 (xor_lt_two_pow n b1 b2 hb1 hb2) hc1)).mp h3in
    let d2 := d1 ^^^ (b1 ^^^ b2 ^^^ c1)
    have hd2 : d2 < 2 ^ n := xor_lt_two_pow n d1 _ hd1 (xor_lt_two_pow n (b1 ^^^ b2) c1 (xor_lt_two_pow n b1 b2 hb1 hb2) hc1)
    have h4in : H (d1 ^^^ d2 ^^^ c2) = true := htriple d1 d2 c2 hd1 hd2 hc2 hAd1 hAd2 hAc2
    have hxy_eq : d1 ^^^ d2 ^^^ c2 = x ^^^ y := by
      dsimp only [d2, b2, c2]
      rw [xor_cancel_left d1, xor_cancel_left b1, xor_assoc_f2 x c1 (c1 ^^^ y), xor_cancel_left c1]
    rwa [hxy_eq] at h4in
  · intro a ha hAa
    exact (inSumsetF2_iff n (a ^^^ a0) A).mpr ⟨a, ha, hAa, by rw [xor_cancel_left]; exact hAa0⟩

end RothFrontier.MartonPFREntropicF2
