/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1B — Unconditional Roth's Theorem (1953) over the Integers ℤ &
Physical-Space Kelley–Meka (2023) Spectral Positivity / Sifting Engine:

Part A (Roth 1953 over ℤ, ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `π`):
  1. Exact rational finite sums, rational Cauchy–Schwarz, and zero-wrap dyadic
     embedding `[0, N) ↪ ℤ/Qℤ` with `Q = 2^(k+2) ∈ [2N, 4N)`.
  2. Arbitrary-precision approximate Parseval identity and 3-AP Fourier counting
     identity driven by `QTrig.QComplex.exists_master_dyadic_root`.
  3. Unconditional large Fourier mode extraction (`bnorm (hat f r) ≥ (1/300) α² N`)
     for every 3-AP-free subset `A ⊆ [0, N)` of density `α ≥ 1/D` and `N ≥ 20 D³`.
  4. Zero-Mathlib Dirichlet Pigeonhole (`q ∈ [1, L]` with `dist_Q(q r) ≤ Q / L`)
     + linear telescoping phase Lipschitz bound `bnorm (z^(q r) - 1) ≤ 801 / L`.
  5. Partition of `[0, N)` into length-`M` step-`q` arithmetic progressions yielding
     strict density increment `α ↦ α + α² / 2400` on a 3-AP-free sub-progression.
  6. Well-founded density-increment induction proving **Roth's Theorem (1953) over ℤ**:
     `∀ D ≥ 1, ∃ N0 ≥ 1, ∀ N ≥ N0, ∀ A, Is3APFreeInt N A → D * cardSet N A < N`.

Part B (Kelley–Meka 2023 Physical-Space Spectral Positivity & Sifting Core):
  1. Exact difference-fiber sum-of-squares identity for ALL `p ≥ 1`, ALL `N ≥ 1`,
     and ALL `f : ℤ/Nℤ → ℤ`:
     `∑_x (f ∘ f)(x)^p = ∑_{d ∈ (ℤ/Nℤ)^{p-1}} (∑_y f(y) ∏_i f(y + d_i))^2 ≥ 0`.
  2. Physical-space Cauchy–Schwarz for convolution vs autocorrelation for ALL `p ≥ 1`:
     `(∑_x (f * g)(x)^p)^2 ≤ (∑_x (f ∘ f)(x)^p) * (∑_x (g ∘ g)(x)^p)`.
  3. Exact `p`-th moment domination `-(∑ (f ∘ f)^p) ≤ ∑ (f * f)^p ≤ ∑ (f ∘ f)^p` for ALL `p ≥ 1`.
  4. Exact `p`-tuple dependent-random-choice sifting lemma extracting a dense common
     intersection fiber whenever the `p`-th autocorrelation moment exceeds threshold.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import RothFrontier.QTrig
import RothFrontier.FinSumCore

namespace RothFrontier.RothIntegers1953

open RothFrontier.QTrig
open RothFrontier.QTrig.QComplex
open RothFrontier.FinSumCore

/-! ### Part A.1 — Core Rational & `Nat.sqrt` Helpers + Exact Rational Sums -/

theorem rat_mul_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h := rat_div_pos ha (rat_inv_pos hb)
  rw [Rat.div_def, Rat.inv_inv] at h
  exact h

theorem rat_one_div_le_one_div {a b : Rat} (ha : 0 < a) (hab : a ≤ b) : 1 / b ≤ 1 / a := by
  have hb : 0 < b := by grind
  apply rat_div_le_of_le_mul hb
  have hrew : 1 / a * b = b / a := by simp only [Rat.div_def]; grind
  rw [hrew]
  apply rat_le_div_of_mul_le ha
  grind

theorem rat_le_of_sq_le_sq {x B : Rat} (_hx : 0 ≤ x) (hB : 0 ≤ B) (hsq : x * x ≤ B * B) : x ≤ B := by
  by_cases hle : x ≤ B
  · exact hle
  · exfalso
    have ha : 0 < x - B := by grind
    have hb : 0 < x + B := by grind
    have hc : 0 < (x - B) * (x + B) := rat_mul_pos ha hb
    grind

theorem le_sqrt_of_sq_le (a N : Nat) (h : a * a ≤ N) : a ≤ Nat.sqrt N := by
  by_cases hle : a ≤ Nat.sqrt N
  · exact hle
  · exfalso
    have h1 : Nat.sqrt N + 1 ≤ a := by omega
    have h2 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ a * a := Nat.mul_le_mul h1 h1
    have h3 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
    omega

def sumRat : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumRat n f + f n

theorem sumRat_zero (N : Nat) : sumRat N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ k ih => simp only [sumRat, ih]; grind

theorem sumRat_add (N : Nat) (f g : Nat → Rat) :
    sumRat N (fun i => f i + g i) = sumRat N f + sumRat N g := by
  induction N with | zero => simp only [sumRat]; grind | succ k ih => simp only [sumRat, ih]; grind

theorem sumRat_sub (N : Nat) (f g : Nat → Rat) :
    sumRat N (fun i => f i - g i) = sumRat N f - sumRat N g := by
  induction N with | zero => simp only [sumRat]; grind | succ k ih => simp only [sumRat, ih]; grind

theorem sumRat_mul_left (N : Nat) (c : Rat) (f : Nat → Rat) :
    sumRat N (fun i => c * f i) = c * sumRat N f := by
  induction N with | zero => simp [sumRat] | succ k ih => simp only [sumRat, ih]; grind

theorem sumRat_mul_right (N : Nat) (f : Nat → Rat) (c : Rat) :
    sumRat N (fun i => f i * c) = sumRat N f * c := by
  induction N with | zero => simp [sumRat] | succ k ih => simp only [sumRat, ih]; grind

theorem sumRat_const (N : Nat) (c : Rat) : sumRat N (fun _ => c) = (N : Rat) * c := by
  induction N with
  | zero => simp [sumRat]
  | succ k ih =>
    simp only [sumRat, ih]
    have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hc]; grind

theorem sumRat_congr (N : Nat) (f g : Nat → Rat) (h : ∀ i, i < N → f i = g i) :
    sumRat N f = sumRat N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumRat, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRat_nonneg (N : Nat) (f : Nat → Rat) (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumRat N f := by
  induction N with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumRat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    grind

theorem sumRat_le (N : Nat) (f g : Nat → Rat) (h : ∀ i, i < N → f i ≤ g i) :
    sumRat N f ≤ sumRat N g := by
  induction N with
  | zero => exact Rat.le_refl
  | succ k ih =>
    simp only [sumRat]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    grind

theorem sumRat_swap (M N : Nat) (F : Nat → Nat → Rat) :
    sumRat M (fun i => sumRat N (fun j => F i j)) =
    sumRat N (fun j => sumRat M (fun i => F i j)) := by
  induction M with
  | zero => simp only [sumRat]; exact (sumRat_zero N).symm
  | succ m ih => simp only [sumRat, ih, ← sumRat_add]

theorem sumRat_ite_eq (M k : Nat) (hk : k < M) (v : Rat) :
    sumRat M (fun y => if y = k then v else 0) = v := by
  induction M with
  | zero => omega
  | succ m ih =>
    simp only [sumRat]
    by_cases hkm : k = m
    · subst hkm
      have hz : sumRat k (fun y => if y = k then v else 0) = 0 := by
        rw [sumRat_congr k _ (fun _ => 0) (fun y hy => by simp [Nat.ne_of_lt hy])]
        exact sumRat_zero k
      simp only [hz, ↓reduceIte]; grind
    · have hne : m ≠ k := fun e => hkm e.symm
      simp only [hne, ↓reduceIte, ih (by omega)]; grind

theorem sumRat_split (a b : Nat) (F : Nat → Rat) :
    sumRat (a + b) F = sumRat a F + sumRat b (fun t => F (a + t)) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumRat]; grind
  | succ d ih => rw [Nat.add_succ, sumRat, sumRat, ih]; grind

theorem qabs_sumRat_le (N : Nat) (f : Nat → Rat) :
    qabs (sumRat N f) ≤ sumRat N (fun i => qabs (f i)) := by
  induction N with
  | zero => simp [sumRat, qabs_zero]
  | succ k ih =>
    simp only [sumRat]
    have h1 := qabs_add_le (sumRat k f) (f k)
    grind

/-- Exact Lagrange-identity Cauchy–Schwarz inequality for `sumRat`. -/
theorem sumRat_cauchy_schwarz (N : Nat) (f g : Nat → Rat) :
    sumRat N (fun i => f i * g i) * sumRat N (fun i => f i * g i)
    ≤ sumRat N (fun i => f i * f i) * sumRat N (fun i => g i * g i) := by
  have hlag : 0 ≤ sumRat N (fun i => sumRat N (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) := by
    apply sumRat_nonneg; intro i _; apply sumRat_nonneg; intro j _; exact rat_sq_nonneg _
  have hexp :
      sumRat N (fun i => sumRat N (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i)))
      = 2 * (sumRat N (fun i => f i * f i) * sumRat N (fun j => g j * g j))
        - 2 * (sumRat N (fun i => f i * g i) * sumRat N (fun j => f j * g j)) := by
    have hpt : ∀ i j,
        (f i * g j - f j * g i) * (f i * g j - f j * g i)
        = ((f i * f i) * (g j * g j) + (g i * g i) * (f j * f j)) - 2 * ((f i * g i) * (f j * g j)) := by
      intro i j; grind
    rw [sumRat_congr N _ _ (fun i _ => sumRat_congr N _ _ (fun j _ => hpt i j))]
    simp only [sumRat_sub, sumRat_add, sumRat_mul_left, sumRat_mul_right]
    grind
  rw [hexp] at hlag; grind

/-! ### Part A.2 — `QComplex` Scaling, Sum Bounds & Linear Telescoping Lipschitz -/

theorem scale_add (c : Rat) (z w : QComplex) : scale c (z + w) = scale c z + scale c w :=
  ext (by change c * (z.re + w.re) = c * z.re + c * w.re; grind)
      (by change c * (z.im + w.im) = c * z.im + c * w.im; grind)

theorem scale_mul_left (c : Rat) (z w : QComplex) : scale c z * w = scale c (z * w) :=
  ext (by change (c * z.re) * w.re - (c * z.im) * w.im = c * (z.re * w.re - z.im * w.im); grind)
      (by change (c * z.re) * w.im + (c * z.im) * w.re = c * (z.re * w.im + z.im * w.re); grind)

theorem scale_mul_right (c : Rat) (z w : QComplex) : z * scale c w = scale c (z * w) := by
  rw [mul_comm, scale_mul_left, mul_comm]

theorem scale_scale (a b : Rat) (z : QComplex) : scale a (scale b z) = scale (a * b) z :=
  ext (by change a * (b * z.re) = (a * b) * z.re; grind)
      (by change a * (b * z.im) = (a * b) * z.im; grind)

theorem scale_conj (c : Rat) (z : QComplex) : conj (scale c z) = scale c (conj z) :=
  ext rfl (by change -(c * z.im) = c * (-z.im); grind)

theorem zero_mul_qc (z : QComplex) : zero * z = zero :=
  ext (by change 0 * z.re - 0 * z.im = 0; grind)
      (by change 0 * z.im + 0 * z.re = 0; grind)

theorem bnorm_scale (c : Rat) (z : QComplex) : bnorm (scale c z) = qabs c * bnorm z := by
  unfold bnorm scale; simp only [qabs_mul]; grind

theorem re_sumQC (N : Nat) (f : Nat → QComplex) :
    (sumQC N f).re = sumRat N (fun i => (f i).re) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumQC, sumRat]
    change (sumQC k f).re + (f k).re = sumRat k (fun i => (f i).re) + (f k).re
    rw [ih]

theorem qabs_re_le_bnorm (z : QComplex) : qabs z.re ≤ bnorm z := by
  unfold bnorm; have := qabs_nonneg z.im; grind

theorem bnorm_sumQC_le_sumRat (N : Nat) (f : Nat → QComplex) :
    bnorm (sumQC N f) ≤ sumRat N (fun i => bnorm (f i)) := by
  induction N with
  | zero => simp [sumQC, sumRat, bnorm_zero]
  | succ k ih =>
    simp only [sumQC, sumRat]
    have h1 := bnorm_add_le (sumQC k f) (f k)
    grind

theorem sumQC_scale_left (N : Nat) (c : Rat) (f : Nat → QComplex) :
    sumQC N (fun i => scale c (f i)) = scale c (sumQC N f) := by
  induction N with
  | zero => exact ext (by change 0 = c * 0; grind) (by change 0 = c * 0; grind)
  | succ k ih => simp only [sumQC, ih, scale_add]

theorem sumQC_mul_right (N : Nat) (f : Nat → QComplex) (c : QComplex) :
    sumQC N (fun i => f i * c) = sumQC N f * c := by
  have h1 := sumQC_mul_left N c f
  rw [mul_comm] at h1
  rw [← h1]; apply sumQC_congr; intro i _; exact mul_comm _ _

theorem sumQC_real (N : Nat) (f : Nat → Rat) :
    sumQC N (fun i => scale (f i) one) = ⟨sumRat N f, 0⟩ := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumQC, sumRat, ih]
    exact ext (by change sumRat k f + f k * 1 = sumRat k f + f k; grind)
              (by change 0 + f k * 0 = 0; grind)

theorem sumQC_split (a b : Nat) (F : Nat → QComplex) :
    sumQC (a + b) F = sumQC a F + sumQC b (fun t => F (a + t)) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumQC]
    exact ext (by change _ = _ + 0; grind) (by change _ = _ + 0; grind)
  | succ d ih =>
    rw [Nat.add_succ, sumQC, sumQC, ih]
    exact ext (by change (_ + _) + _ = _ + (_ + _); grind) (by change (_ + _) + _ = _ + (_ + _); grind)

/-- **Linear Telescoping Power-Lipschitz Bound (NO `2^s` blowup!):**
    If `bnorm (pow w t) ≤ 2` for all `t < s`, then `bnorm (pow w s - one) ≤ 2 * s * bnorm (w - one)`. -/
theorem bnorm_pow_sub_one_linear (w : QComplex) :
    ∀ s : Nat, (∀ t, t < s → bnorm (pow w t) ≤ 2) →
      bnorm (pow w s - one) ≤ 2 * (s : Rat) * bnorm (w - one) := by
  intro s
  induction s with
  | zero => intro _; rw [pow, sub_self, bnorm_zero]; simp
  | succ k ih =>
    intro hbd
    have hsplit : pow w (k + 1) - one = (pow w k - one) + pow w k * (w - one) := by
      rw [pow, mul_sub, mul_one]
      exact ext (by change (pow w k * w).re - 1 = ((pow w k).re - 1) + ((pow w k * w).re - (pow w k).re); grind)
                (by change (pow w k * w).im - 0 = ((pow w k).im - 0) + ((pow w k * w).im - (pow w k).im); grind)
    rw [hsplit]
    have h1 := bnorm_add_le (pow w k - one) (pow w k * (w - one))
    have h2 := ih (fun t ht => hbd t (by omega))
    have h3 := Rat.le_trans (bnorm_mul_le (pow w k) (w - one))
                 (Rat.mul_le_mul_of_nonneg_right (hbd k (by omega)) (bnorm_nonneg (w - one)))
    have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hc]; grind

/-- **Linear Telescoping Period-Error Bound:**
    If `bnorm (pow z (Q * j)) ≤ 2` for all `j < q`, then `bnorm (pow z (Q * q) - one) ≤ 2 * q * bnorm (pow z Q - one)`. -/
theorem bnorm_pow_Q_mul_sub_one (z : QComplex) (Q : Nat) (q : Nat)
    (hbd : ∀ j, j < q → bnorm (pow z (Q * j)) ≤ 2) :
    bnorm (pow z (Q * q) - one) ≤ 2 * (q : Rat) * bnorm (pow z Q - one) := by
  rw [pow_mul]
  exact bnorm_pow_sub_one_linear (pow z Q) q (fun j hj => by rw [← pow_mul]; exact hbd j hj)

/-! ### Part A.3 — Zero-Wrap Dyadic Modulus & Dirichlet Pigeonhole -/

/-- For every `N ≥ 2`, there exists `k : Nat` with `2 * N ≤ 2^(k + 2) < 4 * N`. -/
theorem exists_dyadic_modulus (N : Nat) (hN : 2 ≤ N) :
    ∃ k : Nat, 2 * N ≤ 2 ^ (k + 2) ∧ 2 ^ (k + 2) < 4 * N := by
  have haux : ∀ M : Nat, 4 ≤ M → ∃ k : Nat, M ≤ 2 ^ (k + 2) ∧ 2 ^ (k + 2) < 2 * M := by
    intro M
    induction M using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases h4 : m ≤ 4
      · refine ⟨0, ?_, ?_⟩ <;> (have : 2 ^ 2 = 4 := rfl; omega)
      · by_cases h7 : m ≤ 7
        · refine ⟨1, ?_, ?_⟩ <;> (have : 2 ^ 3 = 8 := rfl; omega)
        · obtain ⟨k, hk1, hk2⟩ := ih (m / 2) (by omega) (by omega)
          by_cases hfit : m ≤ 2 ^ (k + 3)
          · refine ⟨k + 1, hfit, ?_⟩
            rw [Nat.pow_succ]; omega
          · refine ⟨k + 2, ?_, ?_⟩
            · rw [Nat.pow_succ, Nat.pow_succ]; omega
            · rw [Nat.pow_succ]; omega
  obtain ⟨k, hk1, hk2⟩ := haux (2 * N) (by omega)
  exact ⟨k, hk1, by omega⟩

/-- **Zero-Mathlib Finite Collision Lemma:**
    Any map `f : [0, L + 1) → [0, L)` has two distinct inputs `i < j ≤ L` with `f i = f j`. -/
theorem exists_collision_range (L : Nat) (f : Nat → Nat) (hf : ∀ i, i ≤ L → f i < L) :
    ∃ i j : Nat, i < j ∧ j ≤ L ∧ f i = f j := by
  by_cases hex : ∃ i j : Nat, i < j ∧ j ≤ L ∧ f i = f j
  · exact hex
  · exfalso
    have hinj : ∀ a b, a ≤ L → b ≤ L → f a = f b → a = b := by
      intro a b ha hb hab
      by_cases hlt : a < b
      · exact absurd ⟨a, b, hlt, hb, hab⟩ hex
      · by_cases hgt : b < a
        · exact absurd ⟨b, a, hgt, ha, hab.symm⟩ hex
        · omega
    have hrow : sumFin (L + 1) (fun i => sumFin L (fun y => if f i == y then (1 : Int) else 0)) = ((L + 1 : Nat) : Int) := by
      have h1 : sumFin (L + 1) (fun i => sumFin L (fun y => if f i == y then (1 : Int) else 0))
              = sumFin (L + 1) (fun _ => (1 : Int)) := by
        apply sumFin_congr; intro i hi
        have hfi : f i < L := hf i (by omega)
        rw [sumFin_congr L _ (fun y => if y = f i then (1 : Int) else 0) (fun y _ => by
          by_cases h : y = f i
          · subst h; simp
          · simp [h, beq_false_of_ne (fun e => h e.symm)])]
        exact sumFin_ite_eq L (f i) hfi 1
      rw [h1, sumFin_const, Int.mul_one]
    have hcol : sumFin L (fun y => sumFin (L + 1) (fun i => if f i == y then (1 : Int) else 0)) ≤ (L : Int) := by
      have h1 : sumFin L (fun y => sumFin (L + 1) (fun i => if f i == y then (1 : Int) else 0))
              ≤ sumFin L (fun _ => (1 : Int)) := by
        apply sumFin_le; intro y _
        by_cases hpre : ∃ i0, i0 ≤ L ∧ f i0 = y
        · obtain ⟨i0, hi0, hfi0⟩ := hpre
          have hle : sumFin (L + 1) (fun i => if f i == y then (1 : Int) else 0)
                   ≤ sumFin (L + 1) (fun i => if i = i0 then (1 : Int) else 0) := by
            apply sumFin_le; intro i hi
            by_cases hfi : f i = y
            · have heq := hinj i i0 (by omega) hi0 (hfi.trans hfi0.symm)
              subst heq; simp [hfi]
            · simp [beq_false_of_ne hfi]; split <;> omega
          rw [sumFin_ite_eq (L + 1) i0 (by omega) 1] at hle
          exact hle
        · have hz : sumFin (L + 1) (fun i => if f i == y then (1 : Int) else 0) = 0 := by
            rw [sumFin_congr (L + 1) _ (fun _ => 0) (fun i hi => by
              have hne : f i ≠ y := fun h => hpre ⟨i, by omega, h⟩
              simp [beq_false_of_ne hne])]
            exact sumFin_zero (L + 1)
          omega
      rw [sumFin_const, Int.mul_one] at h1; exact h1
    rw [sumFin_swap] at hrow
    omega

/-- **Dirichlet's Pigeonhole Approximation Theorem mod `Q`:**
    For EVERY `Q ≥ 1`, `L ≥ 1`, and `r : Nat`, there exists `q ∈ [1, L]` such that
    `(q * r) % Q ≤ Q / L ∨ Q - (q * r) % Q ≤ Q / L`. -/
theorem exists_dirichlet_step (Q L r : Nat) (hQ : 0 < Q) (hL : 0 < L) :
    ∃ q : Nat, 1 ≤ q ∧ q ≤ L ∧ ((q * r) % Q ≤ Q / L ∨ Q - (q * r) % Q ≤ Q / L) := by
  let W : Nat := Q / L + 1
  have hW_pos : 0 < W := Nat.succ_pos (Q / L)
  have hLW_gt : Q < L * W := by
    calc Q = L * (Q / L) + Q % L := (Nat.div_add_mod Q L).symm
      _ < L * (Q / L) + L := Nat.add_lt_add_left (Nat.mod_lt Q hL) _
      _ = L * W := by dsimp only [W]; rw [Nat.mul_add, Nat.mul_one]
  let bucket (i : Nat) : Nat := ((i * r) % Q) / W
  have hbucket_lt : ∀ i, i ≤ L → bucket i < L := by
    intro i _
    dsimp only [bucket]
    apply Nat.div_lt_of_lt_mul
    have := Nat.mod_lt (i * r) hQ
    rw [Nat.mul_comm W L]; omega
  obtain ⟨i, j, hij, hjL, hbeq⟩ := exists_collision_range L bucket hbucket_lt
  let q := j - i
  refine ⟨q, by omega, by omega, ?_⟩
  let a := (i * r) % Q
  let b := (j * r) % Q
  have ha_lt : a < Q := Nat.mod_lt _ hQ
  have hb_lt : b < Q := Nat.mod_lt _ hQ
  have hab_diff : (a ≤ b ∧ b - a ≤ Q / L) ∨ (b ≤ a ∧ a - b ≤ Q / L) := by
    have ha_dm := Nat.div_add_mod a W
    have hb_dm := Nat.div_add_mod b W
    have ha_m := Nat.mod_lt a hW_pos
    have hb_m := Nat.mod_lt b hW_pos
    have hq_eq : W * (a / W) = W * (b / W) := congrArg (W * ·) hbeq
    have hW_def : W = Q / L + 1 := rfl
    omega
  have hj_eq : j * r = i * r + q * r := by
    have : j = i + q := by omega
    rw [this, Nat.add_mul]
  have hmod_sub : ∀ x : Nat, Q ≤ x → x < 2 * Q → x % Q = x - Q := fun x hx1 hx2 => by
    calc x % Q = (Q + (x - Q)) % Q := by congr 1; omega
      _ = (x - Q) % Q := Nat.add_mod_left Q (x - Q)
      _ = x - Q := Nat.mod_eq_of_lt (by omega)
  by_cases hle : a ≤ b
  · left
    have hdiff : b - a ≤ Q / L := by
      rcases hab_diff with ⟨_, hd⟩ | ⟨hba, _⟩
      · exact hd
      · omega
    have hmod : (q * r) % Q = b - a := by
      have h1 : b = (a + (q * r) % Q) % Q := by
        dsimp only [a, b]; rw [hj_eq, Nat.add_mod]
      have hqr_lt : (q * r) % Q < Q := Nat.mod_lt _ hQ
      by_cases hsum : a + (q * r) % Q < Q
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · rw [hmod_sub (a + (q * r) % Q) (by omega) (by omega)] at h1; omega
    omega
  · right
    have hdiff : a - b ≤ Q / L := by
      rcases hab_diff with ⟨hab, _⟩ | ⟨_, hd⟩
      · omega
      · exact hd
    have hmod : Q - (q * r) % Q = a - b := by
      have h1 : b = (a + (q * r) % Q) % Q := by
        dsimp only [a, b]; rw [hj_eq, Nat.add_mod]
      have hqr_lt : (q * r) % Q < Q := Nat.mod_lt _ hQ
      by_cases hsum : a + (q * r) % Q < Q
      · rw [Nat.mod_eq_of_lt hsum] at h1; omega
      · rw [hmod_sub (a + (q * r) % Q) (by omega) (by omega)] at h1; omega
    omega

/-! ### Part A.4 — Exact Approximate Parseval & 3-AP Fourier Identities -/

/-- Exact rational Fourier transform `∑_{x=0}^{N-1} g(x) * z^(r * x)`. -/
def qHat (N : Nat) (z : QComplex) (g : Nat → Rat) (r : Nat) : QComplex :=
  sumQC N (fun x => scale (g x) (pow z (r * x)))

/-- Exact negative-double-frequency transform `∑_{w=0}^{N-1} g(w) * conj(z^(2 * r * w))`. -/
def qHatNeg2 (N : Nat) (z : QComplex) (g : Nat → Rat) (r : Nat) : QComplex :=
  sumQC N (fun w => scale (g w) (conj (pow z (2 * r * w))))

/-- Exact 3-AP trilinear count `∑_{x,y,w < N} g1(x) g2(y) g3(w) [x + y = 2w]`. -/
def count3APRat (N : Nat) (g1 g2 g3 : Nat → Rat) : Rat :=
  sumRat N (fun x => sumRat N (fun y => sumRat N (fun w =>
    if x + y = 2 * w then g1 x * g2 y * g3 w else 0)))

/-- Exact approximate orthogonality of `∑_{r=0}^{Q-1} z^(r*u) * conj(z^(r*v))` for `u, v < Q`. -/
theorem approx_ortho_uv (Q : Nat) (z : QComplex) (δ : Rat) (hδ : 0 ≤ δ)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hortho : ∀ d, 1 ≤ d → d < Q → normSq (sumQC Q (fun r => pow z (d * r))) ≤ δ ∧
                                   bnorm (sumQC Q (fun r => pow z (d * r))) ≤ δ)
    (u v : Nat) (hu : u < Q) (hv : v < Q) :
    bnorm (sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)))
           - (if u = v then scale (Q : Rat) one else zero))
    ≤ (2 * (Q : Rat) + 1) * δ := by
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte]
    have hQone : scale (Q : Rat) one = sumQC Q (fun _ => one) := by
      have h1 := sumQC_real Q (fun _ => (1 : Rat))
      rw [sumRat_const] at h1
      have h2 : sumQC Q (fun _ => scale 1 one) = sumQC Q (fun _ => one) :=
        sumQC_congr Q _ _ (fun _ _ => ext (by change 1 * 1 = 1; grind) (by change 1 * 0 = 0; grind))
      rw [h2] at h1; rw [h1]
      exact ext (by change (Q : Rat) * 1 = (Q : Rat) * 1; rfl) (by change (Q : Rat) * 0 = 0; grind)
    rw [hQone, ← sumQC_sub]
    have hle := bnorm_sumQC_le Q (fun r => pow z (r * u) * conj (pow z (r * u)) - one) δ (by
      intro r hr
      rw [mul_conj]
      unfold bnorm one
      change qabs (normSq (pow z (r * u)) - 1) + qabs ((0 : Rat) - 0) ≤ δ
      have h0 : qabs ((0 : Rat) - 0) = 0 := by rw [show (0 : Rat) - 0 = 0 by grind, qabs_zero]
      rw [h0]
      have hru : r * u ≤ 4 * Q * Q := by
        have h1 : r * u ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
        have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q
        omega
      have := (hpow (r * u) hru).2
      grind)
    have hQnn := rat_natCast_nonneg Q
    have h1 : (Q : Rat) * δ ≤ (2 * (Q : Rat) + 1) * δ :=
      Rat.mul_le_mul_of_nonneg_right (by grind) hδ
    exact Rat.le_trans hle h1
  · simp only [huv, ↓reduceIte]
    have hsub0 : ∀ w : QComplex, w - zero = w := fun w =>
      ext (by change w.re - 0 = w.re; grind) (by change w.im - 0 = w.im; grind)
    rw [hsub0]
    by_cases hgt : v < u
    · let d := u - v
      have hd1 : 1 ≤ d := by omega
      have hdQ : d < Q := by omega
      have hmain := (hortho d hd1 hdQ).2
      have hsplit : sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)))
                  = sumQC Q (fun r => pow z (d * r))
                    + sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)) - pow z (d * r)) := by
        rw [← sumQC_add]; apply sumQC_congr; intro r _
        exact ext (by change _ = (pow z (d * r)).re + ((pow z (r * u) * conj (pow z (r * v))).re - (pow z (d * r)).re); grind)
                  (by change _ = (pow z (d * r)).im + ((pow z (r * u) * conj (pow z (r * v))).im - (pow z (d * r)).im); grind)
      rw [hsplit]
      have htri := bnorm_add_le (sumQC Q (fun r => pow z (d * r)))
                     (sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)) - pow z (d * r)))
      have herr := bnorm_sumQC_le Q (fun r => pow z (r * u) * conj (pow z (r * v)) - pow z (d * r)) (2 * δ) (by
        intro r hr
        have hu_eq : r * u = d * r + r * v := by
          have : u = d + v := by omega
          rw [this, Nat.mul_add, Nat.mul_comm r d]
        rw [hu_eq, pow_add, mul_assoc, mul_conj]
        have hfac : pow z (d * r) * ⟨normSq (pow z (r * v)), 0⟩ - pow z (d * r)
                  = scale (normSq (pow z (r * v)) - 1) (pow z (d * r)) := by
          exact ext (by change (pow z (d * r)).re * normSq (pow z (r * v)) - (pow z (d * r)).im * 0 - (pow z (d * r)).re
                             = (normSq (pow z (r * v)) - 1) * (pow z (d * r)).re; grind)
                    (by change (pow z (d * r)).re * 0 + (pow z (d * r)).im * normSq (pow z (r * v)) - (pow z (d * r)).im
                             = (normSq (pow z (r * v)) - 1) * (pow z (d * r)).im; grind)
        rw [hfac, bnorm_scale]
        have hrv : r * v ≤ 4 * Q * Q := by
          have h1 : r * v ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
        have hdr : d * r ≤ 4 * Q * Q := by
          have h1 : d * r ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
        exact Rat.le_trans (rat_mul_le_mul (qabs_nonneg _) (hpow (r * v) hrv).2 (bnorm_nonneg _) (hpow (d * r) hdr).1) (by grind))
      grind
    · let d := v - u
      have hd1 : 1 ≤ d := by omega
      have hdQ : d < Q := by omega
      have hmain : bnorm (sumQC Q (fun r => conj (pow z (d * r)))) ≤ δ := by
        rw [← sumQC_conj]
        have hconj_b : ∀ w : QComplex, bnorm (conj w) = bnorm w := fun w => by
          unfold bnorm conj; simp only [qabs_neg]
        rw [hconj_b]; exact (hortho d hd1 hdQ).2
      have hsplit : sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)))
                  = sumQC Q (fun r => conj (pow z (d * r)))
                    + sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)) - conj (pow z (d * r))) := by
        rw [← sumQC_add]; apply sumQC_congr; intro r _
        exact ext (by change _ = (conj (pow z (d * r))).re + ((pow z (r * u) * conj (pow z (r * v))).re - (conj (pow z (d * r))).re); grind)
                  (by change _ = (conj (pow z (d * r))).im + ((pow z (r * u) * conj (pow z (r * v))).im - (conj (pow z (d * r))).im); grind)
      rw [hsplit]
      have htri := bnorm_add_le (sumQC Q (fun r => conj (pow z (d * r))))
                     (sumQC Q (fun r => pow z (r * u) * conj (pow z (r * v)) - conj (pow z (d * r))))
      have herr := bnorm_sumQC_le Q (fun r => pow z (r * u) * conj (pow z (r * v)) - conj (pow z (d * r))) (2 * δ) (by
        intro r hr
        have hv_eq : r * v = r * u + d * r := by
          have : v = u + d := by omega
          rw [this, Nat.mul_add, Nat.mul_comm r d]
        rw [hv_eq, pow_add, conj_mul, ← mul_assoc, mul_conj]
        have hfac : ⟨normSq (pow z (r * u)), 0⟩ * conj (pow z (d * r)) - conj (pow z (d * r))
                  = scale (normSq (pow z (r * u)) - 1) (conj (pow z (d * r))) := by
          exact ext (by change normSq (pow z (r * u)) * (conj (pow z (d * r))).re - 0 * (conj (pow z (d * r))).im - (conj (pow z (d * r))).re
                             = (normSq (pow z (r * u)) - 1) * (conj (pow z (d * r))).re; grind)
                    (by change normSq (pow z (r * u)) * (conj (pow z (d * r))).im + 0 * (conj (pow z (d * r))).re - (conj (pow z (d * r))).im
                             = (normSq (pow z (r * u)) - 1) * (conj (pow z (d * r))).im; grind)
        rw [hfac, bnorm_scale]
        have hru : r * u ≤ 4 * Q * Q := by
          have h1 : r * u ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
        have hdr : d * r ≤ 4 * Q * Q := by
          have h1 : d * r ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
        have hcb : bnorm (conj (pow z (d * r))) = bnorm (pow z (d * r)) := by unfold bnorm conj; simp only [qabs_neg]
        rw [hcb]
        exact Rat.le_trans (rat_mul_le_mul (qabs_nonneg _) (hpow (r * u) hru).2 (bnorm_nonneg _) (hpow (d * r) hdr).1) (by grind))
      grind

/-- **Exact Approximate Parseval Identity (`Q ≥ N`):**
    If `|g x| ≤ 1` for all `x < N`, then
    `|∑_{r<Q} normSq (qHat N z g r) - Q * ∑_{x<N} g(x)^2| ≤ N^2 * (2Q + 1) * δ`. -/
theorem approx_parseval (N Q : Nat) (hNQ : N ≤ Q) (z : QComplex) (δ : Rat) (hδ : 0 ≤ δ)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hortho : ∀ d, 1 ≤ d → d < Q → normSq (sumQC Q (fun r => pow z (d * r))) ≤ δ ∧
                                   bnorm (sumQC Q (fun r => pow z (d * r))) ≤ δ)
    (g : Nat → Rat) (hg : ∀ x, x < N → qabs (g x) ≤ 1) :
    qabs (sumRat Q (fun r => normSq (qHat N z g r)) - (Q : Rat) * sumRat N (fun x => g x * g x))
    ≤ (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ := by
  have hlhs : sumRat Q (fun r => normSq (qHat N z g r))
            = (sumQC N (fun x => sumQC N (fun y =>
                scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y))))))).re := by
    have hstep1 : sumRat Q (fun r => normSq (qHat N z g r))
                = (sumQC Q (fun r => qHat N z g r * conj (qHat N z g r))).re := by
      rw [re_sumQC]; apply sumRat_congr; intro r _; rw [mul_conj]
    rw [hstep1]
    have hinner : ∀ r, qHat N z g r * conj (qHat N z g r)
                = sumQC N (fun x => sumQC N (fun y => scale (g x * g y) (pow z (r * x) * conj (pow z (r * y))))) := by
      intro r; unfold qHat
      rw [sumQC_conj, ← sumQC_mul_right]
      apply sumQC_congr; intro x _
      rw [← sumQC_mul_left]
      apply sumQC_congr; intro y _
      rw [scale_conj, scale_mul_left, scale_mul_right, scale_scale]
    rw [sumQC_congr Q _ _ (fun r _ => hinner r), sumQC_swap]
    have h2 : sumQC N (fun x => sumQC Q (fun r => sumQC N (fun y => scale (g x * g y) (pow z (r * x) * conj (pow z (r * y))))))
            = sumQC N (fun x => sumQC N (fun y => sumQC Q (fun r => scale (g x * g y) (pow z (r * x) * conj (pow z (r * y)))))) :=
      sumQC_congr N _ _ (fun x _ => sumQC_swap Q N _)
    rw [h2]
    have h3 : sumQC N (fun x => sumQC N (fun y => sumQC Q (fun r => scale (g x * g y) (pow z (r * x) * conj (pow z (r * y))))))
            = sumQC N (fun x => sumQC N (fun y => scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y)))))) :=
      sumQC_congr N _ _ (fun x _ => sumQC_congr N _ _ (fun y _ => sumQC_scale_left Q _ _))
    rw [h3]
  have hrhs : (Q : Rat) * sumRat N (fun x => g x * g x)
            = (sumQC N (fun x => sumQC N (fun y =>
                scale (g x * g y) (if x = y then scale (Q : Rat) one else zero)))).re := by
    rw [re_sumQC]
    have hpt : ∀ x, x < N →
        (sumQC N (fun y => scale (g x * g y) (if x = y then scale (Q : Rat) one else zero))).re
        = (Q : Rat) * (g x * g x) := by
      intro x hx
      rw [re_sumQC]
      have hite : sumRat N (fun y => (scale (g x * g y) (if x = y then scale (Q : Rat) one else zero)).re)
                = sumRat N (fun y => if y = x then (Q : Rat) * (g x * g x) else 0) := by
        apply sumRat_congr; intro y _
        by_cases hxy : y = x
        · subst hxy; simp only [↓reduceIte]; change (g y * g y) * ((Q : Rat) * 1) = (Q : Rat) * (g y * g y); grind
        · have hne : x ≠ y := fun e => hxy e.symm
          simp only [hxy, hne, ↓reduceIte]; change (g x * g y) * 0 = 0; grind
      rw [hite]
      exact sumRat_ite_eq N x hx _
    rw [sumRat_congr N _ _ hpt, sumRat_mul_left]
  rw [hlhs, hrhs]
  have hsub : (sumQC N (fun x => sumQC N (fun y =>
                scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y))))))).re
            - (sumQC N (fun x => sumQC N (fun y =>
                scale (g x * g y) (if x = y then scale (Q : Rat) one else zero)))).re
            = (sumQC N (fun x => sumQC N (fun y =>
                scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y)))
                  - (if x = y then scale (Q : Rat) one else zero))))).re := by
    have hdiff : sumQC N (fun x => sumQC N (fun y =>
                  scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y))))))
               - sumQC N (fun x => sumQC N (fun y =>
                  scale (g x * g y) (if x = y then scale (Q : Rat) one else zero)))
               = sumQC N (fun x => sumQC N (fun y =>
                  scale (g x * g y) (sumQC Q (fun r => pow z (r * x) * conj (pow z (r * y)))
                    - (if x = y then scale (Q : Rat) one else zero)))) := by
      rw [← sumQC_sub]; apply sumQC_congr; intro x _
      rw [← sumQC_sub]; apply sumQC_congr; intro y _
      exact ext (by change g x * g y * _ - g x * g y * _ = g x * g y * (_ - _); grind)
                (by change g x * g y * _ - g x * g y * _ = g x * g y * (_ - _); grind)
    rw [← hdiff]; rfl
  rw [hsub]
  apply Rat.le_trans (qabs_re_le_bnorm _)
  have hbd := bnorm_sumQC_le N _ ((N : Rat) * ((2 * (Q : Rat) + 1) * δ)) (by
    intro x hx
    exact bnorm_sumQC_le N _ ((2 * (Q : Rat) + 1) * δ) (by
      intro y hy
      rw [bnorm_scale, qabs_mul]
      have hgxy : qabs (g x) * qabs (g y) ≤ 1 := by
        have := rat_mul_le_mul (qabs_nonneg _) (hg x hx) (qabs_nonneg _) (hg y hy); grind
      have hor := approx_ortho_uv Q z δ hδ hpow hortho x y (by omega) (by omega)
      have hmul := rat_mul_le_mul (Rat.mul_nonneg (qabs_nonneg _) (qabs_nonneg _)) hgxy (bnorm_nonneg _) hor
      have h1 : (1 : Rat) * ((2 * (Q : Rat) + 1) * δ) = (2 * (Q : Rat) + 1) * δ := by grind
      rwa [h1] at hmul))
  have hrew : (N : Rat) * ((N : Rat) * ((2 * (Q : Rat) + 1) * δ)) = (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ := by grind
  rw [hrew] at hbd; exact hbd

/-- **Exact Approximate 3-AP Fourier Counting Identity (`2 * N ≤ Q`):**
    If `|g1|, |g2|, |g3| ≤ 1` on `[0, N)`, then
    `|Re(∑_{r<Q} qHat g1 r * qHat g2 r * qHatNeg2 g3 r) - Q * count3APRat N g1 g2 g3| ≤ N^3 * (2Q + 1) * δ`. -/
theorem approx_fourier_3ap (N Q : Nat) (h2NQ : 2 * N ≤ Q) (z : QComplex) (δ : Rat) (hδ : 0 ≤ δ)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hortho : ∀ d, 1 ≤ d → d < Q → normSq (sumQC Q (fun r => pow z (d * r))) ≤ δ ∧
                                   bnorm (sumQC Q (fun r => pow z (d * r))) ≤ δ)
    (g1 g2 g3 : Nat → Rat)
    (hg1 : ∀ x, x < N → qabs (g1 x) ≤ 1)
    (hg2 : ∀ y, y < N → qabs (g2 y) ≤ 1)
    (hg3 : ∀ w, w < N → qabs (g3 w) ≤ 1) :
    qabs ((sumQC Q (fun r => qHat N z g1 r * qHat N z g2 r * qHatNeg2 N z g3 r)).re
          - (Q : Rat) * count3APRat N g1 g2 g3)
    ≤ (N : Rat) * (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ := by
  have htriple : sumQC Q (fun r => qHat N z g1 r * qHat N z g2 r * qHatNeg2 N z g3 r)
               = sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                   scale (g1 x * g2 y * g3 w) (sumQC Q (fun r => pow z (r * (x + y)) * conj (pow z (r * (2 * w)))))))) := by
    have hinner : ∀ r, qHat N z g1 r * qHat N z g2 r * qHatNeg2 N z g3 r
                = sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                    scale (g1 x * g2 y * g3 w) (pow z (r * (x + y)) * conj (pow z (r * (2 * w))))))) := by
      intro r; unfold qHat qHatNeg2
      rw [← sumQC_mul_right N (fun x => scale (g1 x) (pow z (r * x))) (sumQC N (fun y => scale (g2 y) (pow z (r * y)))),
          ← sumQC_mul_right]
      apply sumQC_congr; intro x _
      rw [← sumQC_mul_left N (scale (g1 x) (pow z (r * x))), ← sumQC_mul_right]
      apply sumQC_congr; intro y _
      rw [← sumQC_mul_left]
      apply sumQC_congr; intro w _
      rw [scale_mul_left (g1 x), scale_mul_right (g2 y), scale_scale, scale_mul_left, scale_mul_right (g3 w), scale_scale]
      congr 1
      have h1 : pow z (r * x) * pow z (r * y) = pow z (r * (x + y)) := by
        rw [← pow_add, Nat.mul_add]
      have h2 : 2 * r * w = r * (2 * w) := by grind
      rw [h1, h2]
    rw [sumQC_congr Q _ _ (fun r _ => hinner r)]
    rw [sumQC_swap]
    apply sumQC_congr; intro x _
    rw [sumQC_swap]
    apply sumQC_congr; intro y _
    rw [sumQC_swap]
    apply sumQC_congr; intro w _
    exact sumQC_scale_left Q _ _
  have hrhs : (Q : Rat) * count3APRat N g1 g2 g3
            = (sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                scale (g1 x * g2 y * g3 w) (if x + y = 2 * w then scale (Q : Rat) one else zero))))).re := by
    unfold count3APRat
    rw [← sumRat_mul_left, re_sumQC]
    apply sumRat_congr; intro x _
    rw [← sumRat_mul_left, re_sumQC]
    apply sumRat_congr; intro y _
    rw [← sumRat_mul_left, re_sumQC]
    apply sumRat_congr; intro w _
    by_cases h : x + y = 2 * w
    · simp only [h, ↓reduceIte]; change (Q : Rat) * (g1 x * g2 y * g3 w) = g1 x * g2 y * g3 w * ((Q : Rat) * 1); grind
    · simp only [h, ↓reduceIte]; change (Q : Rat) * 0 = g1 x * g2 y * g3 w * 0; grind
  rw [htriple, hrhs]
  have hsub : (sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                scale (g1 x * g2 y * g3 w) (sumQC Q (fun r => pow z (r * (x + y)) * conj (pow z (r * (2 * w))))))))).re
            - (sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                scale (g1 x * g2 y * g3 w) (if x + y = 2 * w then scale (Q : Rat) one else zero))))).re
            = (sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                scale (g1 x * g2 y * g3 w) (sumQC Q (fun r => pow z (r * (x + y)) * conj (pow z (r * (2 * w))))
                  - (if x + y = 2 * w then scale (Q : Rat) one else zero)))))).re := by
    have hdiff : sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                  scale (g1 x * g2 y * g3 w) (sumQC Q (fun r => pow z (r * (x + y)) * conj (pow z (r * (2 * w))))))))
               - sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                  scale (g1 x * g2 y * g3 w) (if x + y = 2 * w then scale (Q : Rat) one else zero))))
               = sumQC N (fun x => sumQC N (fun y => sumQC N (fun w =>
                  scale (g1 x * g2 y * g3 w) (sumQC Q (fun r => pow z (r * (x + y)) * conj (pow z (r * (2 * w))))
                    - (if x + y = 2 * w then scale (Q : Rat) one else zero))))) := by
      rw [← sumQC_sub]; apply sumQC_congr; intro x _
      rw [← sumQC_sub]; apply sumQC_congr; intro y _
      rw [← sumQC_sub]; apply sumQC_congr; intro w _
      exact ext (by change _ * _ - _ * _ = _ * (_ - _); grind)
                (by change _ * _ - _ * _ = _ * (_ - _); grind)
    rw [← hdiff]; rfl
  rw [hsub]
  apply Rat.le_trans (qabs_re_le_bnorm _)
  have hrew : (N : Rat) * ((N : Rat) * ((N : Rat) * ((2 * (Q : Rat) + 1) * δ)))
            = (N : Rat) * (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ := by grind
  rw [← hrew]
  apply bnorm_sumQC_le; intro x hx
  apply bnorm_sumQC_le; intro y hy
  apply bnorm_sumQC_le; intro w hw
  rw [bnorm_scale, qabs_mul, qabs_mul]
  have hg12 : qabs (g1 x) * qabs (g2 y) ≤ 1 := by
    have := rat_mul_le_mul (qabs_nonneg _) (hg1 x hx) (qabs_nonneg _) (hg2 y hy); grind
  have hg123 : qabs (g1 x) * qabs (g2 y) * qabs (g3 w) ≤ 1 := by
    have := rat_mul_le_mul (Rat.mul_nonneg (qabs_nonneg _) (qabs_nonneg _)) hg12 (qabs_nonneg _) (hg3 w hw); grind
  have hor := approx_ortho_uv Q z δ hδ hpow hortho (x + y) (2 * w) (by omega) (by omega)
  have hmul := rat_mul_le_mul (Rat.mul_nonneg (Rat.mul_nonneg (qabs_nonneg _) (qabs_nonneg _)) (qabs_nonneg _))
            hg123 (bnorm_nonneg _) hor
  exact Rat.le_trans hmul (by grind)

/-! ### Part A.5 — Roth (1953) Large Mode, Density Increment & Effective Theorem over ℤ -/

/-- A subset `A : Nat → Bool` of `[0, N)` is 3-AP-free in `ℤ`. -/
def Is3APFreeInt (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x d, 0 < d → x + 2 * d < N → ¬(A x = true ∧ A (x + d) = true ∧ A (x + 2 * d) = true)

/-- Cardinality of `A ∩ [0, N)`. -/
def cardSet (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => if A x then 1 else 0)

theorem cardSet_le (N : Nat) (A : Nat → Bool) : cardSet N A ≤ N := by
  induction N with
  | zero => exact Nat.le_refl 0
  | succ k ih => unfold cardSet at *; simp only [sumNat]; split <;> omega

theorem sumRat_indA_eq_cardSet (N : Nat) (A : Nat → Bool) :
    sumRat N (fun x => if A x then (1 : Rat) else 0) = (cardSet N A : Rat) := by
  unfold cardSet
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [sumRat, sumNat, Rat.natCast_add, ih]
    cases A k
    · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [↓reduceIte]; rfl

/-- Pullback of a 3-AP-free set along any arithmetic progression `a + i * q` is 3-AP-free! -/
theorem is3APFreeInt_pullback (N M a q : Nat) (A : Nat → Bool)
    (hq : 0 < q) (hfit : ∀ i, i < M → a + i * q < N)
    (hA : Is3APFreeInt N A) :
    Is3APFreeInt M (fun i => A (a + i * q)) := by
  intro x d hd hlt ⟨h0, h1, h2⟩
  dsimp only at h0 h1 h2
  have hbound : (a + x * q) + 2 * (d * q) < N := by
    have : (a + x * q) + 2 * (d * q) = a + (x + 2 * d) * q := by grind
    rw [this]; exact hfit (x + 2 * d) hlt
  have h1' : a + (x + d) * q = (a + x * q) + d * q := by grind
  have h2' : a + (x + 2 * d) * q = (a + x * q) + 2 * (d * q) := by grind
  rw [h1'] at h1; rw [h2'] at h2
  exact hA (a + x * q) (d * q) (Nat.mul_pos hd hq) hbound ⟨h0, h1, h2⟩

/-- Exact count of 3-APs in a 3-AP-free set `A` equals `|A|` (only trivial `x = y = w`). -/
theorem count3APRat_of_3APFree (N : Nat) (A : Nat → Bool) (hA : Is3APFreeInt N A) :
    count3APRat N (fun x => if A x then 1 else 0)
                  (fun x => if A x then 1 else 0)
                  (fun x => if A x then 1 else 0) = (cardSet N A : Rat) := by
  unfold count3APRat
  have hpt : ∀ x, x < N →
      sumRat N (fun y => sumRat N (fun w =>
        if x + y = 2 * w then (if A x then (1 : Rat) else 0) * (if A y then 1 else 0) * (if A w then 1 else 0) else 0))
      = if A x then 1 else 0 := by
    intro x hx
    have hinner : ∀ y, y < N →
        sumRat N (fun w =>
          if x + y = 2 * w then (if A x then (1 : Rat) else 0) * (if A y then 1 else 0) * (if A w then 1 else 0) else 0)
        = if y = x then (if A x then 1 else 0) else 0 := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        have heq : sumRat N (fun w =>
            if y + y = 2 * w then (if A y then (1 : Rat) else 0) * (if A y then 1 else 0) * (if A w then 1 else 0) else 0)
          = sumRat N (fun w => if w = y then (if A y then (1 : Rat) else 0) else 0) := by
          apply sumRat_congr; intro w _
          by_cases hwy : w = y
          · subst hwy; simp only [show w + w = 2 * w by omega, ↓reduceIte]; cases A w <;> grind
          · simp only [show ¬(y + y = 2 * w) by omega, hwy, ↓reduceIte]
        rw [heq]
        exact sumRat_ite_eq N y hx _
      · simp only [hyx, ↓reduceIte]
        rw [sumRat_congr N _ (fun _ => 0) (fun w hw => by
          by_cases h2w : x + y = 2 * w
          · simp only [h2w, ↓reduceIte]
            by_cases hAx : A x = true
            · by_cases hAy : A y = true
              · by_cases hAw : A w = true
                · exfalso
                  by_cases hlt : x < y
                  · exact hA x (w - x) (by omega) (by omega)
                      ⟨hAx, by rw [show x + (w - x) = w by omega]; exact hAw,
                       by rw [show x + 2 * (w - x) = y by omega]; exact hAy⟩
                  · exact hA y (w - y) (by omega) (by omega)
                      ⟨hAy, by rw [show y + (w - y) = w by omega]; exact hAw,
                       by rw [show y + 2 * (w - y) = x by omega]; exact hAx⟩
                · simp [hAw]
              · simp [hAy]
            · simp [hAx]
          · simp [h2w])]
        exact sumRat_zero N
    rw [sumRat_congr N _ _ hinner]
    exact sumRat_ite_eq N x hx _
  rw [sumRat_congr N _ _ hpt]
  exact sumRat_indA_eq_cardSet N A

/-- Exact lower bound on 3-APs in `[0, N)`: `count3APRat N 1 1 1 ≥ N^2 / 3` for all `N ≥ 4`. -/
theorem count3APRat_all_ones_ge (N : Nat) (hN : 4 ≤ N) :
    (N : Rat) * (N : Rat) / 3 ≤ count3APRat N (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
  have hpt : ∀ x y, x < N → y < N →
      (if x % 2 = y % 2 then (1 : Rat) else 0)
      ≤ sumRat N (fun w => if x + y = 2 * w then (1 : Rat) * 1 * 1 else 0) := by
    intro x y hx hy
    by_cases hpar : x % 2 = y % 2
    · simp only [hpar, ↓reduceIte]
      let w0 := (x + y) / 2
      have hw0_lt : w0 < N := by omega
      have hsum_eq : sumRat N (fun w => if x + y = 2 * w then (1 : Rat) * 1 * 1 else 0)
                   = sumRat N (fun w => if w = w0 then (1 : Rat) else 0) := by
        apply sumRat_congr; intro w _
        by_cases hw : w = w0
        · subst hw; simp only [show x + y = 2 * w0 by omega, ↓reduceIte]; grind
        · simp only [show ¬(x + y = 2 * w) by omega, hw, ↓reduceIte]
      rw [hsum_eq, sumRat_ite_eq N w0 hw0_lt 1]; exact Rat.le_refl
    · simp only [hpar, ↓reduceIte]
      apply sumRat_nonneg; intro w _; split <;> grind
  have hge : sumRat N (fun x => sumRat N (fun y => if x % 2 = y % 2 then (1 : Rat) else 0))
           ≤ count3APRat N (fun _ => 1) (fun _ => 1) (fun _ => 1) := by
    unfold count3APRat
    exact sumRat_le N _ _ (fun x hx => sumRat_le N _ _ (fun y hy => hpt x y hx hy))
  have hrow : ∀ x, x < N → ((N / 2 : Nat) : Rat) ≤ sumRat N (fun y => if x % 2 = y % 2 then (1 : Rat) else 0) := by
    intro x _
    have hcount : ∀ m : Nat, (m : Rat) ≤ sumRat (2 * m) (fun y => if x % 2 = y % 2 then (1 : Rat) else 0) := by
      intro m; induction m with
      | zero => simp [sumRat]
      | succ k ih =>
        have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        rw [h2k, sumRat, sumRat]
        have hpar : (if x % 2 = (2 * k) % 2 then (1 : Rat) else 0)
                  + (if x % 2 = (2 * k + 1) % 2 then (1 : Rat) else 0) = 1 := by
          have h0 : (2 * k) % 2 = 0 := by omega
          have h1 : (2 * k + 1) % 2 = 1 := by omega
          rw [h0, h1]
          by_cases hx0 : x % 2 = 0
          · simp [hx0]; grind
          · have hx1 : x % 2 = 1 := by omega
            simp [hx1]; grind
        have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
        rw [hc]; grind
    have hmono : ∀ a d : Nat, sumRat a (fun y => if x % 2 = y % 2 then (1 : Rat) else 0)
                      ≤ sumRat (a + d) (fun y => if x % 2 = y % 2 then (1 : Rat) else 0) := by
      intro a d
      induction d with
      | zero => simp only [Nat.add_zero]; exact Rat.le_refl
      | succ d ihd =>
        rw [Nat.add_succ, sumRat]
        have hnn : (0 : Rat) ≤ (if x % 2 = (a + d) % 2 then 1 else 0) := by split <;> grind
        grind
    have hleN : 2 * (N / 2) + (N - 2 * (N / 2)) = N := by omega
    have hm := hmono (2 * (N / 2)) (N - 2 * (N / 2))
    rw [hleN] at hm
    exact Rat.le_trans (hcount (N / 2)) hm
  have htot : (N : Rat) * ((N / 2 : Nat) : Rat) ≤ sumRat N (fun x => sumRat N (fun y => if x % 2 = y % 2 then (1 : Rat) else 0)) := by
    rw [← sumRat_const]
    exact sumRat_le N _ _ hrow
  have hhalf : (N : Rat) / 3 ≤ ((N / 2 : Nat) : Rat) := by
    have hnat : N ≤ 3 * (N / 2) := by omega
    have hrat : (N : Rat) ≤ ((3 * (N / 2) : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
    rw [Rat.natCast_mul] at hrat
    have h3 : ((3 : Nat) : Rat) = 3 := rfl
    rw [h3] at hrat
    exact rat_div_le_of_le_mul (by decide : (0 : Rat) < 3) (by grind)
  have hmul : (N : Rat) * ((N : Rat) / 3) ≤ (N : Rat) * ((N / 2 : Nat) : Rat) :=
    Rat.mul_le_mul_of_nonneg_left hhalf (rat_natCast_nonneg N)
  have hrew : (N : Rat) * (N : Rat) / 3 = (N : Rat) * ((N : Rat) / 3) := by simp only [Rat.div_def]; grind
  rw [hrew]
  exact Rat.le_trans hmul (Rat.le_trans htot hge)

/-- Exact relation between `qHatNeg2 N z g r` and `qHat N z g ((2 * r) % Q)` up to `4 * Q^2 * δ`. -/
theorem qHatNeg2_approx_qHat (N Q : Nat) (hNQ : N ≤ Q) (z : QComplex) (δ : Rat) (hδ : 0 ≤ δ)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hQone : bnorm (pow z Q - one) ≤ δ)
    (g : Nat → Rat) (hg : ∀ x, x < N → qabs (g x) ≤ 1)
    (r : Nat) (hr : r < Q) :
    bnorm (qHatNeg2 N z g r - conj (qHat N z g ((2 * r) % Q))) ≤ 4 * (Q : Rat) * (Q : Rat) * δ := by
  unfold qHatNeg2 qHat
  rw [sumQC_conj, ← sumQC_sub]
  have hbd := bnorm_sumQC_le N (fun w => scale (g w) (conj (pow z (2 * r * w)))
                                        - conj (scale (g w) (pow z ((2 * r) % Q * w)))) (4 * (Q : Rat) * δ) (by
    intro w hw
    rw [scale_conj]
    have hfac : scale (g w) (conj (pow z (2 * r * w))) - scale (g w) (conj (pow z ((2 * r) % Q * w)))
              = scale (g w) (conj (pow z (2 * r * w) - pow z ((2 * r) % Q * w))) := by
      exact ext
        (by change g w * (pow z (2 * r * w)).re - g w * (pow z ((2 * r) % Q * w)).re
                 = g w * ((pow z (2 * r * w)).re - (pow z ((2 * r) % Q * w)).re); grind)
        (by change g w * (-(pow z (2 * r * w)).im) - g w * (-(pow z ((2 * r) % Q * w)).im)
                 = g w * (-((pow z (2 * r * w)).im - (pow z ((2 * r) % Q * w)).im)); grind)
    rw [hfac, bnorm_scale]
    have hcb : bnorm (conj (pow z (2 * r * w) - pow z ((2 * r) % Q * w)))
             = bnorm (pow z (2 * r * w) - pow z ((2 * r) % Q * w)) := by unfold bnorm conj; simp only [qabs_neg]
    rw [hcb]
    have hpow_diff : bnorm (pow z (2 * r * w) - pow z ((2 * r) % Q * w)) ≤ 4 * (Q : Rat) * δ := by
      by_cases h2r : 2 * r < Q
      · rw [Nat.mod_eq_of_lt h2r, sub_self, bnorm_zero]
        have := rat_natCast_nonneg Q; exact Rat.mul_nonneg (by grind) hδ
      · have hmod : (2 * r) % Q = 2 * r - Q := by
          calc (2 * r) % Q = (Q + (2 * r - Q)) % Q := by congr 1; omega
            _ = (2 * r - Q) % Q := Nat.add_mod_left Q (2 * r - Q)
            _ = 2 * r - Q := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hexp : 2 * r * w = Q * w + (2 * r - Q) * w := by
          calc 2 * r * w = (Q + (2 * r - Q)) * w := by congr 1; omega
            _ = Q * w + (2 * r - Q) * w := Nat.add_mul Q (2 * r - Q) w
        rw [hexp, pow_add]
        have hsp : pow z (Q * w) * pow z ((2 * r - Q) * w) - pow z ((2 * r - Q) * w)
                 = (pow z (Q * w) - one) * pow z ((2 * r - Q) * w) := by
          rw [sub_mul, one_mul]
        rw [hsp]
        have h1 := bnorm_mul_le (pow z (Q * w) - one) (pow z ((2 * r - Q) * w))
        have h2 := bnorm_pow_Q_mul_sub_one z Q w (fun j hj =>
          (hpow (Q * j) (by
            have : Q * j ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
            have : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1)
        have h3 : bnorm (pow z ((2 * r - Q) * w)) ≤ 2 :=
          (hpow ((2 * r - Q) * w) (by
            have : (2 * r - Q) * w ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
            have : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1
        have hwQ : (w : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr (by omega)
        have h2' : bnorm (pow z (Q * w) - one) ≤ 2 * (Q : Rat) * δ :=
          Rat.le_trans h2 (rat_mul_le_mul (by have := rat_natCast_nonneg w; grind) (by grind : 2 * (w : Rat) ≤ 2 * (Q : Rat)) (bnorm_nonneg _) hQone)
        have hmul := rat_mul_le_mul (bnorm_nonneg _) h2' (bnorm_nonneg _) h3
        have hrew : 2 * (Q : Rat) * δ * 2 = 4 * (Q : Rat) * δ := by grind
        exact Rat.le_trans h1 (by rwa [hrew] at hmul)
    have hmul := rat_mul_le_mul (qabs_nonneg _) (hg w hw) (bnorm_nonneg _) hpow_diff
    have h1 : (1 : Rat) * (4 * (Q : Rat) * δ) = 4 * (Q : Rat) * δ := by grind
    rwa [h1] at hmul)
  have hNQ_rat : (N : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hNQ
  have hfac_nn : 0 ≤ 4 * (Q : Rat) * δ := Rat.mul_nonneg (by have := rat_natCast_nonneg Q; grind) hδ
  have h2 := Rat.mul_le_mul_of_nonneg_right hNQ_rat hfac_nn
  have hrew : (Q : Rat) * (4 * (Q : Rat) * δ) = 4 * (Q : Rat) * (Q : Rat) * δ := by grind
  rw [hrew] at h2
  exact Rat.le_trans hbd h2

/-- **Squared Trilinear Cauchy–Schwarz Bound:**
    `(∑_{r=1}^{Q-1} bnorm (A r * B r * C r))^2 ≤ 16 * M^2 * (∑ normSq B) * (∑ normSq C)`. -/
theorem trilinear_cs_sq (Q : Nat) (A B C : Nat → QComplex) (M : Rat) (hM : 0 ≤ M)
    (hA : ∀ r, 1 ≤ r → r < Q → bnorm (A r) ≤ M) :
    let S := sumRat Q (fun r => if r = 0 then 0 else bnorm (A r * B r * C r))
    S * S ≤ 16 * (M * M) * (sumRat Q (fun r => normSq (B r))) * (sumRat Q (fun r => normSq (C r))) := by
  intro S
  have hS_nn : 0 ≤ S := sumRat_nonneg Q _ (fun r _ => by split; exact Rat.le_refl; exact bnorm_nonneg _)
  have hS_le : S ≤ M * sumRat Q (fun r => bnorm (B r) * bnorm (C r)) := by
    rw [← sumRat_mul_left]
    apply sumRat_le; intro r hr
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte]
      exact Rat.mul_nonneg hM (Rat.mul_nonneg (bnorm_nonneg _) (bnorm_nonneg _))
    · simp only [hr0, ↓reduceIte]
      have h1 := bnorm_mul_le (A r * B r) (C r)
      have h2 := bnorm_mul_le (A r) (B r)
      have h3 := Rat.mul_le_mul_of_nonneg_right h2 (bnorm_nonneg (C r))
      have h4 := Rat.mul_le_mul_of_nonneg_right (hA r (by omega) hr)
                   (Rat.mul_nonneg (bnorm_nonneg (B r)) (bnorm_nonneg (C r)))
      have h5 : bnorm (A r) * bnorm (B r) * bnorm (C r) = bnorm (A r) * (bnorm (B r) * bnorm (C r)) := by grind
      exact Rat.le_trans h1 (Rat.le_trans h3 (by rw [h5]; exact h4))
  have hsq1 : S * S ≤ (M * sumRat Q (fun r => bnorm (B r) * bnorm (C r)))
                    * (M * sumRat Q (fun r => bnorm (B r) * bnorm (C r))) :=
    rat_mul_le_mul hS_nn hS_le hS_nn hS_le
  have hcs := sumRat_cauchy_schwarz Q (fun r => bnorm (B r)) (fun r => bnorm (C r))
  have hb2 : sumRat Q (fun r => bnorm (B r) * bnorm (B r)) ≤ 2 * sumRat Q (fun r => normSq (B r)) := by
    rw [← sumRat_mul_left]; exact sumRat_le Q _ _ (fun r _ => bnorm_sq_le_two_normSq (B r))
  have hc2 : sumRat Q (fun r => bnorm (C r) * bnorm (C r)) ≤ 2 * sumRat Q (fun r => normSq (C r)) := by
    rw [← sumRat_mul_left]; exact sumRat_le Q _ _ (fun r _ => bnorm_sq_le_two_normSq (C r))
  have hb_nn : 0 ≤ sumRat Q (fun r => bnorm (B r) * bnorm (B r)) :=
    sumRat_nonneg Q _ (fun r _ => rat_sq_nonneg _)
  have hc_nn : 0 ≤ sumRat Q (fun r => bnorm (C r) * bnorm (C r)) :=
    sumRat_nonneg Q _ (fun r _ => rat_sq_nonneg _)
  have hprod : sumRat Q (fun r => bnorm (B r) * bnorm (C r)) * sumRat Q (fun r => bnorm (B r) * bnorm (C r))
             ≤ 4 * (sumRat Q (fun r => normSq (B r)) * sumRat Q (fun r => normSq (C r))) := by
    have h1 := rat_mul_le_mul hb_nn hb2 hc_nn hc2
    exact Rat.le_trans hcs (by grind)
  have hM2 : 0 ≤ M * M := rat_sq_nonneg M
  have h2 := Rat.mul_le_mul_of_nonneg_left hprod hM2
  have h4le16 : 4 * (M * M) * (sumRat Q (fun r => normSq (B r)) * sumRat Q (fun r => normSq (C r)))
              ≤ 16 * (M * M) * (sumRat Q (fun r => normSq (B r))) * (sumRat Q (fun r => normSq (C r))) := by
    have hB_nn := sumRat_nonneg Q (fun r => normSq (B r)) (fun r _ => normSq_nonneg _)
    have hC_nn := sumRat_nonneg Q (fun r => normSq (C r)) (fun r _ => normSq_nonneg _)
    have hBC := Rat.mul_nonneg hB_nn hC_nn
    have hMBC := Rat.mul_nonneg hM2 hBC
    grind
  exact Rat.le_trans hsq1 (Rat.le_trans (by grind) h4le16)

/-- Modular helper: Parseval bounds for `indA`, `ones`, and `qHatNeg2 indA` under `δ ≤ 1 / (10^6 Q^5 D^6)`. -/
theorem roth_parseval_bounds (N D k : Nat) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hQ_lo : 2 * N ≤ 2 ^ (k + 2))
    (A : Nat → Bool) (hdense : (N : Rat) ≤ (D : Rat) * (cardSet N A : Rat))
    (δ : Rat) (hδ_pos : 0 < δ)
    (hδ_tiny : δ ≤ 1 / (1000000 * ((2 ^ (k + 2) : Nat) : Rat) ^ 5 * (D : Rat) ^ 6))
    (z : QComplex)
    (hpow : ∀ t, t ≤ 4 * (2 ^ (k + 2)) * (2 ^ (k + 2)) → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hQone : bnorm (pow z (2 ^ (k + 2)) - one) ≤ δ)
    (hortho : ∀ r, 1 ≤ r → r < 2 ^ (k + 2) →
      normSq (sumQC (2 ^ (k + 2)) (fun x => pow z (r * x))) ≤ δ ∧
      bnorm (sumQC (2 ^ (k + 2)) (fun x => pow z (r * x))) ≤ δ) :
    let Q := 2 ^ (k + 2)
    let α : Rat := (cardSet N A : Rat) / (N : Rat)
    let indA : Nat → Rat := fun x => if A x then 1 else 0
    let ones : Nat → Rat := fun _ => 1
    sumRat Q (fun r => normSq (qHat N z indA r)) ≤ 2 * (Q : Rat) * (α * (N : Rat)) ∧
    sumRat Q (fun r => normSq (qHat N z ones r)) ≤ 2 * (Q : Rat) * (N : Rat) ∧
    sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) ≤ 10 * (Q : Rat) * (α * (N : Rat)) := by
  intro Q α indA ones
  have hQ_ge1_nat : 1 ≤ Q := by omega
  have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
  have hQ_pos : (0 : Rat) < (Q : Rat) := rat_natCast_pos (by omega)
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos (by omega)
  have hQ_ge1 : (1 : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hQ_ge1_nat
  have hD_ge1 : (1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hD
  have hN_ge1 : (1 : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr hN
  have hN_leQ : (N : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hα_nn : 0 ≤ α := rat_div_nonneg (rat_natCast_nonneg _) hN_pos
  have hα_le1 : α ≤ 1 := by
    apply rat_div_le_of_le_mul hN_pos
    have := Rat.natCast_le_natCast.mpr (cardSet_le N A); grind
  have hα_ge : 1 / (D : Rat) ≤ α := by
    apply rat_le_div_of_mul_le hN_pos
    have hrew : 1 / (D : Rat) * (N : Rat) = (N : Rat) / (D : Rat) := by simp only [Rat.div_def]; grind
    rw [hrew]; exact rat_div_le_of_le_mul hD_pos (by grind)
  have hcard_eq : (cardSet N A : Rat) = α * (N : Rat) := by
    dsimp only [α]; rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  have hg_A : ∀ x, x < N → qabs (indA x) ≤ 1 := fun x _ => by dsimp only [indA]; cases A x <;> unfold qabs <;> grind
  have hg_1 : ∀ x, x < N → qabs (ones x) ≤ 1 := fun _ _ => by dsimp only [ones]; unfold qabs; grind
  have hQ5_pos : 0 < (Q : Rat) ^ 5 := rat_pow_pos hQ_pos 5
  have hD6_pos : 0 < (D : Rat) ^ 6 := rat_pow_pos hD_pos 6
  have hden_pos : 0 < 1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6 :=
    rat_mul_pos (rat_mul_pos (by decide) hQ5_pos) hD6_pos
  have h32Q5δ : 32 * (Q : Rat) ^ 5 * δ ≤ 1 / (D : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_left hδ_tiny (by have := rat_pow_nonneg (by grind : 0 ≤ (Q : Rat)) 5; grind : 0 ≤ 32 * (Q : Rat) ^ 5)
    have hle : 32 * (Q : Rat) ^ 5 * (1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)) ≤ 1 / (D : Rat) := by
      apply rat_le_div_of_mul_le hD_pos
      have hrew : 32 * (Q : Rat) ^ 5 * (1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)) * (D : Rat)
                = (32 * (Q : Rat) ^ 5 * (D : Rat)) / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6) := by
        simp only [Rat.div_def]; grind
      rw [hrew]; apply rat_div_le_of_le_mul hden_pos
      have hD16 : (D : Rat) ≤ (D : Rat) ^ 6 := by
        have := rat_pow_mono_exp hD_ge1 (a := 1) (b := 6) (by decide)
        simpa [Rat.pow_succ, Rat.pow_zero] using this
      have := Rat.mul_le_mul_of_nonneg_left hD16 (by grind : 0 ≤ 32 * (Q : Rat) ^ 5); grind
    exact Rat.le_trans hm hle
  have hinvD_le_QαN : 1 / (D : Rat) ≤ (Q : Rat) * (α * (N : Rat)) := by
    have hQN : (1 : Rat) ≤ (Q : Rat) * (N : Rat) := by
      have := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) hQ_ge1 (by decide : (0 : Rat) ≤ 1) hN_ge1; grind
    have := rat_mul_le_mul (rat_div_nonneg (by decide) hD_pos) hα_ge (by decide : (0 : Rat) ≤ 1) hQN
    grind
  have h3Q3δ : 3 * (Q : Rat) ^ 3 * δ ≤ (Q : Rat) * (α * (N : Rat)) := by
    have hQ35 : (Q : Rat) ^ 3 ≤ (Q : Rat) ^ 5 := rat_pow_mono_exp hQ_ge1 (by omega)
    have h1 : 3 * (Q : Rat) ^ 3 * δ ≤ 32 * (Q : Rat) ^ 5 * δ := by
      have := Rat.mul_le_mul_of_nonneg_right (by have := rat_pow_nonneg (by grind : 0 ≤ (Q : Rat)) 3; grind : 3 * (Q : Rat) ^ 3 ≤ 32 * (Q : Rat) ^ 5) (by grind : 0 ≤ δ)
      exact this
    exact Rat.le_trans h1 (Rat.le_trans h32Q5δ hinvD_le_QαN)
  have hNNerr : (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ ≤ 3 * (Q : Rat) ^ 3 * δ := by
    have hNN : (N : Rat) * (N : Rat) ≤ (Q : Rat) * (Q : Rat) :=
      rat_mul_le_mul (by grind) hN_leQ (by grind) hN_leQ
    have hQ3 : (Q : Rat) ^ 3 = (Q : Rat) * (Q : Rat) * (Q : Rat) := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hm := rat_mul_le_mul (Rat.mul_nonneg (by grind) (by grind)) hNN (by grind : 0 ≤ 2 * (Q : Rat) + 1) (by grind : 2 * (Q : Rat) + 1 ≤ 3 * (Q : Rat))
    have := Rat.mul_le_mul_of_nonneg_right hm (by grind : 0 ≤ δ)
    rw [hQ3]; grind
  have hpA : sumRat Q (fun r => normSq (qHat N z indA r)) ≤ 2 * (Q : Rat) * (α * (N : Rat)) := by
    have hp := approx_parseval N Q (by omega) z δ (by grind) hpow hortho indA hg_A
    have hsq : sumRat N (fun x => indA x * indA x) = α * (N : Rat) := by
      rw [← hcard_eq, ← sumRat_indA_eq_cardSet N A]
      apply sumRat_congr; intro x _; dsimp only [indA]; cases A x <;> grind
    rw [hsq] at hp
    have hle := (qabs_le_iff.mp hp).2
    grind
  have hp1 : sumRat Q (fun r => normSq (qHat N z ones r)) ≤ 2 * (Q : Rat) * (N : Rat) := by
    have hp := approx_parseval N Q (by omega) z δ (by grind) hpow hortho ones hg_1
    have hsq : sumRat N (fun x => ones x * ones x) = (N : Rat) := by
      have : sumRat N (fun x => ones x * ones x) = sumRat N (fun _ => (1 : Rat)) :=
        sumRat_congr N _ _ (fun _ _ => by dsimp only [ones]; grind)
      rw [this, sumRat_const]; grind
    rw [hsq] at hp
    have hle := (qabs_le_iff.mp hp).2
    have hαN_le_N : α * (N : Rat) ≤ (N : Rat) := by have := Rat.mul_le_mul_of_nonneg_right hα_le1 (by grind : 0 ≤ (N : Rat)); grind
    have hQαN_le_QN : (Q : Rat) * (α * (N : Rat)) ≤ (Q : Rat) * (N : Rat) := Rat.mul_le_mul_of_nonneg_left hαN_le_N (by grind)
    grind
  have hpNeg2 : sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) ≤ 10 * (Q : Rat) * (α * (N : Rat)) := by
    have hpt : ∀ r, r < Q →
        normSq (qHatNeg2 N z indA r) ≤ 2 * normSq (qHat N z indA ((2 * r) % Q)) + 32 * (Q : Rat) ^ 4 * (δ * δ) := by
      intro r hr
      let u := qHatNeg2 N z indA r
      let v := conj (qHat N z indA ((2 * r) % Q))
      have hdiff := qHatNeg2_approx_qHat N Q (by omega) z δ (by grind) hpow hQone indA hg_A r hr
      have htri : normSq u ≤ 2 * normSq v + 2 * normSq (u - v) := by
        unfold normSq
        have h1 : 0 ≤ (u.re - 2 * v.re) * (u.re - 2 * v.re) := rat_sq_nonneg _
        have h2 : 0 ≤ (u.im - 2 * v.im) * (u.im - 2 * v.im) := rat_sq_nonneg _
        change u.re * u.re + u.im * u.im ≤ 2 * (v.re * v.re + v.im * v.im) + 2 * ((u.re - v.re) * (u.re - v.re) + (u.im - v.im) * (u.im - v.im))
        grind
      have hv_ns : normSq v = normSq (qHat N z indA ((2 * r) % Q)) := normSq_conj _
      have huv_ns : normSq (u - v) ≤ (4 * (Q : Rat) * (Q : Rat) * δ) * (4 * (Q : Rat) * (Q : Rat) * δ) :=
        Rat.le_trans (normSq_le_bnorm_sq _) (rat_mul_le_mul (bnorm_nonneg _) hdiff (bnorm_nonneg _) hdiff)
      have hQ4 : (Q : Rat) ^ 4 = (Q : Rat) * (Q : Rat) * ((Q : Rat) * (Q : Rat)) := by
        simp only [Rat.pow_succ, Rat.pow_zero]; grind
      rw [hv_ns] at htri; rw [hQ4]; grind
    have hsum1 := sumRat_le Q _ _ hpt
    rw [sumRat_add, sumRat_mul_left, sumRat_const] at hsum1
    let H := 2 ^ (k + 1)
    have hQ_2H : Q = H + H := by dsimp only [Q, H]; rw [Nat.pow_succ]; omega
    have h2r_bound : sumRat Q (fun r => normSq (qHat N z indA ((2 * r) % Q)))
                   ≤ 2 * sumRat Q (fun s => normSq (qHat N z indA s)) := by
      have hsp : sumRat Q (fun r => normSq (qHat N z indA ((2 * r) % Q)))
               = sumRat H (fun r => normSq (qHat N z indA ((2 * r) % Q)))
                 + sumRat H (fun t => normSq (qHat N z indA ((2 * (H + t)) % Q))) := by
        rw [hQ_2H]; exact sumRat_split H H _
      rw [hsp]
      have hhalf1 : sumRat H (fun r => normSq (qHat N z indA ((2 * r) % Q)))
                  ≤ sumRat Q (fun s => normSq (qHat N z indA s)) := by
        have hev : ∀ m, sumRat m (fun r => normSq (qHat N z indA (2 * r)))
                     ≤ sumRat (2 * m) (fun s => normSq (qHat N z indA s)) := by
          intro m; induction m with
          | zero => simp [sumRat]
          | succ j ih =>
            rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, sumRat, sumRat, sumRat]
            have hnn := normSq_nonneg (qHat N z indA (2 * j + 1))
            grind
        have hcon : sumRat H (fun r => normSq (qHat N z indA ((2 * r) % Q)))
                  = sumRat H (fun r => normSq (qHat N z indA (2 * r))) :=
          sumRat_congr H _ _ (fun r hr => by rw [Nat.mod_eq_of_lt (by omega)])
        rw [hcon, show Q = 2 * H by omega]; exact hev H
      have hhalf2 : sumRat H (fun t => normSq (qHat N z indA ((2 * (H + t)) % Q)))
                  = sumRat H (fun t => normSq (qHat N z indA ((2 * t) % Q))) := by
        apply sumRat_congr; intro t _
        have : 2 * (H + t) = Q + 2 * t := by omega
        rw [this, Nat.add_mod_left]
      rw [hhalf2]; grind
    have hδ1 : δ ≤ 1 := by
      have h1 := rat_one_le_pow hQ_ge1 5
      have h2 := rat_one_le_pow hD_ge1 6
      have hm := rat_mul_le_mul (by decide) h1 (by decide) h2
      exact Rat.le_trans hδ_tiny (rat_div_le_of_le_mul hden_pos (by grind))
    have hdd : δ * δ ≤ δ := by have := Rat.mul_le_mul_of_nonneg_left hδ1 (by grind : 0 ≤ δ); grind
    have hQ5 : (Q : Rat) * (Q : Rat) ^ 4 = (Q : Rat) ^ 5 := by rw [Rat.pow_succ]; grind
    have htiny2 : (Q : Rat) * (32 * (Q : Rat) ^ 4 * (δ * δ)) ≤ 2 * (Q : Rat) * (α * (N : Rat)) := by
      have h4 : (Q : Rat) * (32 * (Q : Rat) ^ 4 * (δ * δ)) = 32 * (Q : Rat) ^ 5 * (δ * δ) := by rw [← hQ5]; grind
      rw [h4]
      have h5 := Rat.mul_le_mul_of_nonneg_left hdd (by have := rat_pow_nonneg (by grind : 0 ≤ (Q : Rat)) 5; grind : 0 ≤ 32 * (Q : Rat) ^ 5)
      have h6 := Rat.le_trans h32Q5δ hinvD_le_QαN
      have hQαN_nn := Rat.mul_nonneg (by grind : 0 ≤ (Q : Rat)) (Rat.mul_nonneg hα_nn (by grind : 0 ≤ (N : Rat)))
      grind
    grind
  exact ⟨hpA, hp1, hpNeg2⟩

/-- Modular helper: upper bound the 3 trilinear error terms in Roth (1953) assuming all nonzero modes are `≤ M`. -/
theorem roth_trilinear_sum_bound (N Q : Nat) (hNQ : 2 * N ≤ Q) (hQ1 : 1 ≤ Q)
    (z : QComplex) (δ : Rat) (hδ_nn : 0 ≤ δ)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hQone : bnorm (pow z Q - one) ≤ δ)
    (hortho : ∀ d, 1 ≤ d → d < Q → normSq (sumQC Q (fun r => pow z (d * r))) ≤ δ ∧
                                   bnorm (sumQC Q (fun r => pow z (d * r))) ≤ δ)
    (indA ones f : Nat → Rat) (α M : Rat)
    (hα_nn : 0 ≤ α) (hα_le1 : α ≤ 1) (hM_nn : 0 ≤ M)
    (hg_A : ∀ x, x < N → qabs (indA x) ≤ 1)
    (hg_1 : ∀ x, x < N → qabs (ones x) ≤ 1)
    (hg_f : ∀ x, x < N → qabs (f x) ≤ 1)
    (hhat_f0 : qHat N z f 0 = zero) (hhatNeg2_f0 : qHatNeg2 N z f 0 = zero)
    (hall_small : ∀ r, 1 ≤ r → r < Q → bnorm (qHat N z f r) ≤ M)
    (hparseval_A : sumRat Q (fun r => normSq (qHat N z indA r)) ≤ 2 * (Q : Rat) * (α * (N : Rat)))
    (hparseval_1 : sumRat Q (fun r => normSq (qHat N z ones r)) ≤ 2 * (Q : Rat) * (N : Rat))
    (hparseval_A_neg2 : sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) ≤ 10 * (Q : Rat) * (α * (N : Rat))) :
    (Q : Rat) * qabs (count3APRat N f indA indA + α * count3APRat N ones f indA + α * α * count3APRat N ones ones f)
    ≤ 44 * M * (Q : Rat) * α * (N : Rat) + 41 * (Q : Rat) ^ 4 * δ := by
  have hN_nn : (0 : Rat) ≤ (N : Rat) := rat_natCast_nonneg N
  have hQ_nn : (0 : Rat) ≤ (Q : Rat) := rat_natCast_nonneg Q
  have hQ_ge1 : (1 : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hQ1
  have hN_leQ : (N : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr (by omega)
  have hN3err : (N : Rat) * (N : Rat) * (N : Rat) * (2 * (Q : Rat) + 1) * δ ≤ 3 * (Q : Rat) ^ 4 * δ := by
    have hN2 : (N : Rat) * (N : Rat) ≤ (Q : Rat) * (Q : Rat) := rat_mul_le_mul hN_nn hN_leQ hN_nn hN_leQ
    have hN3 : (N : Rat) * (N : Rat) * (N : Rat) ≤ (Q : Rat) * (Q : Rat) * (Q : Rat) :=
      rat_mul_le_mul (rat_sq_nonneg (N : Rat)) hN2 hN_nn hN_leQ
    have hQ4 : (Q : Rat) ^ 4 = (Q : Rat) * (Q : Rat) * (Q : Rat) * (Q : Rat) := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
    have hm := rat_mul_le_mul (Rat.mul_nonneg (rat_sq_nonneg (N : Rat)) hN_nn) hN3
                 (by grind : 0 ≤ 2 * (Q : Rat) + 1) (by grind : 2 * (Q : Rat) + 1 ≤ 3 * (Q : Rat))
    have := Rat.mul_le_mul_of_nonneg_right hm hδ_nn
    rw [hQ4]; grind
  have hsum_drop0 : ∀ F : Nat → QComplex, F 0 = zero →
      qabs (sumQC Q F).re ≤ sumRat Q (fun r => if r = 0 then 0 else bnorm (F r)) := by
    intro F hF0
    have hcon : sumQC Q F = sumQC Q (fun r => if r = 0 then zero else F r) := by
      apply sumQC_congr; intro r _
      by_cases hr : r = 0
      · subst hr; simp [hF0]
      · simp [hr]
    rw [hcon]
    apply Rat.le_trans (qabs_re_le_bnorm _)
    apply Rat.le_trans (bnorm_sumQC_le_sumRat Q _)
    apply sumRat_le; intro r _
    by_cases hr : r = 0
    · subst hr; simp [bnorm_zero]
    · simp [hr]
  -- Term 1
  have hTerm1 : (Q : Rat) * qabs (count3APRat N f indA indA) ≤ 18 * M * (Q : Rat) * α * (N : Rat) + 3 * (Q : Rat) ^ 4 * δ := by
    have hap := approx_fourier_3ap N Q hNQ z δ hδ_nn hpow hortho f indA indA hg_f hg_A hg_A
    let F1 : Nat → QComplex := fun r => qHat N z f r * qHat N z indA r * qHatNeg2 N z indA r
    have hF1_0 : F1 0 = zero := by dsimp only [F1]; rw [hhat_f0, zero_mul_qc, zero_mul_qc]
    have hS1_re := hsum_drop0 F1 hF1_0
    have hS1_sq := trilinear_cs_sq Q (qHat N z f) (qHat N z indA) (qHatNeg2 N z indA) M hM_nn hall_small
    let S1 := sumRat Q (fun r => if r = 0 then 0 else bnorm (F1 r))
    have hS1_nn : 0 ≤ S1 := sumRat_nonneg Q _ (fun r _ => by split; exact Rat.le_refl; exact bnorm_nonneg _)
    have hB1_nn : 0 ≤ 18 * M * (Q : Rat) * α * (N : Rat) :=
      Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) hα_nn) (by grind)
    have hS1_le : S1 ≤ 18 * M * (Q : Rat) * α * (N : Rat) := by
      apply rat_le_of_sq_le_sq hS1_nn hB1_nn
      have hpA_nn : 0 ≤ sumRat Q (fun r => normSq (qHat N z indA r)) := sumRat_nonneg Q _ (fun _ _ => normSq_nonneg _)
      have hpN_nn : 0 ≤ sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) := sumRat_nonneg Q _ (fun _ _ => normSq_nonneg _)
      have hprod := rat_mul_le_mul hpA_nn hparseval_A hpN_nn hparseval_A_neg2
      have hm16 := Rat.mul_le_mul_of_nonneg_left hprod (by have := rat_sq_nonneg M; grind : 0 ≤ 16 * (M * M))
      have h1 : S1 * S1 ≤ 320 * (M * M) * ((Q : Rat) * (Q : Rat)) * (α * α) * ((N : Rat) * (N : Rat)) := by
        have : 16 * (M * M) * (sumRat Q (fun r => normSq (qHat N z indA r))) * (sumRat Q (fun r => normSq (qHatNeg2 N z indA r)))
             = 16 * (M * M) * (sumRat Q (fun r => normSq (qHat N z indA r)) * sumRat Q (fun r => normSq (qHatNeg2 N z indA r))) := by grind
        rw [this] at hS1_sq; exact Rat.le_trans hS1_sq (by grind)
      have hnn : 0 ≤ (M * M) * ((Q : Rat) * (Q : Rat)) * (α * α) * ((N : Rat) * (N : Rat)) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_sq_nonneg M) (rat_sq_nonneg _)) (rat_sq_nonneg α)) (rat_sq_nonneg _)
      grind
    have htri : qabs ((Q : Rat) * count3APRat N f indA indA) ≤ qabs (sumQC Q F1).re + qabs ((sumQC Q F1).re - (Q : Rat) * count3APRat N f indA indA) := by
      have := qabs_add_le (sumQC Q F1).re ((Q : Rat) * count3APRat N f indA indA - (sumQC Q F1).re)
      have hrew1 : (sumQC Q F1).re + ((Q : Rat) * count3APRat N f indA indA - (sumQC Q F1).re) = (Q : Rat) * count3APRat N f indA indA := by grind
      have hrew2 : (Q : Rat) * count3APRat N f indA indA - (sumQC Q F1).re = -((sumQC Q F1).re - (Q : Rat) * count3APRat N f indA indA) := by grind
      rw [hrew1, hrew2, qabs_neg] at this; exact this
    rw [qabs_mul, show qabs (Q : Rat) = (Q : Rat) from qabs_of_nonneg (by grind)] at htri
    grind
  -- Term 2
  have hTerm2 : (Q : Rat) * qabs (α * count3APRat N ones f indA) ≤ 18 * M * (Q : Rat) * α * (N : Rat) + 3 * (Q : Rat) ^ 4 * δ := by
    have hap := approx_fourier_3ap N Q hNQ z δ hδ_nn hpow hortho ones f indA hg_1 hg_f hg_A
    let F2 : Nat → QComplex := fun r => qHat N z ones r * qHat N z f r * qHatNeg2 N z indA r
    let F2' : Nat → QComplex := fun r => qHat N z f r * qHat N z ones r * qHatNeg2 N z indA r
    have hF2eq : ∀ r, F2 r = F2' r := fun r => by dsimp only [F2, F2']; rw [mul_comm (qHat N z ones r) (qHat N z f r)]
    have hF2_0 : F2 0 = zero := by rw [hF2eq]; dsimp only [F2']; rw [hhat_f0, zero_mul_qc, zero_mul_qc]
    have hS2_re := hsum_drop0 F2 hF2_0
    have hS2_congr : sumRat Q (fun r => if r = 0 then 0 else bnorm (F2 r))
                   = sumRat Q (fun r => if r = 0 then 0 else bnorm (F2' r)) :=
      sumRat_congr Q _ _ (fun r _ => by rw [hF2eq r])
    rw [hS2_congr] at hS2_re
    have hS2_sq := trilinear_cs_sq Q (qHat N z f) (qHat N z ones) (qHatNeg2 N z indA) M hM_nn hall_small
    let S2 := sumRat Q (fun r => if r = 0 then 0 else bnorm (F2' r))
    have hS2_nn : 0 ≤ S2 := sumRat_nonneg Q _ (fun r _ => by split; exact Rat.le_refl; exact bnorm_nonneg _)
    have hB2_nn : 0 ≤ 18 * M * (Q : Rat) * (N : Rat) := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have hS2_le : S2 ≤ 18 * M * (Q : Rat) * (N : Rat) := by
      apply rat_le_of_sq_le_sq hS2_nn hB2_nn
      have hp1_nn : 0 ≤ sumRat Q (fun r => normSq (qHat N z ones r)) := sumRat_nonneg Q _ (fun _ _ => normSq_nonneg _)
      have hpN_nn : 0 ≤ sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) := sumRat_nonneg Q _ (fun _ _ => normSq_nonneg _)
      have hparseval_A_neg2_le : sumRat Q (fun r => normSq (qHatNeg2 N z indA r)) ≤ 10 * (Q : Rat) * (N : Rat) := by
        have := Rat.mul_le_mul_of_nonneg_right hα_le1 (by grind : 0 ≤ (N : Rat))
        have := Rat.mul_le_mul_of_nonneg_left this (by grind : 0 ≤ 10 * (Q : Rat))
        grind
      have hprod := rat_mul_le_mul hp1_nn hparseval_1 hpN_nn hparseval_A_neg2_le
      have hm16 := Rat.mul_le_mul_of_nonneg_left hprod (by have := rat_sq_nonneg M; grind : 0 ≤ 16 * (M * M))
      have h1 : S2 * S2 ≤ 320 * (M * M) * ((Q : Rat) * (Q : Rat)) * ((N : Rat) * (N : Rat)) := by
        have : 16 * (M * M) * (sumRat Q (fun r => normSq (qHat N z ones r))) * (sumRat Q (fun r => normSq (qHatNeg2 N z indA r)))
             = 16 * (M * M) * (sumRat Q (fun r => normSq (qHat N z ones r)) * sumRat Q (fun r => normSq (qHatNeg2 N z indA r))) := by grind
        rw [this] at hS2_sq; exact Rat.le_trans hS2_sq (by grind)
      have hnn : 0 ≤ (M * M) * ((Q : Rat) * (Q : Rat)) * ((N : Rat) * (N : Rat)) :=
        Rat.mul_nonneg (Rat.mul_nonneg (rat_sq_nonneg M) (rat_sq_nonneg _)) (rat_sq_nonneg _)
      grind
    have htri : (Q : Rat) * qabs (count3APRat N ones f indA) ≤ 18 * M * (Q : Rat) * (N : Rat) + 3 * (Q : Rat) ^ 4 * δ := by
      have h1 := qabs_add_le (sumQC Q F2).re ((Q : Rat) * count3APRat N ones f indA - (sumQC Q F2).re)
      have hrew1 : (sumQC Q F2).re + ((Q : Rat) * count3APRat N ones f indA - (sumQC Q F2).re) = (Q : Rat) * count3APRat N ones f indA := by grind
      have hrew2 : (Q : Rat) * count3APRat N ones f indA - (sumQC Q F2).re = -((sumQC Q F2).re - (Q : Rat) * count3APRat N ones f indA) := by grind
      rw [hrew1, hrew2, qabs_neg, qabs_mul, show qabs (Q : Rat) = (Q : Rat) from qabs_of_nonneg (by grind)] at h1
      grind
    rw [qabs_mul, show qabs α = α from qabs_of_nonneg hα_nn]
    have hmul := Rat.mul_le_mul_of_nonneg_left htri hα_nn
    have hα_err : α * (3 * (Q : Rat) ^ 4 * δ) ≤ 3 * (Q : Rat) ^ 4 * δ := by
      have hnn := Rat.mul_nonneg (by have := rat_pow_nonneg (by grind : 0 ≤ (Q : Rat)) 4; grind : 0 ≤ 3 * (Q : Rat) ^ 4) hδ_nn
      have := Rat.mul_le_mul_of_nonneg_right hα_le1 hnn; grind
    grind
  -- Term 3
  have hTerm3 : (Q : Rat) * qabs (α * α * count3APRat N ones ones f) ≤ 8 * M * (Q : Rat) * α * (N : Rat) + 35 * (Q : Rat) ^ 4 * δ := by
    have hap := approx_fourier_3ap N Q hNQ z δ hδ_nn hpow hortho ones ones f hg_1 hg_1 hg_f
    let F3 : Nat → QComplex := fun r => qHat N z ones r * qHat N z ones r * qHatNeg2 N z f r
    let F3' : Nat → QComplex := fun r => qHatNeg2 N z f r * qHat N z ones r * qHat N z ones r
    have hF3eq : ∀ r, F3 r = F3' r := fun r => by
      dsimp only [F3, F3']; rw [mul_comm (qHat N z ones r * qHat N z ones r) (qHatNeg2 N z f r), mul_assoc]
    have hF3_0 : F3 0 = zero := by rw [hF3eq]; dsimp only [F3']; rw [hhatNeg2_f0, zero_mul_qc, zero_mul_qc]
    have hS3_re := hsum_drop0 F3 hF3_0
    have hS3_congr : sumRat Q (fun r => if r = 0 then 0 else bnorm (F3 r))
                   = sumRat Q (fun r => if r = 0 then 0 else bnorm (F3' r)) :=
      sumRat_congr Q _ _ (fun r _ => by rw [hF3eq r])
    rw [hS3_congr] at hS3_re
    let M' : Rat := M + 4 * (Q : Rat) * (Q : Rat) * δ
    have hM'_nn : 0 ≤ M' := by have := Rat.mul_nonneg (rat_sq_nonneg (Q : Rat)) hδ_nn; grind
    have hneg2_small : ∀ r, 1 ≤ r → r < Q → bnorm (qHatNeg2 N z f r) ≤ M' := by
      intro r hr1 hrQ
      have hdiff := qHatNeg2_approx_qHat N Q (by omega) z δ hδ_nn hpow hQone f hg_f r hrQ
      have htri := bnorm_add_le (qHatNeg2 N z f r - conj (qHat N z f ((2 * r) % Q))) (conj (qHat N z f ((2 * r) % Q)))
      have hrew : (qHatNeg2 N z f r - conj (qHat N z f ((2 * r) % Q))) + conj (qHat N z f ((2 * r) % Q)) = qHatNeg2 N z f r :=
        ext (by change (_ - _) + _ = _; grind) (by change (_ - _) + _ = _; grind)
      rw [hrew] at htri
      have hcb : bnorm (conj (qHat N z f ((2 * r) % Q))) = bnorm (qHat N z f ((2 * r) % Q)) := by
        unfold bnorm conj; simp only [qabs_neg]
      rw [hcb] at htri
      have h2r_le : bnorm (qHat N z f ((2 * r) % Q)) ≤ M := by
        by_cases h0 : (2 * r) % Q = 0
        · rw [h0, hhat_f0, bnorm_zero]; exact hM_nn
        · exact hall_small ((2 * r) % Q) (by omega) (Nat.mod_lt _ (by omega))
      grind
    have hS3_sq := trilinear_cs_sq Q (qHatNeg2 N z f) (qHat N z ones) (qHat N z ones) M' hM'_nn hneg2_small
    let S3 := sumRat Q (fun r => if r = 0 then 0 else bnorm (F3' r))
    have hS3_nn : 0 ≤ S3 := sumRat_nonneg Q _ (fun r _ => by split; exact Rat.le_refl; exact bnorm_nonneg _)
    have hB3_nn : 0 ≤ 8 * M' * (Q : Rat) * (N : Rat) := Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (by grind)
    have hS3_le : S3 ≤ 8 * M' * (Q : Rat) * (N : Rat) := by
      apply rat_le_of_sq_le_sq hS3_nn hB3_nn
      have hp1_nn : 0 ≤ sumRat Q (fun r => normSq (qHat N z ones r)) := sumRat_nonneg Q _ (fun _ _ => normSq_nonneg _)
      have hprod := rat_mul_le_mul hp1_nn hparseval_1 hp1_nn hparseval_1
      have hm16 := Rat.mul_le_mul_of_nonneg_left hprod (by have := rat_sq_nonneg M'; grind : 0 ≤ 16 * (M' * M'))
      have : 16 * (M' * M') * (sumRat Q (fun r => normSq (qHat N z ones r))) * (sumRat Q (fun r => normSq (qHat N z ones r)))
           = 16 * (M' * M') * (sumRat Q (fun r => normSq (qHat N z ones r)) * sumRat Q (fun r => normSq (qHat N z ones r))) := by grind
      rw [this] at hS3_sq
      exact Rat.le_trans hS3_sq (by grind)
    have hM'QN : 8 * M' * (Q : Rat) * (N : Rat) ≤ 8 * M * (Q : Rat) * (N : Rat) + 32 * (Q : Rat) ^ 4 * δ := by
      have hQ4 : (Q : Rat) ^ 4 = (Q : Rat) * (Q : Rat) * (Q : Rat) * (Q : Rat) := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
      have hNleQ : (Q : Rat) * (Q : Rat) * (Q : Rat) * (N : Rat) ≤ (Q : Rat) * (Q : Rat) * (Q : Rat) * (Q : Rat) :=
        Rat.mul_le_mul_of_nonneg_left hN_leQ (Rat.mul_nonneg (rat_sq_nonneg (Q : Rat)) (by grind))
      have hmul := Rat.mul_le_mul_of_nonneg_right hNleQ (by grind : 0 ≤ 32 * δ)
      rw [hQ4]; dsimp only [M']; grind
    have htri : (Q : Rat) * qabs (count3APRat N ones ones f) ≤ 8 * M * (Q : Rat) * (N : Rat) + 35 * (Q : Rat) ^ 4 * δ := by
      have h1 := qabs_add_le (sumQC Q F3).re ((Q : Rat) * count3APRat N ones ones f - (sumQC Q F3).re)
      have hrew1 : (sumQC Q F3).re + ((Q : Rat) * count3APRat N ones ones f - (sumQC Q F3).re) = (Q : Rat) * count3APRat N ones ones f := by grind
      have hrew2 : (Q : Rat) * count3APRat N ones ones f - (sumQC Q F3).re = -((sumQC Q F3).re - (Q : Rat) * count3APRat N ones ones f) := by grind
      rw [hrew1, hrew2, qabs_neg, qabs_mul, show qabs (Q : Rat) = (Q : Rat) from qabs_of_nonneg (by grind)] at h1
      grind
    rw [qabs_mul, show qabs (α * α) = α * α from qabs_of_nonneg (rat_sq_nonneg α)]
    have hmul := Rat.mul_le_mul_of_nonneg_left htri (rat_sq_nonneg α)
    have hα2_le_α : α * α ≤ α := by have := Rat.mul_le_mul_of_nonneg_left hα_le1 hα_nn; grind
    have hα2_le1 : α * α ≤ 1 := Rat.le_trans hα2_le_α hα_le1
    have h1 : α * α * (8 * M * (Q : Rat) * (N : Rat)) ≤ 8 * M * (Q : Rat) * α * (N : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_right hα2_le_α (Rat.mul_nonneg (Rat.mul_nonneg (by grind : 0 ≤ 8 * M) (by grind : 0 ≤ (Q : Rat))) (by grind : 0 ≤ (N : Rat)))
      grind
    have h2 : α * α * (35 * (Q : Rat) ^ 4 * δ) ≤ 35 * (Q : Rat) ^ 4 * δ := by
      have hnn := Rat.mul_nonneg (by have := rat_pow_nonneg (by grind : 0 ≤ (Q : Rat)) 4; grind : 0 ≤ 35 * (Q : Rat) ^ 4) hδ_nn
      have := Rat.mul_le_mul_of_nonneg_right hα2_le1 hnn; grind
    grind
  have htri_all : qabs (count3APRat N f indA indA + α * count3APRat N ones f indA + α * α * count3APRat N ones ones f)
                ≤ qabs (count3APRat N f indA indA) + qabs (α * count3APRat N ones f indA) + qabs (α * α * count3APRat N ones ones f) := by
    have h1 := qabs_add_le (count3APRat N f indA indA + α * count3APRat N ones f indA) (α * α * count3APRat N ones ones f)
    have h2 := qabs_add_le (count3APRat N f indA indA) (α * count3APRat N ones f indA)
    grind
  have hQ_tri := Rat.mul_le_mul_of_nonneg_left htri_all (by grind : 0 ≤ (Q : Rat))
  grind

/-- **Roth (1953) Fourier-Bias Theorem (Zero Mathlib, Arbitrary 3-AP-Free `A ⊆ [0, N)`):**
    If `A ⊆ [0, N)` is 3-AP-free with density `α = |A| / N ≥ 1 / D` (`D ≥ 1`) and `N ≥ 20 * D^3`,
    then for `Q = 2^(k+2) ∈ [2N, 4N)` and a sharp dyadic root `z`, there exists `1 ≤ r < Q` with
    `bnorm (qHat N z (fun x => (if A x then 1 else 0) - α) r) ≥ α^2 * N / 300`. -/
theorem roth_1953_large_fourier_mode (N D : Nat) (hD : 1 ≤ D) (hN : 20 * D * D * D ≤ N)
    (A : Nat → Bool) (hA : Is3APFreeInt N A)
    (hdense : (N : Rat) ≤ (D : Rat) * (cardSet N A : Rat)) :
    ∃ k : Nat, 2 * N ≤ 2 ^ (k + 2) ∧ 2 ^ (k + 2) < 4 * N ∧
    ∀ δ : Rat, 0 < δ → δ ≤ 1 / (1000000 * ((2 ^ (k + 2) : Nat) : Rat) ^ 5 * (D : Rat) ^ 6) →
    ∀ z : QComplex,
      (∀ t, t ≤ 4 * (2 ^ (k + 2)) * (2 ^ (k + 2)) → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ) →
      bnorm (pow z (2 ^ (k + 2)) - one) ≤ δ →
      (∀ r, 1 ≤ r → r < 2 ^ (k + 2) →
        normSq (sumQC (2 ^ (k + 2)) (fun x => pow z (r * x))) ≤ δ ∧
        bnorm (sumQC (2 ^ (k + 2)) (fun x => pow z (r * x))) ≤ δ) →
      ∃ r : Nat, 1 ≤ r ∧ r < 2 ^ (k + 2) ∧
        let α : Rat := (cardSet N A : Rat) / (N : Rat)
        let f : Nat → Rat := fun x => (if A x then 1 else 0) - α
        (α * α * (N : Rat)) / 300 ≤ bnorm (qHat N z f r) := by
  have hN_ge20 : 20 ≤ N := by
    have hD2 : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega)
    have hD3 : 1 ≤ D * D * D := Nat.mul_pos hD2 (by omega)
    have h20 : 20 ≤ 20 * (D * D * D) := by have := Nat.mul_le_mul_left 20 hD3; omega
    have hass : 20 * D * D * D = 20 * (D * D * D) := by grind
    omega
  obtain ⟨k, hQ_lo, hQ_hi⟩ := exists_dyadic_modulus N (by omega)
  let Q := 2 ^ (k + 2)
  refine ⟨k, hQ_lo, hQ_hi, ?_⟩
  intro δ hδ_pos hδ_tiny z hpow hQone hortho
  let α : Rat := (cardSet N A : Rat) / (N : Rat)
  let indA : Nat → Rat := fun x => if A x then 1 else 0
  let ones : Nat → Rat := fun _ => 1
  let f : Nat → Rat := fun x => indA x - α
  have hQ_ge1_nat : 1 ≤ Q := by dsimp only [Q]; omega
  have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
  have hQ_pos : (0 : Rat) < (Q : Rat) := rat_natCast_pos (by omega)
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos (by omega)
  have hQ_ge1 : (1 : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hQ_ge1_nat
  have hD_ge1 : (1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hD
  have hα_nn : 0 ≤ α := rat_div_nonneg (rat_natCast_nonneg _) hN_pos
  have hα_le1 : α ≤ 1 := by
    apply rat_div_le_of_le_mul hN_pos
    have := Rat.natCast_le_natCast.mpr (cardSet_le N A); grind
  have hα_ge : 1 / (D : Rat) ≤ α := by
    apply rat_le_div_of_mul_le hN_pos
    have hrew : 1 / (D : Rat) * (N : Rat) = (N : Rat) / (D : Rat) := by simp only [Rat.div_def]; grind
    rw [hrew]; exact rat_div_le_of_le_mul hD_pos (by grind)
  have hcard_eq : (cardSet N A : Rat) = α * (N : Rat) := by
    dsimp only [α]; rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
  have hsum_f : sumRat N f = 0 := by
    dsimp only [f]
    rw [sumRat_sub, sumRat_indA_eq_cardSet N A, sumRat_const, hcard_eq]; grind
  have hhat_f0 : qHat N z f 0 = zero := by
    unfold qHat
    have hcon : sumQC N (fun x => scale (f x) (pow z (0 * x))) = sumQC N (fun x => scale (f x) one) :=
      sumQC_congr N _ _ (fun x _ => by simp [pow])
    rw [hcon, sumQC_real, hsum_f]; rfl
  have hhatNeg2_f0 : qHatNeg2 N z f 0 = zero := by
    unfold qHatNeg2
    have hconj1 : conj one = one := ext rfl (by change -(0 : Rat) = 0; grind)
    have hcon : sumQC N (fun w => scale (f w) (conj (pow z (2 * 0 * w)))) = sumQC N (fun w => scale (f w) one) :=
      sumQC_congr N _ _ (fun w _ => by rw [show 2 * 0 * w = 0 by omega, pow, hconj1])
    rw [hcon, sumQC_real, hsum_f]; rfl
  have hg_A : ∀ x, x < N → qabs (indA x) ≤ 1 := fun x _ => by dsimp only [indA]; cases A x <;> unfold qabs <;> grind
  have hg_1 : ∀ x, x < N → qabs (ones x) ≤ 1 := fun _ _ => by dsimp only [ones]; unfold qabs; grind
  have hg_f : ∀ x, x < N → qabs (f x) ≤ 1 := fun x _ => by
    dsimp only [f, indA]; cases A x <;> (rw [qabs_le_iff]; constructor <;> grind)
  by_cases hex : ∃ r, 1 ≤ r ∧ r < Q ∧ (α * α * (N : Rat)) / 300 ≤ bnorm (qHat N z f r)
  · exact hex
  · exfalso
    let M : Rat := (α * α * (N : Rat)) / 300
    have hM_nn : 0 ≤ M := rat_div_nonneg (Rat.mul_nonneg (rat_sq_nonneg α) (by grind)) (by decide)
    have hall_small : ∀ r, 1 ≤ r → r < Q → bnorm (qHat N z f r) ≤ M := by
      intro r hr1 hrQ
      by_cases hge : M ≤ bnorm (qHat N z f r)
      · exact absurd ⟨r, hr1, hrQ, hge⟩ hex
      · grind
    obtain ⟨hparseval_A, hparseval_1, hparseval_A_neg2⟩ :=
      roth_parseval_bounds N D k hD (by omega) hQ_lo A hdense δ hδ_pos hδ_tiny z hpow hQone hortho
    have hdecomp : count3APRat N indA indA indA - α * α * α * count3APRat N ones ones ones
                 = count3APRat N f indA indA
                   + α * count3APRat N ones f indA
                   + α * α * count3APRat N ones ones f := by
      unfold count3APRat
      rw [← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_sub, ← sumRat_add, ← sumRat_add]
      apply sumRat_congr; intro x _
      rw [← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_sub, ← sumRat_add, ← sumRat_add]
      apply sumRat_congr; intro y _
      rw [← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_mul_left, ← sumRat_sub, ← sumRat_add, ← sumRat_add]
      apply sumRat_congr; intro w _
      by_cases h : x + y = 2 * w
      · simp only [h, ↓reduceIte]; dsimp only [f, ones]; grind
      · simp only [h, ↓reduceIte]; grind
    have hα2N_ge : 20 ≤ α * α * (N : Rat) := by
      have hD2_pos : 0 < (D : Rat) * (D : Rat) := rat_mul_pos hD_pos hD_pos
      have hα2_ge : 1 / ((D : Rat) * (D : Rat)) ≤ α * α := by
        have h1 := rat_mul_le_mul (rat_div_nonneg (by decide) hD_pos) hα_ge (rat_div_nonneg (by decide) hD_pos) hα_ge
        have h2 : (1 / (D : Rat)) * (1 / (D : Rat)) = 1 / ((D : Rat) * (D : Rat)) := by
          simp only [Rat.div_def]; rw [rat_mul_inv_mul (by grind) (by grind)]; grind
        rwa [h2] at h1
      have hD2_ge : 20 * ((D : Rat) * (D : Rat)) ≤ (N : Rat) := by
        have hN_rat := Rat.natCast_le_natCast.mpr hN
        simp only [Rat.natCast_mul] at hN_rat
        have h20 : ((20 : Nat) : Rat) = 20 := rfl; rw [h20] at hN_rat
        have hm := Rat.mul_le_mul_of_nonneg_left hD_ge1 (by grind : 0 ≤ 20 * ((D : Rat) * (D : Rat)))
        grind
      have hm := rat_mul_le_mul (rat_div_nonneg (by decide) hD2_pos) hα2_ge (by grind : 0 ≤ 20 * ((D : Rat) * (D : Rat))) hD2_ge
      have hcancel : 1 / ((D : Rat) * (D : Rat)) * (20 * ((D : Rat) * (D : Rat))) = 20 := by
        simp only [Rat.div_def]
        have : 1 * ((D : Rat) * (D : Rat))⁻¹ * (20 * ((D : Rat) * (D : Rat)))
             = 20 * (((D : Rat) * (D : Rat))⁻¹ * ((D : Rat) * (D : Rat))) := by grind
        rw [this, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
      grind
    have hLHS_ge : α * α * α * (N : Rat) * (N : Rat) / 4
                 ≤ qabs (count3APRat N f indA indA + α * count3APRat N ones f indA + α * α * count3APRat N ones ones f) := by
      rw [← hdecomp, count3APRat_of_3APFree N A hA, hcard_eq]
      have hT3_1 := count3APRat_all_ones_ge N (by omega)
      have h1 := Rat.mul_le_mul_of_nonneg_left hT3_1 (Rat.mul_nonneg (rat_sq_nonneg α) hα_nn)
      have h2 : α * (N : Rat) ≤ α * α * α * (N : Rat) * (N : Rat) / 20 := by
        have := Rat.mul_le_mul_of_nonneg_left hα2N_ge (Rat.mul_nonneg hα_nn (by grind : 0 ≤ (N : Rat)))
        have hrew : α * (N : Rat) * (α * α * (N : Rat)) = α * α * α * (N : Rat) * (N : Rat) := by grind
        rw [hrew] at this
        exact rat_le_div_of_mul_le (by decide : (0 : Rat) < 20) (by grind)
      have hneg := neg_le_qabs (α * (N : Rat) - α * α * α * count3APRat N ones ones ones)
      have h3 : α * α * α * ((N : Rat) * (N : Rat) / 3) = α * α * α * (N : Rat) * (N : Rat) / 3 := by
        simp only [Rat.div_def]; grind
      have hnn3 : 0 ≤ α * α * α * (N : Rat) * (N : Rat) :=
        Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_sq_nonneg α) hα_nn) (by grind)) (by grind)
      grind
    have hE_tiny : 100 * (Q : Rat) ^ 4 * δ ≤ α * α * α * (N : Rat) * (N : Rat) / 100 := by
      have hQ5_pos : 0 < (Q : Rat) ^ 5 := rat_pow_pos hQ_pos 5
      have hD6_pos : 0 < (D : Rat) ^ 6 := rat_pow_pos hD_pos 6
      have hD3_pos : 0 < (D : Rat) ^ 3 := rat_pow_pos hD_pos 3
      have hden_pos : 0 < 1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6 :=
        rat_mul_pos (rat_mul_pos (by decide) hQ5_pos) hD6_pos
      have hstep1 : 100 * (Q : Rat) ^ 4 * δ ≤ 1 / (10000 * (D : Rat) ^ 6) := by
        have h100Q4_nn : 0 ≤ 100 * (Q : Rat) ^ 4 :=
          Rat.mul_nonneg (by decide : (0 : Rat) ≤ 100) (rat_pow_nonneg (by grind) 4)
        have h1 := Rat.mul_le_mul_of_nonneg_left hδ_tiny h100Q4_nn
        have h2 : 100 * (Q : Rat) ^ 4 * (1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)) ≤ 1 / (10000 * (D : Rat) ^ 6) := by
          apply rat_le_div_of_mul_le (rat_mul_pos (by decide) hD6_pos)
          have hrew : 100 * (Q : Rat) ^ 4 * (1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)) * (10000 * (D : Rat) ^ 6)
                    = (1000000 * (Q : Rat) ^ 4 * (D : Rat) ^ 6) / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6) := by
            simp only [Rat.div_def]; grind
          rw [hrew]; apply rat_div_le_of_le_mul hden_pos
          rw [Rat.pow_succ (Q : Rat) 4]
          have hQ4D6 : 0 ≤ 1000000 * (Q : Rat) ^ 4 * (D : Rat) ^ 6 :=
            Rat.mul_nonneg (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 1000000) (rat_pow_nonneg (by grind) 4)) (rat_pow_nonneg (by grind) 6)
          have hm := Rat.mul_le_mul_of_nonneg_left hQ_ge1 hQ4D6
          grind
        exact Rat.le_trans h1 h2
      have hα3_ge : 1 / ((D : Rat) ^ 3) ≤ α * α * α := by
        have h1 := rat_pow_le_pow (rat_div_nonneg (by decide) hD_pos) hα_ge 3
        have h2 : (1 / (D : Rat)) ^ 3 = 1 / ((D : Rat) ^ 3) := by
          simp only [Rat.pow_succ, Rat.pow_zero, Rat.div_def]
          rw [rat_mul_inv_mul (by grind) (by grind), rat_mul_inv_mul (by grind) (by grind)]; grind
        have h3 : α ^ 3 = α * α * α := by simp only [Rat.pow_succ, Rat.pow_zero]; grind
        rw [h2, h3] at h1; exact h1
      have hD3_le_D6 : (D : Rat) ^ 3 ≤ (D : Rat) ^ 6 := rat_pow_mono_exp hD_ge1 (by decide)
      have hstep2 : 1 / (10000 * (D : Rat) ^ 6) ≤ 1 / (100 * (D : Rat) ^ 3) :=
        rat_one_div_le_one_div (rat_mul_pos (by decide) hD3_pos) (by grind)
      have hstep3 : 1 / (100 * (D : Rat) ^ 3) ≤ α * α * α * (N : Rat) * (N : Rat) / 100 := by
        have hrew1 : 1 / (100 * (D : Rat) ^ 3) = (1 / (D : Rat) ^ 3) / 100 := by
          simp only [Rat.div_def]; rw [rat_mul_inv_mul (by decide) (by grind)]; grind
        have hN2_ge1 : (1 : Rat) ≤ (N : Rat) * (N : Rat) := by
          have hN1 : (1 : Rat) ≤ (N : Rat) := Rat.natCast_le_natCast.mpr (Nat.le_trans (by decide : 1 ≤ 20) hN_ge20)
          have := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) hN1 (by decide : (0 : Rat) ≤ 1) hN1; grind
        have hm := rat_mul_le_mul (rat_div_nonneg (by decide) hD3_pos) hα3_ge (by decide : (0 : Rat) ≤ 1) hN2_ge1
        have hinv100 : (0 : Rat) ≤ (100 : Rat)⁻¹ := by have := rat_inv_pos (by decide : (0 : Rat) < 100); grind
        rw [hrew1]; simp only [Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right (by grind) hinv100
      exact Rat.le_trans hstep1 (Rat.le_trans hstep2 hstep3)
    have hRHS_le := roth_trilinear_sum_bound N Q hQ_lo hQ_ge1_nat z δ (by grind) hpow hQone hortho indA ones f α M
                      hα_nn hα_le1 hM_nn hg_A hg_1 hg_f hhat_f0 hhatNeg2_f0 hall_small
                      hparseval_A hparseval_1 hparseval_A_neg2
    have hQ_lhs := Rat.mul_le_mul_of_nonneg_left hLHS_ge (by grind : 0 ≤ (Q : Rat))
    have h41_le_Q : 41 * (Q : Rat) ^ 4 * δ ≤ (Q : Rat) * (α * α * α * (N : Rat) * (N : Rat) / 100) := by
      have hN_nn : (0 : Rat) ≤ (N : Rat) := rat_natCast_nonneg N
      have hnn := rat_div_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (rat_sq_nonneg α) hα_nn) hN_nn) hN_nn) (by decide : (0 : Rat) < 100)
      have hQ1 := Rat.mul_le_mul_of_nonneg_right hQ_ge1 hnn
      have hQ4δ_nn : 0 ≤ (Q : Rat) ^ 4 * δ := Rat.mul_nonneg (rat_pow_nonneg (by grind) 4) (by grind)
      grind
    have hpos_final : 0 < (Q : Rat) * (α * α * α * (N : Rat) * (N : Rat)) := by
      have hα_pos : 0 < α := by have := rat_div_pos (by decide : (0 : Rat) < 1) hD_pos; grind
      exact rat_mul_pos hQ_pos (rat_mul_pos (rat_mul_pos (rat_mul_pos (rat_mul_pos hα_pos hα_pos) hα_pos) hN_pos) hN_pos)
    dsimp only [M] at hRHS_le
    grind

/-! ### Part A.6 — Phase Lipschitz, Block Decomposition, Density Increment & Roth (1953) over ℤ -/

/-- Exact Dirichlet phase Lipschitz bound: `bnorm (pow z (q * r) - one) ≤ 801 / L`. -/
theorem bnorm_pow_qr_sub_one (Q L q r : Nat) (hQ : 1 ≤ Q) (hL1 : 1 ≤ L) (hLQ : L ≤ Q)
    (hq1 : 1 ≤ q) (hqL : q ≤ L) (hrQ : r < Q)
    (hdir : (q * r) % Q ≤ Q / L ∨ Q - (q * r) % Q ≤ Q / L)
    (z : QComplex) (δ : Rat) (hδ_nn : 0 ≤ δ) (hδ_le : 8 * (Q : Rat) * δ ≤ 1 / (L : Rat)) (hδ_half : δ ≤ 1 / 2)
    (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ)
    (hQone : bnorm (pow z Q - one) ≤ δ)
    (hstep : bnorm (z - one) ≤ 100 / (Q : Rat)) :
    bnorm (pow z (q * r) - one) ≤ 801 / (L : Rat) := by
  have hQ_pos : (0 : Rat) < (Q : Rat) := rat_natCast_pos (by omega)
  have hL_pos : (0 : Rat) < (L : Rat) := rat_natCast_pos (by omega)
  let u := (q * r) % Q
  let m := (q * r) / Q
  have hqr_eq : q * r = Q * m + u := (Nat.div_add_mod (q * r) Q).symm
  have hu_lt : u < Q := Nat.mod_lt _ (by omega)
  have hm_lt : m < Q := by
    apply Nat.div_lt_of_lt_mul
    have h1 : q * r < q * Q := Nat.mul_lt_mul_of_pos_left hrQ (by omega)
    have h2 : q * Q ≤ Q * Q := Nat.mul_le_mul_right Q (by omega)
    omega
  have hQm_le : Q * m ≤ 4 * Q * Q := by
    have h1 : Q * m ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
    have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
  have hQm1_le : Q * (m + 1) ≤ 4 * Q * Q := by
    have h1 : Q * (m + 1) ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
    have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
  have hdiv_rat : ((Q / L : Nat) : Rat) * (100 / (Q : Rat)) ≤ 100 / (L : Rat) := by
    have hnat : (Q / L) * L ≤ Q := by rw [Nat.mul_comm]; exact Nat.mul_div_le Q L
    have hrat : ((Q / L : Nat) : Rat) * (L : Rat) ≤ (Q : Rat) := by
      have := Rat.natCast_le_natCast.mpr hnat; rwa [Rat.natCast_mul] at this
    have h1 : ((Q / L : Nat) : Rat) ≤ (Q : Rat) / (L : Rat) := rat_le_div_of_mul_le hL_pos hrat
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (rat_div_nonneg (by decide : (0 : Rat) ≤ 100) hQ_pos)
    have hrew : ((Q : Rat) / (L : Rat)) * (100 / (Q : Rat)) = 100 / (L : Rat) := by
      simp only [Rat.div_def]
      have : (Q : Rat) * (L : Rat)⁻¹ * (100 * (Q : Rat)⁻¹) = 100 * (L : Rat)⁻¹ * ((Q : Rat) * (Q : Rat)⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    rwa [hrew] at h2
  rcases hdir with hu_le | hv_le
  · have hsplit : pow z (q * r) - one = pow z (Q * m) * (pow z u - one) + (pow z (Q * m) - one) := by
      rw [hqr_eq, pow_add, mul_sub, mul_one]
      exact ext (by change _ - 1 = (_ - _) + (_ - 1); grind) (by change _ - 0 = (_ - _) + (_ - 0); grind)
    rw [hsplit]
    have h1 := bnorm_add_le (pow z (Q * m) * (pow z u - one)) (pow z (Q * m) - one)
    have h2 := bnorm_mul_le (pow z (Q * m)) (pow z u - one)
    have hQm_bd : bnorm (pow z (Q * m)) ≤ 2 := (hpow (Q * m) hQm_le).1
    have hu_bd : bnorm (pow z u - one) ≤ 200 / (L : Rat) := by
      have hl := bnorm_pow_sub_one_linear z u (fun t ht => (hpow t (by
        have h1 : t ≤ Q * Q := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right Q (by omega))
        have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1)
      have hu_rat : (u : Rat) ≤ ((Q / L : Nat) : Rat) := Rat.natCast_le_natCast.mpr hu_le
      have hm1 := rat_mul_le_mul (by have := rat_natCast_nonneg u; grind) (by grind : 2 * (u : Rat) ≤ 2 * ((Q / L : Nat) : Rat))
                    (bnorm_nonneg _) hstep
      have hrew : 2 * ((Q / L : Nat) : Rat) * (100 / (Q : Rat)) = 2 * (((Q / L : Nat) : Rat) * (100 / (Q : Rat))) := by grind
      have hrew2 : 2 * (100 / (L : Rat)) = 200 / (L : Rat) := by simp only [Rat.div_def]; grind
      exact Rat.le_trans hl (Rat.le_trans hm1 (by rw [hrew, ← hrew2]; exact Rat.mul_le_mul_of_nonneg_left hdiv_rat (by decide)))
    have hQm_err : bnorm (pow z (Q * m) - one) ≤ 2 * (Q : Rat) * δ := by
      have hl := bnorm_pow_Q_mul_sub_one z Q m (fun j hj => (hpow (Q * j) (by
        have h1 : Q * j ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
        have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1)
      have hm_rat : (m : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      exact Rat.le_trans hl (rat_mul_le_mul (by have := rat_natCast_nonneg m; grind) (by grind) (bnorm_nonneg _) hQone)
    have hm2 := rat_mul_le_mul (bnorm_nonneg _) hQm_bd (bnorm_nonneg _) hu_bd
    have hL_nn : (0 : Rat) ≤ 1 / (L : Rat) := rat_div_nonneg (by decide) hL_pos
    have hQδ_nn : 0 ≤ (Q : Rat) * δ := Rat.mul_nonneg (by grind) hδ_nn
    simp only [Rat.div_def] at hm2 hδ_le hL_nn ⊢; grind
  · let v := Q - u
    have hv_lt : v ≤ Q := by omega
    have hqr_v : q * r + v = Q * (m + 1) := by rw [hqr_eq, Nat.mul_add, Nat.mul_one]; omega
    have hmul_id : (pow z (q * r) - one) * pow z v = (pow z (Q * (m + 1)) - one) - (pow z v - one) := by
      rw [sub_mul, one_mul, ← pow_add, hqr_v]
      exact ext (by change _ - _ = (_ - 1) - (_ - 1); grind) (by change _ - _ = (_ - 0) - (_ - 0); grind)
    have hconj_id : scale (normSq (pow z v)) (pow z (q * r) - one)
                  = ((pow z (Q * (m + 1)) - one) - (pow z v - one)) * conj (pow z v) := by
      rw [← hmul_id, mul_assoc, mul_conj]
      exact ext (by change normSq (pow z v) * _ = _ * normSq (pow z v) - _ * 0; grind)
                (by change normSq (pow z v) * _ = _ * 0 + _ * normSq (pow z v); grind)
    have hv_le4 : v ≤ 4 * Q * Q := by
      have h1 : Q ≤ Q * Q := Nat.le_mul_of_pos_right Q (by omega)
      have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
    have hns_ge : 1 / 2 ≤ normSq (pow z v) := by
      have := (qabs_le_iff.mp (hpow v hv_le4).2).1; grind
    have hsc : (1 / 2) * bnorm (pow z (q * r) - one) ≤ bnorm (scale (normSq (pow z v)) (pow z (q * r) - one)) := by
      rw [bnorm_scale, qabs_of_nonneg (normSq_nonneg _)]
      exact Rat.mul_le_mul_of_nonneg_right hns_ge (bnorm_nonneg _)
    rw [hconj_id] at hsc
    have h1 := bnorm_mul_le ((pow z (Q * (m + 1)) - one) - (pow z v - one)) (conj (pow z v))
    have hcb : bnorm (conj (pow z v)) = bnorm (pow z v) := by unfold bnorm conj; simp only [qabs_neg]
    have hv_bd2 : bnorm (conj (pow z v)) ≤ 2 := by rw [hcb]; exact (hpow v hv_le4).1
    have hdiff_tri : bnorm ((pow z (Q * (m + 1)) - one) - (pow z v - one))
                   ≤ bnorm (pow z (Q * (m + 1)) - one) + bnorm (pow z v - one) := by
      have hneg : ∀ a b : QComplex, a - b = a + scale (-1) b := fun a b =>
        ext (by change a.re - b.re = a.re + (-1) * b.re; grind) (by change a.im - b.im = a.im + (-1) * b.im; grind)
      rw [hneg]; have := bnorm_add_le (pow z (Q * (m + 1)) - one) (scale (-1) (pow z v - one))
      rw [bnorm_scale] at this
      have hq1 : qabs (-1 : Rat) = 1 := by unfold qabs; grind
      rw [hq1] at this; grind
    have hQm1_err : bnorm (pow z (Q * (m + 1)) - one) ≤ 2 * (Q : Rat) * δ := by
      have hl := bnorm_pow_Q_mul_sub_one z Q (m + 1) (fun j hj => (hpow (Q * j) (by
        have h1 : Q * j ≤ Q * Q := Nat.mul_le_mul_left Q (by omega)
        have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1)
      have hm1_rat : ((m + 1 : Nat) : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr (by omega)
      exact Rat.le_trans hl (rat_mul_le_mul (by have := rat_natCast_nonneg (m + 1); grind) (by grind) (bnorm_nonneg _) hQone)
    have hv_err : bnorm (pow z v - one) ≤ 200 / (L : Rat) := by
      have hl := bnorm_pow_sub_one_linear z v (fun t ht => (hpow t (by
        have h1 : t ≤ Q * Q := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right Q (by omega))
        have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega)).1)
      have hv_rat : (v : Rat) ≤ ((Q / L : Nat) : Rat) := Rat.natCast_le_natCast.mpr hv_le
      have hm1 := rat_mul_le_mul (by have := rat_natCast_nonneg v; grind) (by grind : 2 * (v : Rat) ≤ 2 * ((Q / L : Nat) : Rat))
                    (bnorm_nonneg _) hstep
      have hrew : 2 * ((Q / L : Nat) : Rat) * (100 / (Q : Rat)) = 2 * (((Q / L : Nat) : Rat) * (100 / (Q : Rat))) := by grind
      have hrew2 : 2 * (100 / (L : Rat)) = 200 / (L : Rat) := by simp only [Rat.div_def]; grind
      exact Rat.le_trans hl (Rat.le_trans hm1 (by rw [hrew, ← hrew2]; exact Rat.mul_le_mul_of_nonneg_left hdiv_rat (by decide)))
    have hsum_err : bnorm ((pow z (Q * (m + 1)) - one) - (pow z v - one)) ≤ 2 * (Q : Rat) * δ + 200 / (L : Rat) :=
      Rat.le_trans hdiff_tri (by grind)
    have hm2 := rat_mul_le_mul (bnorm_nonneg _) hsum_err (bnorm_nonneg _) hv_bd2
    have hhalf_le : (1 / 2) * bnorm (pow z (q * r) - one) ≤ (2 * (Q : Rat) * δ + 200 / (L : Rat)) * 2 :=
      Rat.le_trans hsc (Rat.le_trans h1 hm2)
    have hL_nn : (0 : Rat) ≤ 1 / (L : Rat) := rat_div_nonneg (by decide) hL_pos
    simp only [Rat.div_def] at hhalf_le hδ_le hL_nn ⊢; grind

/-- Exact block-decomposition identity for `sumRat` on `[0, K * (q * M))`. -/
theorem sumRat_block_decomp (K q M : Nat) (F : Nat → Rat) :
    sumRat (K * (q * M)) F
    = sumRat K (fun j => sumRat q (fun b => sumRat M (fun i => F (j * (q * M) + b + i * q)))) := by
  induction K with
  | zero => simp [sumRat]
  | succ k ih =>
    have hstep : (k + 1) * (q * M) = k * (q * M) + q * M := by rw [Nat.add_mul, Nat.one_mul]
    rw [hstep, sumRat_split, ih, sumRat]
    congr 1
    have hblock : ∀ m (G : Nat → Rat),
        sumRat (q * m) G = sumRat q (fun b => sumRat m (fun i => G (b + i * q))) := by
      intro m G; induction m with
      | zero => simp [sumRat]; exact (sumRat_zero q).symm
      | succ m' ihm =>
        have hqm : q * (m' + 1) = q * m' + q := by rw [Nat.mul_add, Nat.mul_one]
        rw [hqm, sumRat_split, ihm]
        have hadd : sumRat q (fun b => sumRat (m' + 1) (fun i => G (b + i * q)))
                  = sumRat q (fun b => sumRat m' (fun i => G (b + i * q)))
                    + sumRat q (fun b => G (b + m' * q)) := by
          rw [← sumRat_add]; apply sumRat_congr; intro b _; simp only [sumRat]
        rw [hadd]; congr 1
        apply sumRat_congr; intro b _; congr 1; rw [Nat.mul_comm q m', Nat.add_comm]
    rw [hblock M (fun t => F (k * (q * M) + t))]
    apply sumRat_congr; intro b _; apply sumRat_congr; intro i _; congr 1; omega

/-- Exact block-decomposition identity for `sumQC` on `[0, K * (q * M))`. -/
theorem sumQC_block_decomp (K q M : Nat) (F : Nat → QComplex) :
    sumQC (K * (q * M)) F
    = sumQC K (fun j => sumQC q (fun b => sumQC M (fun i => F (j * (q * M) + b + i * q)))) := by
  induction K with
  | zero => simp [sumQC]
  | succ k ih =>
    have hstep : (k + 1) * (q * M) = k * (q * M) + q * M := by rw [Nat.add_mul, Nat.one_mul]
    rw [hstep, sumQC_split, ih, sumQC]
    congr 1
    have hblock : ∀ m (G : Nat → QComplex),
        sumQC (q * m) G = sumQC q (fun b => sumQC m (fun i => G (b + i * q))) := by
      intro m G; induction m with
      | zero =>
        simp only [Nat.mul_zero, sumQC]
        have hz : ∀ n, sumQC n (fun _ => zero) = zero := fun n => by
          induction n with | zero => rfl | succ j ihj => simp only [sumQC, ihj]; exact ext (by change 0 + 0 = 0; grind) (by change 0 + 0 = 0; grind)
        exact (hz q).symm
      | succ m' ihm =>
        have hqm : q * (m' + 1) = q * m' + q := by rw [Nat.mul_add, Nat.mul_one]
        rw [hqm, sumQC_split, ihm]
        have hadd : sumQC q (fun b => sumQC (m' + 1) (fun i => G (b + i * q)))
                  = sumQC q (fun b => sumQC m' (fun i => G (b + i * q)))
                    + sumQC q (fun b => G (b + m' * q)) := by
          rw [← sumQC_add]; apply sumQC_congr; intro b _; simp only [sumQC]
        rw [hadd]; congr 1
        apply sumQC_congr; intro b _; congr 1; rw [Nat.mul_comm q m', Nat.add_comm]
    rw [hblock M (fun t => F (k * (q * M) + t))]
    apply sumQC_congr; intro b _; apply sumQC_congr; intro i _; congr 1; omega

/-- Modular per-block Fourier bound for step-`q`, length-`M` arithmetic progressions. -/
theorem roth_block_fourier_bound (N Q L q M r a : Nat) (_hL_pos : (0 : Rat) < (L : Rat))
    (ha_lt : a < N) (hN_le_Q : N ≤ Q) (hrQ : r < Q) (hqM_le_N : q * M ≤ N)
    (z : QComplex) (hpow : ∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2)
    (hqr_lip : bnorm (pow z (q * r) - one) ≤ 801 / (L : Rat))
    (f : Nat → Rat) (hf_le1 : ∀ x, qabs (f x) ≤ 1) :
    bnorm (sumQC M (fun i => scale (f (a + i * q)) (pow z (r * (a + i * q)))))
    ≤ 2 * qabs (sumRat M (fun i => f (a + i * q))) + 3204 * (M : Rat) * (M : Rat) / (L : Rat) := by
  let S := sumRat M (fun i => f (a + i * q))
  have hfactor : sumQC M (fun i => scale (f (a + i * q)) (pow z (r * (a + i * q))))
               = pow z (r * a) * (scale S one
                 + sumQC M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one))) := by
    have hrew : sumQC M (fun i => scale (f (a + i * q)) (pow z (r * (a + i * q))))
              = sumQC M (fun i => pow z (r * a) * scale (f (a + i * q)) (pow z (i * (q * r)))) := by
      apply sumQC_congr; intro i _
      rw [scale_mul_right, ← pow_add]
      congr 2
      calc r * (a + i * q) = r * a + r * (i * q) := Nat.mul_add r a (i * q)
        _ = r * a + i * (q * r) := by grind
    rw [hrew, sumQC_mul_left]; congr 1
    have hreal : scale S one = sumQC M (fun i => scale (f (a + i * q)) one) := by
      rw [sumQC_real]; exact ext (by change S * 1 = S; grind) (by change S * 0 = 0; grind)
    rw [hreal, ← sumQC_add]; apply sumQC_congr; intro i _
    exact ext
      (by change f (a + i * q) * (pow z (i * (q * r))).re = f (a + i * q) * 1 + f (a + i * q) * ((pow z (i * (q * r))).re - 1); grind)
      (by change f (a + i * q) * (pow z (i * (q * r))).im = f (a + i * q) * 0 + f (a + i * q) * ((pow z (i * (q * r))).im - 0); grind)
  rw [hfactor]
  have hm1 := bnorm_mul_le (pow z (r * a)) (scale S one + sumQC M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one)))
  have hra : r * a ≤ 4 * Q * Q := by
    have h1 : r * a ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
  have hra_bd : bnorm (pow z (r * a)) ≤ 2 := hpow (r * a) hra
  have htri := bnorm_add_le (scale S one) (sumQC M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one)))
  have hsc1 : bnorm (scale S one) = qabs S := by
    rw [bnorm_scale]; unfold bnorm one qabs; grind
  have herr : bnorm (sumQC M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one)))
            ≤ 1602 * (M : Rat) * (M : Rat) / (L : Rat) := by
    have h1 := bnorm_sumQC_le M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one))
                 (1602 * (M : Rat) / (L : Rat)) (by
      intro i hi
      rw [bnorm_scale]
      have hlip : bnorm (pow z (i * (q * r)) - one) ≤ 1602 * (M : Rat) / (L : Rat) := by
        rw [Nat.mul_comm i (q * r), pow_mul]
        have hl := bnorm_pow_sub_one_linear (pow z (q * r)) i (fun t ht => by
          rw [← pow_mul]
          exact hpow ((q * r) * t) (by
            have h1' : q * t ≤ N := Nat.le_trans (Nat.mul_le_mul_left q (by omega)) hqM_le_N
            have h2' : (q * r) * t = (q * t) * r := by grind
            have h3' : (q * t) * r ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
            have h4' : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q
            omega))
        have hi_rat : (i : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr (by omega)
        have hm := rat_mul_le_mul (by have := rat_natCast_nonneg i; grind) (by grind : 2 * (i : Rat) ≤ 2 * (M : Rat))
                     (bnorm_nonneg _) hqr_lip
        have hrew : 2 * (M : Rat) * (801 / (L : Rat)) = 1602 * (M : Rat) / (L : Rat) := by
          simp only [Rat.div_def]; grind
        exact Rat.le_trans hl (by rwa [hrew] at hm)
      have hmul := rat_mul_le_mul (qabs_nonneg (f (a + i * q))) (hf_le1 (a + i * q))
                     (bnorm_nonneg (pow z (i * (q * r)) - one)) hlip
      have h1 : (1 : Rat) * (1602 * (M : Rat) / (L : Rat)) = 1602 * (M : Rat) / (L : Rat) := by grind
      rwa [h1] at hmul)
    have hrew : (M : Rat) * (1602 * (M : Rat) / (L : Rat)) = 1602 * (M : Rat) * (M : Rat) / (L : Rat) := by
      simp only [Rat.div_def]; grind
    rwa [hrew] at h1
  have hsum_bd : bnorm (scale S one + sumQC M (fun i => scale (f (a + i * q)) (pow z (i * (q * r)) - one)))
               ≤ qabs S + 1602 * (M : Rat) * (M : Rat) / (L : Rat) := by
    rw [hsc1] at htri; exact Rat.le_trans htri (by grind)
  have htot := Rat.le_trans hm1 (rat_mul_le_mul (bnorm_nonneg _) hra_bd (bnorm_nonneg _) hsum_bd)
  have hrew2 : 2 * (qabs S + 1602 * (M : Rat) * (M : Rat) / (L : Rat))
             = 2 * qabs S + 3204 * (M : Rat) * (M : Rat) / (L : Rat) := by simp only [Rat.div_def]; grind
  rwa [hrew2] at htot

/-- **Roth (1953) Density-Increment Theorem over `ℤ` (Zero Mathlib):**
    For any `D ≥ 1`, `Mtarget ≥ 1`, `N ≥ (6000000 * D^2 * (Mtarget + 1))^2`, and any 3-AP-free
    `A ⊆ [0, N)` with density `α = |A| / N ≥ 1 / D`, there exists a sub-progression length
    `M ≥ Mtarget` and a 3-AP-free subset `B ⊆ [0, M)` with strictly higher density:
    `|B| / M ≥ α + α^2 / 2400`. -/
theorem roth_1953_density_increment (N D Mtarget : Nat) (hD : 1 ≤ D) (hMt : 1 ≤ Mtarget)
    (hN : (6000000 * D * D * (Mtarget + 1)) * (6000000 * D * D * (Mtarget + 1)) ≤ N)
    (A : Nat → Bool) (hA : Is3APFreeInt N A)
    (hdense : (N : Rat) ≤ (D : Rat) * (cardSet N A : Rat)) :
    ∃ (M : Nat) (B : Nat → Bool),
      Mtarget ≤ M ∧ Is3APFreeInt M B ∧
      let α : Rat := (cardSet N A : Rat) / (N : Rat)
      α + (α * α) / 2400 ≤ (cardSet M B : Rat) / (M : Rat) := by
  let L := Nat.sqrt N
  have hS_le_L : 6000000 * D * D * (Mtarget + 1) ≤ L := le_sqrt_of_sq_le _ N hN
  have hL2_le_N : L * L ≤ N := Nat.sqrt_le N
  have hD2_pos : 1 ≤ D * D := Nat.mul_pos (by omega) (by omega)
  have h6D2_pos : 1 ≤ 6000000 * D * D := by
    have : 6000000 * D * D = 6000000 * (D * D) := Nat.mul_assoc 6000000 D D; omega
  have hL_ge : 6000000 * D * D ≤ L := by
    have h1 : (6000000 * D * D) * 1 ≤ (6000000 * D * D) * (Mtarget + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_one] at h1; exact Nat.le_trans h1 hS_le_L
  have hL_pos_nat : 1 ≤ L := by omega
  have hN_pos_nat : 1 ≤ N := by
    have : 1 ≤ L * L := Nat.mul_pos hL_pos_nat hL_pos_nat; omega
  have hN_ge20D3 : 20 * D * D * D ≤ N := by
    have h2 : (6000000 * D * D) * (6000000 * D * D) ≤ N :=
      Nat.le_trans (Nat.mul_le_mul hL_ge hL_ge) hL2_le_N
    have hD3 : D * D * D ≤ (D * D) * (D * D) := by
      have h1' : D ≤ D * D := Nat.le_mul_of_pos_right D (by omega)
      exact Nat.mul_le_mul_left (D * D) h1'
    have h3 : 20 * D * D * D ≤ (6000000 * D * D) * (6000000 * D * D) := by
      have hass1 : 20 * D * D * D = 20 * (D * D * D) := by grind
      have hass2 : (6000000 * D * D) * (6000000 * D * D) = (6000000 * 6000000) * ((D * D) * (D * D)) := by grind
      rw [hass1, hass2]; exact Nat.mul_le_mul (by decide) hD3
    exact Nat.le_trans h3 h2
  obtain ⟨k, hQ_lo, hQ_hi, hmode⟩ := roth_1953_large_fourier_mode N D hD hN_ge20D3 A hA hdense
  let Q := 2 ^ (k + 2)
  have hQ_ge1_nat : 1 ≤ Q := by dsimp only [Q]; omega
  have hQ_pos : (0 : Rat) < (Q : Rat) := rat_natCast_pos (by omega)
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos (by omega)
  have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
  have hL_pos : (0 : Rat) < (L : Rat) := rat_natCast_pos (by omega)
  let δ : Rat := 1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)
  have hQ5_pos : 0 < (Q : Rat) ^ 5 := rat_pow_pos hQ_pos 5
  have hD6_pos : 0 < (D : Rat) ^ 6 := rat_pow_pos hD_pos 6
  have hden_pos : 0 < 1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6 :=
    rat_mul_pos (rat_mul_pos (by decide) hQ5_pos) hD6_pos
  have hδ_pos : 0 < δ := rat_div_pos (by decide) hden_pos
  obtain ⟨z, hpow, hQone, hstep, hortho⟩ := exists_master_dyadic_root k δ hδ_pos
  obtain ⟨r, hr1, hrQ, hlarge⟩ := hmode δ hδ_pos Rat.le_refl z hpow hQone hortho
  obtain ⟨q, hq1, hqL, hdir⟩ := exists_dirichlet_step Q L r (by omega) (by omega)
  have hLQ : L ≤ Q := by
    have : L ≤ L * L := Nat.le_mul_of_pos_right L hL_pos_nat; dsimp only [Q]; omega
  have hQ_ge1 : (1 : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hQ_ge1_nat
  have hD_ge1 : (1 : Rat) ≤ (D : Rat) := Rat.natCast_le_natCast.mpr hD
  have hδ_half : δ ≤ 1 / 2 := by
    have h1 := rat_one_le_pow hQ_ge1 5
    have h2 := rat_one_le_pow hD_ge1 6
    have hm := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) h1 (by decide : (0 : Rat) ≤ 1) h2
    exact rat_one_div_le_one_div (by decide : (0 : Rat) < 2) (by grind)
  have h8Qδ : 8 * (Q : Rat) * δ ≤ 1 / (L : Rat) := by
    have hLleQ : (L : Rat) ≤ (Q : Rat) := Rat.natCast_le_natCast.mpr hLQ
    apply rat_le_div_of_mul_le hL_pos
    dsimp only [δ]
    have hrew : 8 * (Q : Rat) * (1 / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6)) * (L : Rat)
              = (8 * (Q : Rat) * (L : Rat)) / (1000000 * (Q : Rat) ^ 5 * (D : Rat) ^ 6) := by
      simp only [Rat.div_def]; grind
    rw [hrew]; apply rat_div_le_of_le_mul hden_pos
    have hQL : (Q : Rat) * (L : Rat) ≤ (Q : Rat) * (Q : Rat) := Rat.mul_le_mul_of_nonneg_left hLleQ (by grind)
    have hQ25 : (Q : Rat) * (Q : Rat) ≤ (Q : Rat) ^ 5 := by
      have := rat_pow_mono_exp hQ_ge1 (a := 2) (b := 5) (by decide)
      simpa [Rat.pow_succ, Rat.pow_zero] using this
    have hD6ge1 : (1 : Rat) ≤ (D : Rat) ^ 6 := rat_one_le_pow hD_ge1 6
    have hm := rat_mul_le_mul (Rat.mul_nonneg (by grind) (by grind)) (Rat.le_trans hQL hQ25) (by decide : (0 : Rat) ≤ 1) hD6ge1
    have h8 : 8 * ((Q : Rat) * (L : Rat)) ≤ 1000000 * ((Q : Rat) ^ 5 * (D : Rat) ^ 6) := by
      have hQ5D6_nn : 0 ≤ (Q : Rat) ^ 5 * (D : Rat) ^ 6 := Rat.mul_nonneg (rat_pow_nonneg (by grind) 5) (rat_pow_nonneg (by grind) 6)
      grind
    grind
  have hqr_lip : bnorm (pow z (q * r) - one) ≤ 801 / (L : Rat) :=
    bnorm_pow_qr_sub_one Q L q r hQ_ge1_nat hL_pos_nat hLQ hq1 hqL hrQ hdir z δ (by grind) h8Qδ hδ_half hpow hQone hstep
  let M : Nat := L / (6000000 * D * D)
  have hM_ge_Mt : Mtarget ≤ M := by
    dsimp only [M]
    have h1 : (6000000 * D * D) * Mtarget ≤ L :=
      Nat.le_trans (Nat.mul_le_mul_left (6000000 * D * D) (by omega : Mtarget ≤ Mtarget + 1)) hS_le_L
    exact (Nat.le_div_iff_mul_le h6D2_pos).mpr (by rw [Nat.mul_comm]; exact h1)
  have hM_pos : 1 ≤ M := by omega
  have hM_le_L : M ≤ L := Nat.div_le_self L _
  have hqM_le_N : q * M ≤ N := Nat.le_trans (Nat.mul_le_mul hqL hM_le_L) hL2_le_N
  have hqM_pos : 1 ≤ q * M := Nat.mul_pos (by omega) hM_pos
  let K : Nat := N / (q * M)
  have hK_pos : 1 ≤ K := (Nat.le_div_iff_mul_le hqM_pos).mpr (by omega)
  let N' : Nat := K * (q * M)
  have hN'_le_N : N' ≤ N := by dsimp only [N', K]; rw [Nat.mul_comm]; exact Nat.mul_div_le N (q * M)
  have htail_lt : N - N' < q * M := by
    have hdm := Nat.div_add_mod N (q * M)
    have hml := Nat.mod_lt N hqM_pos
    dsimp only [N', K]; rw [Nat.mul_comm] at hdm; omega
  let α : Rat := (cardSet N A : Rat) / (N : Rat)
  let f : Nat → Rat := fun x => (if A x then 1 else 0) - α
  have hα_nn : 0 ≤ α := rat_div_nonneg (rat_natCast_nonneg _) hN_pos
  have hα_le1 : α ≤ 1 := by
    apply rat_div_le_of_le_mul hN_pos
    have := Rat.natCast_le_natCast.mpr (cardSet_le N A); grind
  have hα_ge : 1 / (D : Rat) ≤ α := by
    apply rat_le_div_of_mul_le hN_pos
    have hrew : 1 / (D : Rat) * (N : Rat) = (N : Rat) / (D : Rat) := by simp only [Rat.div_def]; grind
    rw [hrew]; exact rat_div_le_of_le_mul hD_pos (by grind)
  have hα2_ge : 1 / ((D : Rat) * (D : Rat)) ≤ α * α := by
    have h1 := rat_mul_le_mul (rat_div_nonneg (by decide) hD_pos) hα_ge (rat_div_nonneg (by decide) hD_pos) hα_ge
    have h2 : (1 / (D : Rat)) * (1 / (D : Rat)) = 1 / ((D : Rat) * (D : Rat)) := by
      simp only [Rat.div_def]; rw [rat_mul_inv_mul (by grind) (by grind)]; grind
    rwa [h2] at h1
  have hf_le1 : ∀ x, qabs (f x) ≤ 1 := fun x => by
    dsimp only [f]; cases A x <;> (rw [qabs_le_iff]; constructor <;> grind)
  let S (j b : Nat) : Rat := sumRat M (fun i => f (j * (q * M) + b + i * q))
  let Bthr : Rat := (α * α * (M : Rat)) / 2400
  have hBthr_nn : 0 ≤ Bthr := rat_div_nonneg (Rat.mul_nonneg (rat_sq_nonneg α) (rat_natCast_nonneg M)) (by decide)
  have hex_block : ∃ j b, j < K ∧ b < q ∧ Bthr ≤ S j b := by
    by_cases hex : ∃ j b, j < K ∧ b < q ∧ Bthr ≤ S j b
    · exact hex
    · exfalso
      have hall_le : ∀ j b, j < K → b < q → S j b ≤ Bthr := by
        intro j b hj hb
        by_cases hge : Bthr ≤ S j b
        · exact absurd ⟨j, b, hj, hb, hge⟩ hex
        · grind
      have hsum_f0 : sumRat N f = 0 := by
        dsimp only [f]; rw [sumRat_sub, sumRat_indA_eq_cardSet N A, sumRat_const]
        dsimp only [α]; simp only [Rat.div_def]
        have : (N : Rat) * ((cardSet N A : Rat) * (N : Rat)⁻¹) = (cardSet N A : Rat) * ((N : Rat) * (N : Rat)⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]; grind
      have hsumS_tail : sumRat K (fun j => sumRat q (fun b => S j b)) = - sumRat (N - N') (fun t => f (N' + t)) := by
        have h1 : sumRat N f = sumRat N' f + sumRat (N - N') (fun t => f (N' + t)) := by
          calc sumRat N f = sumRat (N' + (N - N')) f := by congr 1; omega
            _ = sumRat N' f + sumRat (N - N') (fun t => f (N' + t)) := sumRat_split N' (N - N') f
        have h2 : sumRat N' f = sumRat K (fun j => sumRat q (fun b => S j b)) := sumRat_block_decomp K q M f
        rw [h2] at h1; grind
      have htail_f_le : qabs (sumRat K (fun j => sumRat q (fun b => S j b))) ≤ (L : Rat) * (M : Rat) := by
        rw [hsumS_tail, qabs_neg]
        apply Rat.le_trans (qabs_sumRat_le (N - N') _)
        have h1 := sumRat_le (N - N') (fun t => qabs (f (N' + t))) (fun _ => (1 : Rat)) (fun t _ => hf_le1 _)
        rw [sumRat_const] at h1
        have h2 : ((N - N' : Nat) : Rat) ≤ (L : Rat) * (M : Rat) := by
          have hnat : N - N' ≤ L * M := Nat.le_trans (by omega) (Nat.mul_le_mul_right M hqL)
          have := Rat.natCast_le_natCast.mpr hnat; rwa [Rat.natCast_mul] at this
        grind
      have hsum_absS : sumRat K (fun j => sumRat q (fun b => qabs (S j b)))
                     ≤ 2 * (K : Rat) * (q : Rat) * Bthr + (L : Rat) * (M : Rat) := by
        have hpt : ∀ j, j < K → sumRat q (fun b => qabs (S j b))
                              ≤ sumRat q (fun b => 2 * Bthr - S j b) := by
          intro j hj; apply sumRat_le; intro b hb
          have hle := hall_le j b hj hb
          unfold qabs; split <;> grind
        have h1 := sumRat_le K _ _ hpt
        have h2 : sumRat K (fun j => sumRat q (fun b => 2 * Bthr - S j b))
                = (K : Rat) * ((q : Rat) * (2 * Bthr)) - sumRat K (fun j => sumRat q (fun b => S j b)) := by
          simp only [sumRat_sub, sumRat_const]
        rw [h2] at h1
        have hneg := neg_le_qabs (sumRat K (fun j => sumRat q (fun b => S j b)))
        grind
      have hhat_split : qHat N z f r
                      = sumQC N' (fun x => scale (f x) (pow z (r * x)))
                        + sumQC (N - N') (fun t => scale (f (N' + t)) (pow z (r * (N' + t)))) := by
        unfold qHat
        calc sumQC N (fun x => scale (f x) (pow z (r * x)))
          _ = sumQC (N' + (N - N')) (fun x => scale (f x) (pow z (r * x))) := by congr 1; omega
          _ = _ := sumQC_split N' (N - N') _
      have htail_qc : bnorm (sumQC (N - N') (fun t => scale (f (N' + t)) (pow z (r * (N' + t)))))
                    ≤ 2 * (L : Rat) * (M : Rat) := by
        have h1 := bnorm_sumQC_le (N - N') (fun t => scale (f (N' + t)) (pow z (r * (N' + t)))) 2 (by
          intro t ht
          rw [bnorm_scale]
          have hrx : r * (N' + t) ≤ 4 * Q * Q := by
            have h1' : r * (N' + t) ≤ Q * Q := Nat.mul_le_mul (by omega) (by dsimp only [Q]; omega)
            have h2' : 4 * Q * Q = 4 * (Q * Q) := Nat.mul_assoc 4 Q Q; omega
          have hm := rat_mul_le_mul (qabs_nonneg (f (N' + t))) (hf_le1 (N' + t))
                       (bnorm_nonneg (pow z (r * (N' + t)))) (hpow (r * (N' + t)) hrx).1
          exact Rat.le_trans hm (by grind))
        have h2 : ((N - N' : Nat) : Rat) ≤ (L : Rat) * (M : Rat) := by
          have hnat : N - N' ≤ L * M := Nat.le_trans (by omega) (Nat.mul_le_mul_right M hqL)
          have := Rat.natCast_le_natCast.mpr hnat; rwa [Rat.natCast_mul] at this
        grind
      have hmain_qc : bnorm (sumQC N' (fun x => scale (f x) (pow z (r * x))))
                    ≤ 2 * sumRat K (fun j => sumRat q (fun b => qabs (S j b)))
                      + 3204 * (N : Rat) * (M : Rat) / (L : Rat) := by
        dsimp only [N']
        rw [sumQC_block_decomp]
        apply Rat.le_trans (bnorm_sumQC_le_sumRat K _)
        have h1 : sumRat K (fun j => bnorm (sumQC q (fun b => sumQC M (fun i => scale (f (j * (q * M) + b + i * q)) (pow z (r * (j * (q * M) + b + i * q)))))))
                ≤ sumRat K (fun j => sumRat q (fun b => 2 * qabs (S j b) + 3204 * (M : Rat) * (M : Rat) / (L : Rat))) := by
          apply sumRat_le; intro j hj
          apply Rat.le_trans (bnorm_sumQC_le_sumRat q _)
          apply sumRat_le; intro b hb
          have ha_lt_N : j * (q * M) + b < N := by
            have h1' : j * (q * M) + q * M ≤ K * (q * M) := by
              have : (j + 1) * (q * M) ≤ K * (q * M) := Nat.mul_le_mul_right (q * M) (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; exact this
            have h2' : b < q * M := by have := Nat.le_mul_of_pos_right q hM_pos; omega
            omega
          exact roth_block_fourier_bound N Q L q M r (j * (q * M) + b) hL_pos ha_lt_N
                  (by dsimp only [Q]; omega) hrQ hqM_le_N z (fun t ht => (hpow t ht).1) hqr_lip f hf_le1
        have h2 : sumRat K (fun j => sumRat q (fun b => 2 * qabs (S j b) + 3204 * (M : Rat) * (M : Rat) / (L : Rat)))
                = 2 * sumRat K (fun j => sumRat q (fun b => qabs (S j b)))
                  + ((K : Rat) * (q : Rat) * (M : Rat)) * (3204 * (M : Rat) / (L : Rat)) := by
          simp only [sumRat_add, sumRat_mul_left, sumRat_const]; simp only [Rat.div_def]; grind
        rw [h2] at h1
        have hKqM_le_N : (K : Rat) * (q : Rat) * (M : Rat) ≤ (N : Rat) := by
          have := Rat.natCast_le_natCast.mpr hN'_le_N
          dsimp only [N'] at this; simp only [Rat.natCast_mul] at this; grind
        have hfac_nn : 0 ≤ 3204 * (M : Rat) / (L : Rat) :=
          rat_div_nonneg (by have := rat_natCast_nonneg M; grind) hL_pos
        have hm := Rat.mul_le_mul_of_nonneg_right hKqM_le_N hfac_nn
        have hrew : (N : Rat) * (3204 * (M : Rat) / (L : Rat)) = 3204 * (N : Rat) * (M : Rat) / (L : Rat) := by
          simp only [Rat.div_def]; grind
        grind
      have hhat_le : bnorm (qHat N z f r)
                   ≤ 4 * (K : Rat) * (q : Rat) * Bthr + 4 * (L : Rat) * (M : Rat) + 3204 * (N : Rat) * (M : Rat) / (L : Rat) := by
        rw [hhat_split]
        have h1 := bnorm_add_le (sumQC N' (fun x => scale (f x) (pow z (r * x))))
                     (sumQC (N - N') (fun t => scale (f (N' + t)) (pow z (r * (N' + t)))))
        grind
      have hKqM_le_N : (K : Rat) * (q : Rat) * (M : Rat) ≤ (N : Rat) := by
        have := Rat.natCast_le_natCast.mpr hN'_le_N
        dsimp only [N'] at this; simp only [Rat.natCast_mul] at this; grind
      have hT1 : 4 * (K : Rat) * (q : Rat) * Bthr ≤ α * α * (N : Rat) / 600 := by
        dsimp only [Bthr]
        have hrew : 4 * (K : Rat) * (q : Rat) * (α * α * (M : Rat) / 2400)
                  = ((K : Rat) * (q : Rat) * (M : Rat)) * (α * α / 600) := by simp only [Rat.div_def]; grind
        have hrew2 : α * α * (N : Rat) / 600 = (N : Rat) * (α * α / 600) := by simp only [Rat.div_def]; grind
        rw [hrew, hrew2]
        exact Rat.mul_le_mul_of_nonneg_right hKqM_le_N (rat_div_nonneg (rat_sq_nonneg α) (by decide))
      have hM_div_L : (M : Rat) / (L : Rat) ≤ α * α / 6000000 := by
        have hnat : M * (6000000 * D * D) ≤ L := by
          dsimp only [M]; rw [Nat.mul_comm]; exact Nat.mul_div_le L (6000000 * D * D)
        have hrat : (M : Rat) * (6000000 * ((D : Rat) * (D : Rat))) ≤ (L : Rat) := by
          have := Rat.natCast_le_natCast.mpr hnat; simp only [Rat.natCast_mul] at this
          have h6m : ((6000000 : Nat) : Rat) = 6000000 := rfl
          rw [h6m] at this; grind
        have hD2_pos_rat : 0 < (D : Rat) * (D : Rat) := rat_mul_pos hD_pos hD_pos
        have h1 : (M : Rat) ≤ (L : Rat) * (1 / (6000000 * ((D : Rat) * (D : Rat)))) := by
          have hrew : (L : Rat) * (1 / (6000000 * ((D : Rat) * (D : Rat)))) = (L : Rat) / (6000000 * ((D : Rat) * (D : Rat))) := by
            simp only [Rat.div_def]; grind
          rw [hrew]; exact rat_le_div_of_mul_le (rat_mul_pos (by decide) hD2_pos_rat) hrat
        have h2 : (M : Rat) / (L : Rat) ≤ 1 / (6000000 * ((D : Rat) * (D : Rat))) :=
          rat_div_le_of_le_mul hL_pos (by grind)
        have h3 : 1 / (6000000 * ((D : Rat) * (D : Rat))) = (1 / ((D : Rat) * (D : Rat))) / 6000000 := by
          simp only [Rat.div_def]; rw [rat_mul_inv_mul (by decide) (by grind)]; grind
        rw [h3] at h2
        have hinv6m : (0 : Rat) ≤ (6000000 : Rat)⁻¹ := by have := rat_inv_pos (by decide : (0 : Rat) < 6000000); grind
        have h4 : (1 / ((D : Rat) * (D : Rat))) / 6000000 ≤ α * α / 6000000 := by
          simp only [Rat.div_def]; exact Rat.mul_le_mul_of_nonneg_right hα2_ge hinv6m
        exact Rat.le_trans h2 h4
      have hT2 : 4 * (L : Rat) * (M : Rat) ≤ 4 * (α * α * (N : Rat) / 6000000) := by
        have hL2_rat : (L : Rat) * (L : Rat) ≤ (N : Rat) := by
          have := Rat.natCast_le_natCast.mpr hL2_le_N; rwa [Rat.natCast_mul] at this
        have hM_le : (M : Rat) ≤ (L : Rat) * (α * α / 6000000) := by
          have := Rat.mul_le_mul_of_nonneg_left hM_div_L (by grind : 0 ≤ (L : Rat))
          have hrew : (L : Rat) * ((M : Rat) / (L : Rat)) = (M : Rat) := by
            simp only [Rat.div_def]; have : (L : Rat) * ((M : Rat) * (L : Rat)⁻¹) = (M : Rat) * ((L : Rat) * (L : Rat)⁻¹) := by grind
            rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
          rwa [hrew] at this
        have hLM : (L : Rat) * (M : Rat) ≤ ((L : Rat) * (L : Rat)) * (α * α / 6000000) := by
          have := Rat.mul_le_mul_of_nonneg_left hM_le (by grind : 0 ≤ (L : Rat)); grind
        have hNmul := Rat.mul_le_mul_of_nonneg_right hL2_rat (rat_div_nonneg (rat_sq_nonneg α) (by decide : (0 : Rat) < 6000000))
        have htot := Rat.le_trans hLM hNmul
        simp only [Rat.div_def] at htot ⊢; grind
      have hT3 : 3204 * (N : Rat) * (M : Rat) / (L : Rat) ≤ 3204 * (α * α * (N : Rat) / 6000000) := by
        have hm := Rat.mul_le_mul_of_nonneg_left hM_div_L (by grind : 0 ≤ 3204 * (N : Rat))
        simp only [Rat.div_def] at hm ⊢; grind
      have hα2N_pos : 0 < α * α * (N : Rat) := by
        have hα_pos : 0 < α := by have := rat_div_pos (by decide : (0 : Rat) < 1) hD_pos; grind
        exact rat_mul_pos (rat_mul_pos hα_pos hα_pos) hN_pos
      grind
  obtain ⟨j, b, hj, hb, hS_ge⟩ := hex_block
  let a := j * (q * M) + b
  let B : Nat → Bool := fun i => A (a + i * q)
  have hfit : ∀ i, i < M → a + i * q < N := by
    intro i hi
    have h1 : j * (q * M) + q * M ≤ N' := by
      have : (j + 1) * (q * M) ≤ K * (q * M) := Nat.mul_le_mul_right (q * M) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    have h2 : b + i * q < q * M := by
      have h3 : (i + 1) * q ≤ M * q := Nat.mul_le_mul_right q (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h3
      have hqM_comm : q * M = M * q := Nat.mul_comm q M
      omega
    have hsum_eq : a + i * q = j * (q * M) + (b + i * q) := by dsimp only [a]; omega
    omega
  refine ⟨M, B, hM_ge_Mt, is3APFreeInt_pullback N M a q A (by omega) hfit hA, ?_⟩
  have hS_eq : S j b = (cardSet M B : Rat) - (M : Rat) * α := by
    dsimp only [S, f, B, a]
    rw [sumRat_sub, sumRat_const, sumRat_indA_eq_cardSet M (fun i => A (j * (q * M) + b + i * q))]
  rw [hS_eq] at hS_ge
  have hM_pos_rat : (0 : Rat) < (M : Rat) := rat_natCast_pos (by omega)
  apply rat_le_div_of_mul_le hM_pos_rat
  dsimp only [Bthr] at hS_ge
  simp only [Rat.div_def] at hS_ge ⊢; grind

/-- **UNCONDITIONAL ROTH'S THEOREM (1953) OVER THE INTEGERS `ℤ` (ZERO MATHLIB):**
    For EVERY `D ≥ 1`, there exists an explicit threshold `N0 ≥ 1` such that EVERY
    3-AP-free subset `A ⊆ [0, N)` with `N ≥ N0` has density `< 1 / D` (`D * |A| < N`). -/
theorem roth_1953_integers_effective (D : Nat) (hD : 1 ≤ D) :
    ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → ∀ A : Nat → Bool,
      Is3APFreeInt N A → D * cardSet N A < N := by
  have hD_pos : (0 : Rat) < (D : Rat) := rat_natCast_pos (by omega)
  have hD2_pos : 0 < (D : Rat) * (D : Rat) := rat_mul_pos hD_pos hD_pos
  have hden_pos : (0 : Rat) < 2400 * (D : Rat) * (D : Rat) := by
    have := rat_mul_pos (by decide : (0 : Rat) < 2400) hD2_pos; grind
  have hind : ∀ m : Nat, ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → ∀ A : Nat → Bool,
      Is3APFreeInt N A →
      ((cardSet N A : Rat) / (N : Rat) ≤ 1 - (m : Rat) / (2400 * (D : Rat) * (D : Rat))
        ∨ D * cardSet N A < N) := by
    intro m
    induction m with
    | zero =>
      refine ⟨1, Nat.le_refl 1, fun N hN A _ => Or.inl ?_⟩
      have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
      have hle : (cardSet N A : Rat) / (N : Rat) ≤ 1 := by
        apply rat_div_le_of_le_mul hN_pos
        have := Rat.natCast_le_natCast.mpr (cardSet_le N A); grind
      have h0 : ((0 : Nat) : Rat) / (2400 * (D : Rat) * (D : Rat)) = 0 := by simp [Rat.div_def]
      rw [h0]; grind
    | succ k ih =>
      obtain ⟨Nm, hNm1, hNm⟩ := ih
      let S := 6000000 * D * D * (Nm + 1)
      refine ⟨S * S + 1, by omega, fun N hN A hA => ?_⟩
      by_cases hlt : D * cardSet N A < N
      · exact Or.inr hlt
      · left
        have hdense : (N : Rat) ≤ (D : Rat) * (cardSet N A : Rat) := by
          have := Rat.natCast_le_natCast.mpr (show N ≤ D * cardSet N A by omega)
          rwa [Rat.natCast_mul] at this
        have hN_ge_sq : (6000000 * D * D * (Nm + 1)) * (6000000 * D * D * (Nm + 1)) ≤ N := by
          dsimp only [S] at hN; omega
        obtain ⟨M, B, hM_ge, hB_3ap, hB_inc⟩ :=
          roth_1953_density_increment N D Nm hD hNm1 hN_ge_sq A hA hdense
        have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
        have hM_pos : (0 : Rat) < (M : Rat) := rat_natCast_pos (by omega)
        let α : Rat := (cardSet N A : Rat) / (N : Rat)
        have hα_ge : 1 / (D : Rat) ≤ α := by
          apply rat_le_div_of_mul_le hN_pos
          have h1 : (1 / (D : Rat)) * (N : Rat) = (N : Rat) / (D : Rat) := by simp only [Rat.div_def]; grind
          rw [h1]; exact rat_div_le_of_le_mul hD_pos (by grind)
        have hα2_ge : 1 / ((D : Rat) * (D : Rat)) ≤ α * α := by
          have h1 := rat_mul_le_mul (rat_div_nonneg (by decide) hD_pos) hα_ge (rat_div_nonneg (by decide) hD_pos) hα_ge
          have h2 : (1 / (D : Rat)) * (1 / (D : Rat)) = 1 / ((D : Rat) * (D : Rat)) := by
            simp only [Rat.div_def]; rw [rat_mul_inv_mul (by grind) (by grind)]; grind
          rwa [h2] at h1
        have hB_ge_invD : 1 / (D : Rat) ≤ (cardSet M B : Rat) / (M : Rat) := by
          have hα2_nn : 0 ≤ (α * α) / 2400 := rat_div_nonneg (rat_sq_nonneg α) (by decide)
          exact Rat.le_trans hα_ge (Rat.le_trans (by grind) hB_inc)
        have hB_not_lt : ¬(D * cardSet M B < M) := by
          intro hbad
          have hrat : (D : Rat) * (cardSet M B : Rat) < (M : Rat) := by
            have := Rat.natCast_lt_natCast.mpr hbad; rwa [Rat.natCast_mul] at this
          have hDM_nn : 0 ≤ (D : Rat) * (M : Rat) := Rat.mul_nonneg (by grind) (by grind)
          have hmul := Rat.mul_le_mul_of_nonneg_left hB_ge_invD hDM_nn
          have hlhs : (D : Rat) * (M : Rat) * (1 / (D : Rat)) = (M : Rat) := by
            simp only [Rat.div_def]
            have : (D : Rat) * (M : Rat) * (1 * (D : Rat)⁻¹) = (M : Rat) * ((D : Rat) * (D : Rat)⁻¹) := by grind
            rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
          have hrhs : (D : Rat) * (M : Rat) * ((cardSet M B : Rat) / (M : Rat)) = (D : Rat) * (cardSet M B : Rat) := by
            simp only [Rat.div_def]
            have : (D : Rat) * (M : Rat) * ((cardSet M B : Rat) * (M : Rat)⁻¹) = (D : Rat) * (cardSet M B : Rat) * ((M : Rat) * (M : Rat)⁻¹) := by grind
            rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
          rw [hlhs, hrhs] at hmul; grind
        rcases hNm M hM_ge B hB_3ap with hB_le | hB_bad
        · have hstep_ge : 1 / (2400 * (D : Rat) * (D : Rat)) ≤ (α * α) / 2400 := by
            have hrew : 1 / (2400 * (D : Rat) * (D : Rat)) = (1 / ((D : Rat) * (D : Rat))) / 2400 := by
              simp only [Rat.div_def]
              have : 2400 * (D : Rat) * (D : Rat) = 2400 * ((D : Rat) * (D : Rat)) := by grind
              rw [this, rat_mul_inv_mul (by decide) (by grind)]; grind
            have hinv2400 : (0 : Rat) ≤ (2400 : Rat)⁻¹ := by have := rat_inv_pos (by decide : (0 : Rat) < 2400); grind
            rw [hrew]; simp only [Rat.div_def]
            exact Rat.mul_le_mul_of_nonneg_right hα2_ge hinv2400
          have hkc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
          rw [hkc]; simp only [Rat.div_def] at hB_le hstep_ge ⊢
          grind
        · exact absurd hB_bad hB_not_lt
  obtain ⟨N0, hN0_pos, hN0⟩ := hind (2400 * D * D)
  refine ⟨N0, hN0_pos, fun N hN A hA => ?_⟩
  rcases hN0 N hN A hA with hle0 | hlt
  · have hm_eq : ((2400 * D * D : Nat) : Rat) = 2400 * (D : Rat) * (D : Rat) := by
      simp only [Rat.natCast_mul]; rfl
    rw [hm_eq] at hle0
    have h1 : (2400 * (D : Rat) * (D : Rat)) / (2400 * (D : Rat) * (D : Rat)) = 1 := by
      rw [Rat.div_def, Rat.mul_inv_cancel _ (by grind)]
    rw [h1] at hle0
    have hN_pos : (0 : Rat) < (N : Rat) := rat_natCast_pos (by omega)
    have hc_le0 : (cardSet N A : Rat) ≤ 0 := by
      have hm := Rat.mul_le_mul_of_nonneg_right (by grind : (cardSet N A : Rat) / (N : Rat) ≤ 0) (by grind : 0 ≤ (N : Rat))
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one] at hm; grind
    have hc0 : cardSet N A = 0 := by
      by_cases h0 : cardSet N A = 0
      · exact h0
      · have := rat_natCast_pos (show 0 < cardSet N A by omega); grind
    rw [hc0]; omega
  · exact hlt

/-! ### Part B — Kelley–Meka (2023) Physical-Space Spectral Positivity & Sifting Core -/

/-- Cyclic correlation `(f ⋆ g)(x) = ∑_{y=0}^{N-1} f(y) * g((y + x) % N)`. -/
def corrMod (N : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  sumFin N (fun y => f y * g ((y + x) % N))

/-- Cyclic autocorrelation `(f ∘ f)(x) = ∑_{y=0}^{N-1} f(y) * f((y + x) % N)`. -/
def autocorrMod (N : Nat) (f : Nat → Int) (x : Nat) : Int :=
  corrMod N f f x

/-- Reversed function on `ℤ/Nℤ`: `(revMod N g)(y) = g((N - y % N) % N)`. -/
def revMod (N : Nat) (g : Nat → Int) (y : Nat) : Int :=
  g ((N - y % N) % N)

/-- Cyclic convolution `(f * g)(x) = ∑_{y=0}^{N-1} f(y) * g((x + N - y % N) % N)`. -/
def convMod (N : Nat) (f g : Nat → Int) (x : Nat) : Int :=
  sumFin N (fun y => f y * g ((x + N - y % N) % N))

/-- `k`-shift fiber product `∏_{i=0}^{k-1} f(y + d_i) * f(y)` indexed by `d < N^k` in base `N`. -/
def fiberProd (N : Nat) (f : Nat → Int) : Nat → Nat → Nat → Int
  | 0, _, y => f (y % N)
  | k + 1, d, y => fiberProd N f k (d / N) y * f ((y + d % N) % N)

theorem sumFin_mul_base (M N : Nat) (F : Nat → Int) :
    sumFin (M * N) F = sumFin M (fun q => sumFin N (fun r => F (q * N + r))) := by
  induction M with
  | zero => simp [sumFin]
  | succ m ih =>
    have hsplit : ∀ a b, sumFin (a + b) F = sumFin a F + sumFin b (fun t => F (a + t)) := by
      intro a b; induction b with | zero => simp [sumFin] | succ d ihd => rw [Nat.add_succ, sumFin, sumFin, ihd]; omega
    rw [Nat.add_mul, Nat.one_mul, hsplit, ih, sumFin]

/-- **Pointwise `p`-th Power Correlation Expansion (ALL `N ≥ 1`, `k : Nat`):**
    `(corrMod N f g x)^(k + 1) = ∑_{d < N^k} ∑_{y < N} fiberProd N f k d y * fiberProd N g k d ((y + x) % N)`. -/
theorem corrMod_pow_expansion (N : Nat) (hN : 0 < N) (f g : Nat → Int) (x : Nat) :
    ∀ k : Nat,
      (corrMod N f g x) ^ (k + 1)
      = sumFin (N ^ k) (fun d => sumFin N (fun y => fiberProd N f k d y * fiberProd N g k d ((y + x) % N))) := by
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.zero_add, Int.pow_one, sumFin, Int.zero_add]
    unfold corrMod fiberProd
    apply sumFin_congr; intro y hy
    rw [Nat.mod_eq_of_lt hy, Nat.mod_mod]
  | succ m ih =>
    rw [Nat.pow_succ, sumFin_mul_base (N ^ m) N]
    have hinner : ∀ q, q < N ^ m →
        sumFin N (fun r => sumFin N (fun y =>
          fiberProd N f (m + 1) (q * N + r) y * fiberProd N g (m + 1) (q * N + r) ((y + x) % N)))
        = sumFin N (fun y => fiberProd N f m q y * fiberProd N g m q ((y + x) % N)) * corrMod N f g x := by
      intro q _
      rw [sumFin_swap, ← sumFin_mul_right]
      apply sumFin_congr; intro y _
      have hdiv_mod : ∀ r, r < N → (q * N + r) / N = q ∧ (q * N + r) % N = r := fun r hr =>
        ⟨by rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hr, Nat.add_zero],
         by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
      have hpt : sumFin N (fun r => fiberProd N f (m + 1) (q * N + r) y * fiberProd N g (m + 1) (q * N + r) ((y + x) % N))
               = (fiberProd N f m q y * fiberProd N g m q ((y + x) % N))
                 * sumFin N (fun r => f ((r + y) % N) * g (((r + y) % N + x) % N)) := by
        rw [← sumFin_mul_left]
        apply sumFin_congr; intro r hr
        obtain ⟨hd, hm⟩ := hdiv_mod r hr
        simp only [fiberProd]
        rw [hd, hm]
        have hmod_eq : ((y + x) % N + r) % N = ((r + y) % N + x) % N := by
          calc ((y + x) % N + r) % N
              = ((y + x) % N + r % N) % N := by rw [Nat.add_mod ((y + x) % N) r N, Nat.mod_mod]
            _ = (y + x + r) % N := (Nat.add_mod (y + x) r N).symm
            _ = (r + y + x) % N := by congr 1; omega
            _ = ((r + y) % N + x % N) % N := Nat.add_mod (r + y) x N
            _ = ((r + y) % N + x) % N := by rw [← Nat.mod_mod (r + y) N, ← Nat.add_mod ((r + y) % N) x N, Nat.mod_mod]
        rw [hmod_eq, Nat.add_comm y r]
        calc fiberProd N f m q y * f ((r + y) % N) * (fiberProd N g m q ((y + x) % N) * g (((r + y) % N + x) % N))
            = fiberProd N f m q y * (f ((r + y) % N) * fiberProd N g m q ((y + x) % N)) * g (((r + y) % N + x) % N) := by
                rw [Int.mul_assoc, Int.mul_assoc, ← Int.mul_assoc (f _)]
          _ = fiberProd N f m q y * (fiberProd N g m q ((y + x) % N) * f ((r + y) % N)) * g (((r + y) % N + x) % N) := by
                rw [Int.mul_comm (f _)]
          _ = fiberProd N f m q y * fiberProd N g m q ((y + x) % N) * (f ((r + y) % N) * g (((r + y) % N + x) % N)) := by
                rw [← Int.mul_assoc, Int.mul_assoc]
      rw [hpt, sumFin_shift_mod N y hN (fun u => f u * g ((u + x) % N))]; rfl
    rw [sumFin_congr (N ^ m) _ _ hinner, sumFin_mul_right, ← ih]
    rw [Int.pow_succ]

/-- **MASTER KELLEY–MEKA DIFFERENCE-FIBER BILINEAR IDENTITY (ALL `N ≥ 1`, ALL `p ≥ 1`):**
    `∑_{x<N} (corrMod N f g x)^p = ∑_{d < N^(p-1)} (∑_{y<N} fiberProd N f (p-1) d y) * (∑_{z<N} fiberProd N g (p-1) d z)`. -/
theorem kelley_meka_corr_fiber_identity (N p : Nat) (hN : 0 < N) (hp : 1 ≤ p) (f g : Nat → Int) :
    sumFin N (fun x => (corrMod N f g x) ^ p)
    = sumFin (N ^ (p - 1)) (fun d =>
        sumFin N (fun y => fiberProd N f (p - 1) d y) * sumFin N (fun z => fiberProd N g (p - 1) d z)) := by
  have hp_eq : p = (p - 1) + 1 := by omega
  have hrew : sumFin N (fun x => (corrMod N f g x) ^ p)
            = sumFin N (fun x => (corrMod N f g x) ^ ((p - 1) + 1)) := by
    apply sumFin_congr; intro x _; rw [← hp_eq]
  rw [hrew, sumFin_congr N _ _ (fun x _ => corrMod_pow_expansion N hN f g x (p - 1))]
  rw [sumFin_swap]
  apply sumFin_congr; intro d _
  rw [sumFin_swap]
  have hinner : ∀ y, y < N →
      sumFin N (fun x => fiberProd N f (p - 1) d y * fiberProd N g (p - 1) d ((y + x) % N))
      = fiberProd N f (p - 1) d y * sumFin N (fun z => fiberProd N g (p - 1) d z) := by
    intro y _
    rw [sumFin_mul_left]
    have hcomm : sumFin N (fun x => fiberProd N g (p - 1) d ((y + x) % N))
               = sumFin N (fun x => fiberProd N g (p - 1) d ((x + y) % N)) :=
      sumFin_congr N _ _ (fun x _ => by rw [Nat.add_comm])
    rw [hcomm, sumFin_shift_mod N y hN (fun z => fiberProd N g (p - 1) d z)]
  rw [sumFin_congr N _ _ hinner, sumFin_mul_right]

/-- **KELLEY–MEKA (2023) SPECTRAL POSITIVITY FOR ALL `p ≥ 1` (EVEN OR ODD!):**
    For EVERY `N ≥ 1`, EVERY `p ≥ 1`, and EVERY integer-valued `f : ℤ/Nℤ → ℤ`,
    `∑_{x<N} (autocorrMod N f x)^p = ∑_{d < N^(p-1)} (∑_{y<N} fiberProd N f (p-1) d y)^2 ≥ 0`! -/
theorem kelley_meka_spectral_positivity_all_p (N p : Nat) (hN : 0 < N) (hp : 1 ≤ p) (f : Nat → Int) :
    sumFin N (fun x => (autocorrMod N f x) ^ p)
    = sumFin (N ^ (p - 1)) (fun d => (sumFin N (fun y => fiberProd N f (p - 1) d y)) ^ 2)
    ∧ 0 ≤ sumFin N (fun x => (autocorrMod N f x) ^ p) := by
  have hid := kelley_meka_corr_fiber_identity N p hN hp f f
  have hsq : sumFin (N ^ (p - 1)) (fun d =>
      sumFin N (fun y => fiberProd N f (p - 1) d y) * sumFin N (fun z => fiberProd N f (p - 1) d z))
    = sumFin (N ^ (p - 1)) (fun d => (sumFin N (fun y => fiberProd N f (p - 1) d y)) ^ 2) :=
    sumFin_congr _ _ _ (fun d _ => by simp only [Int.pow_succ, Int.pow_zero]; grind)
  refine ⟨by unfold autocorrMod; rw [hid, hsq], ?_⟩
  unfold autocorrMod; rw [hid, hsq]
  apply sumFin_nonneg; intro d _
  rw [Int.pow_succ, Int.pow_one]
  exact int_mul_self_nonneg _

theorem mod_neg_sub_eq (N x y : Nat) (hx : x < N) (hy : y < N) :
    ((N - x) % N + N - y) % N = (N - (y + x) % N) % N := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt hy]
  · rw [Nat.mod_eq_of_lt (show N - x < N by omega)]
    by_cases hsum : y + x < N
    · rw [Nat.mod_eq_of_lt hsum]
      calc (N - x + N - y) % N = (N + (N - (y + x))) % N := by congr 1; omega
        _ = (N - (y + x)) % N := Nat.add_mod_left N _
    · have hsub : (y + x) % N = y + x - N := by
        calc (y + x) % N = (N + (y + x - N)) % N := by congr 1; omega
          _ = (y + x - N) % N := Nat.add_mod_left N _
          _ = y + x - N := Nat.mod_eq_of_lt (by omega)
      rw [hsub]; congr 1; omega

theorem mod_neg_add_eq (N x y : Nat) (hx : x < N) (hy : y < N) :
    (N - (y + x) % N) % N = ((N - y) % N + (N - x) % N) % N := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [Nat.add_zero, Nat.mod_eq_of_lt hy, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
  · by_cases hy0 : y = 0
    · subst hy0
      rw [Nat.zero_add, Nat.mod_eq_of_lt hx, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
    · rw [Nat.mod_eq_of_lt (show N - y < N by omega), Nat.mod_eq_of_lt (show N - x < N by omega)]
      by_cases hsum : y + x < N
      · rw [Nat.mod_eq_of_lt hsum]
        calc (N - (y + x)) % N = (N + (N - (y + x))) % N := (Nat.add_mod_left N _).symm
          _ = ((N - y) + (N - x)) % N := by congr 1; omega
      · have hsub : (y + x) % N = y + x - N := by
          calc (y + x) % N = (N + (y + x - N)) % N := by congr 1; omega
            _ = (y + x - N) % N := Nat.add_mod_left N _
            _ = y + x - N := Nat.mod_eq_of_lt (by omega)
        rw [hsub]; congr 1; omega

/-- **KELLEY–MEKA (2023) CONVOLUTION CAUCHY–SCHWARZ FOR ALL `p ≥ 1`:**
    `(∑_{x<N} (convMod N f g x)^p)^2 ≤ (∑_{x<N} (autocorrMod N f x)^p) * (∑_{x<N} (autocorrMod N g x)^p)`. -/
theorem kelley_meka_conv_cauchy_schwarz_all_p (N p : Nat) (hN : 0 < N) (hp : 1 ≤ p) (f g : Nat → Int) :
    (sumFin N (fun x => (convMod N f g x) ^ p)) ^ 2
    ≤ sumFin N (fun x => (autocorrMod N f x) ^ p) * sumFin N (fun x => (autocorrMod N g x) ^ p) := by
  have hconv_corr : ∀ x, x < N → convMod N f g ((N - x % N) % N) = corrMod N f (revMod N g) x := by
    intro x hx; unfold convMod corrMod revMod
    apply sumFin_congr; intro y hy
    congr 1; congr 1
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_mod]
    exact mod_neg_sub_eq N x y hx hy
  have hsum_conv : sumFin N (fun x => (convMod N f g x) ^ p)
                 = sumFin N (fun x => (corrMod N f (revMod N g) x) ^ p) := by
    rw [← sumFin_neg_mod N hN (fun x => (convMod N f g x) ^ p)]
    exact sumFin_congr N _ _ (fun x hx => by rw [hconv_corr x hx])
  have hrev_auto : sumFin N (fun x => (autocorrMod N (revMod N g) x) ^ p)
                 = sumFin N (fun x => (autocorrMod N g x) ^ p) := by
    have hpt : ∀ x, x < N → autocorrMod N (revMod N g) x = autocorrMod N g ((N - x % N) % N) := by
      intro x hx; unfold autocorrMod corrMod revMod
      rw [← sumFin_neg_mod N hN (fun y => g y * g ((y + (N - x % N) % N) % N))]
      apply sumFin_congr; intro y hy
      congr 1; congr 1
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_mod]
      exact mod_neg_add_eq N x y hx hy
    rw [sumFin_congr N _ (fun x => (autocorrMod N g ((N - x % N) % N)) ^ p) (fun x hx => by rw [hpt x hx]),
        sumFin_neg_mod N hN (fun x => (autocorrMod N g x) ^ p)]
  rw [hsum_conv, kelley_meka_corr_fiber_identity N p hN hp f (revMod N g)]
  rw [← hrev_auto, (kelley_meka_spectral_positivity_all_p N p hN hp f).1,
      (kelley_meka_spectral_positivity_all_p N p hN hp (revMod N g)).1]
  have hcs := sumFin_cauchy_schwarz (N ^ (p - 1))
    (fun d => sumFin N (fun y => fiberProd N f (p - 1) d y))
    (fun d => sumFin N (fun z => fiberProd N (revMod N g) (p - 1) d z))
  have hrew : ∀ (A : Int), A ^ 2 = A * A := fun A => by simp only [Int.pow_succ, Int.pow_zero]; grind
  rw [sumFin_congr _ _ _ (fun d _ => hrew _), sumFin_congr _ _ _ (fun d _ => hrew _)]
  exact hcs

/-- **KELLEY–MEKA (2023) PROPOSITION 2.5 — EXACT `p`-TH MOMENT CONVOLUTION DOMINATION:**
    For EVERY `N ≥ 1`, EVERY `p ≥ 1`, and EVERY `f : ℤ/Nℤ → ℤ`:
    `-(∑_x (f ∘ f)(x)^p) ≤ ∑_x (f * f)(x)^p ≤ ∑_x (f ∘ f)(x)^p`! -/
theorem kelley_meka_conv_le_autocorr_all_p (N p : Nat) (hN : 0 < N) (hp : 1 ≤ p) (f : Nat → Int) :
    -(sumFin N (fun x => (autocorrMod N f x) ^ p)) ≤ sumFin N (fun x => (convMod N f f x) ^ p) ∧
    sumFin N (fun x => (convMod N f f x) ^ p) ≤ sumFin N (fun x => (autocorrMod N f x) ^ p) := by
  have hcs := kelley_meka_conv_cauchy_schwarz_all_p N p hN hp f f
  have hnn := (kelley_meka_spectral_positivity_all_p N p hN hp f).2
  let c := sumFin N (fun x => (convMod N f f x) ^ p)
  let a := sumFin N (fun x => (autocorrMod N f x) ^ p)
  have hsq : c * c ≤ a * a := by
    change (sumFin N (fun x => (convMod N f f x) ^ p)) ^ 2 ≤ a * a at hcs
    simp only [Int.pow_succ, Int.pow_zero] at hcs; grind
  have hlo : -a ≤ c := by
    by_cases h : -a ≤ c
    · exact h
    · exfalso
      have h1 : 0 < (-c) - a := by omega
      have h2 : 0 < (-c) + a := by omega
      have h3 : 0 < ((-c) - a) * ((-c) + a) := Int.mul_pos h1 h2
      have h4 : ((-c) - a) * ((-c) + a) = c * c - a * a := by grind
      omega
  have hhi : c ≤ a := by
    by_cases h : c ≤ a
    · exact h
    · exfalso
      have h1 : 0 < c - a := by omega
      have h2 : 0 < c + a := by omega
      have h3 : 0 < (c - a) * (c + a) := Int.mul_pos h1 h2
      have h4 : (c - a) * (c + a) = c * c - a * a := by grind
      omega
  exact ⟨hlo, hhi⟩

/-- **KELLEY–MEKA (2023) DEPENDENT-RANDOM-CHOICE SIFTING LEMMA (ALL `N ≥ 1`, `p ≥ 1`):**
    If `A ⊆ ℤ/Nℤ` has `p`-th autocorrelation moment `∑_{x<N} (1_A ∘ 1_A)(x)^p ≥ γ * N^(p-1)`,
    then there exists an explicit `(p-1)`-shift tuple `d < N^(p-1)` whose common intersection
    fiber `S(d) = |A ∩ ⋂_{i=0}^{p-2} (A - d_i)|` satisfies `S(d)^2 ≥ γ`! -/
theorem kelley_meka_sifting_dense_fiber (N p : Nat) (hN : 0 < N) (hp : 1 ≤ p) (A : Nat → Bool) (γ : Int)
    (hhigh : γ * ((N ^ (p - 1) : Nat) : Int) ≤ sumFin N (fun x => (autocorrMod N (fun y => if A y then 1 else 0) x) ^ p)) :
    ∃ d : Nat, d < N ^ (p - 1) ∧
      γ ≤ (sumFin N (fun y => fiberProd N (fun u => if A u then 1 else 0) (p - 1) d y)) ^ 2 := by
  rw [(kelley_meka_spectral_positivity_all_p N p hN hp (fun y => if A y then 1 else 0)).1] at hhigh
  have hM_pos : 0 < N ^ (p - 1) := Nat.pow_pos hN
  by_cases hex : ∃ d, d < N ^ (p - 1) ∧ γ ≤ (sumFin N (fun y => fiberProd N (fun u => if A u then 1 else 0) (p - 1) d y)) ^ 2
  · exact hex
  · exfalso
    have hlt : ∀ d, d < N ^ (p - 1) →
        (sumFin N (fun y => fiberProd N (fun u => if A u then 1 else 0) (p - 1) d y)) ^ 2 ≤ γ - 1 := by
      intro d hd
      by_cases hge : γ ≤ (sumFin N (fun y => fiberProd N (fun u => if A u then 1 else 0) (p - 1) d y)) ^ 2
      · exact absurd ⟨d, hd, hge⟩ hex
      · omega
    have hsum_le := sumFin_le (N ^ (p - 1)) _ (fun _ => γ - 1) hlt
    rw [sumFin_const] at hsum_le
    have hdiff : ((N ^ (p - 1) : Nat) : Int) * (γ - 1) = γ * ((N ^ (p - 1) : Nat) : Int) - ((N ^ (p - 1) : Nat) : Int) := by grind
    rw [hdiff] at hsum_le
    omega

end RothFrontier.RothIntegers1953
