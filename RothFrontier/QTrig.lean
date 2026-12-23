/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 1A — Zero-Mathlib Exact Rational Trigonometry & Dyadic Roots of Unity (`QTrig`):
Constructs arbitrary-precision rational approximations `z : QComplex` to primitive
`Q = 2^(k+2)`-th roots of unity using ONLY `Init.Data.Rat` + `Nat.sqrt` half-angle
iteration (ZERO Mathlib, ZERO `Real`, ZERO `Complex`, ZERO `π`, ZERO Taylor series),
with machine-checked:
  1. Exact multiplicative squared-modulus `normSq (z * w) = normSq z * normSq w`,
  2. Submultiplicative box norm `bnorm (z * w) ≤ bnorm z * bnorm w`,
  3. Weierstrass product cosine bound `∏ c_j ≥ 1/4` yielding `bnorm (z - 1) ≤ 84 / Q`,
  4. Dyadic odd-exponent squaring lower bound `normSq (z^r - 1) ≥ 1 / (2 * 16^(k+2))`
     for all `1 ≤ r < Q`,
  5. Arbitrary-precision geometric-sum near-orthogonality
     `normSq (∑_{x=0}^{Q-1} z^(r*x)) ≤ ε` for all `1 ≤ r < Q`.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import Init.Data.Rat.Basic
import Init.Data.Rat.Lemmas

namespace RothFrontier.QTrig

/-! ### 1. Rational Absolute Value & Auxiliary Order Lemmas -/

def qabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  unfold qabs; split <;> grind

theorem le_qabs_self (x : Rat) : x ≤ qabs x := by
  unfold qabs; split <;> grind

theorem neg_le_qabs (x : Rat) : -x ≤ qabs x := by
  unfold qabs; split <;> grind

theorem qabs_le_iff {x b : Rat} : qabs x ≤ b ↔ -b ≤ x ∧ x ≤ b := by
  unfold qabs; split <;> grind

theorem qabs_neg (x : Rat) : qabs (-x) = qabs x := by
  unfold qabs; split <;> split <;> grind

theorem qabs_add_le (x y : Rat) : qabs (x + y) ≤ qabs x + qabs y := by
  have hx := le_qabs_self x
  have hnx := neg_le_qabs x
  have hy := le_qabs_self y
  have hny := neg_le_qabs y
  rw [qabs_le_iff]; constructor <;> grind

theorem qabs_sub_le (x y : Rat) : qabs (x - y) ≤ qabs x + qabs y := by
  have := qabs_add_le x (-y)
  rw [qabs_neg] at this
  simpa [Rat.sub_eq_add_neg] using this

theorem qabs_mul (x y : Rat) : qabs (x * y) = qabs x * qabs y := by
  unfold qabs
  split
  · rename_i hxy
    split
    · split
      · rfl
      · rename_i hx hy
        have hyn : y ≤ 0 := by grind
        have hprod : x * y ≤ 0 := by
          have := Rat.mul_nonneg hx (show 0 ≤ -y by grind)
          grind
        have h0 : x * y = 0 := by grind
        grind
    · split
      · rename_i hx hy
        have hxn : x ≤ 0 := by grind
        have hprod : x * y ≤ 0 := by
          have := Rat.mul_nonneg (show 0 ≤ -x by grind) hy
          grind
        have h0 : x * y = 0 := by grind
        grind
      · grind
  · rename_i hxy
    split
    · split
      · rename_i hx hy
        exact absurd (Rat.mul_nonneg hx hy) hxy
      · grind
    · split
      · grind
      · rename_i hx hy
        have h1 : 0 ≤ -x := by grind
        have h2 : 0 ≤ -y := by grind
        have h3 : 0 ≤ (-x) * (-y) := Rat.mul_nonneg h1 h2
        have h4 : (-x) * (-y) = x * y := by grind
        exact absurd (h4 ▸ h3) hxy

theorem qabs_of_nonneg {x : Rat} (hx : 0 ≤ x) : qabs x = x := by
  unfold qabs; simp [hx]

theorem qabs_zero : qabs 0 = 0 := by decide

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hmul := Rat.mul_nonneg hn hn
    grind

theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  induction n with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    grind

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  cases n with
  | zero => omega
  | succ k =>
    have h0 := rat_natCast_nonneg k
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by simp [Rat.natCast_add]
    grind

theorem rat_inv_pos {x : Rat} (hx : 0 < x) : 0 < x⁻¹ := by
  by_cases h : 0 < x⁻¹
  · exact h
  · exfalso
    have hle : x⁻¹ ≤ 0 := by grind
    have hmul : x * x⁻¹ ≤ x * 0 := Rat.mul_le_mul_of_nonneg_left hle (by grind)
    have h1 : x * x⁻¹ = 1 := Rat.mul_inv_cancel x (by grind)
    grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (by have := rat_inv_pos hb; grind)

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  have hinv := rat_inv_pos hb
  have h0 : 0 ≤ a * b⁻¹ := Rat.mul_nonneg (by grind) (by grind)
  have hne : a * b⁻¹ ≠ 0 := by
    intro heq
    have : (a * b⁻¹) * b = 0 * b := congrArg (· * b) heq
    have hbne : b ≠ 0 := by grind
    have hcancel : (a * b⁻¹) * b = a := by
      rw [Rat.mul_assoc, Rat.inv_mul_cancel b hbne, Rat.mul_one]
    grind
  grind

theorem rat_div_le_of_le_mul {a b c : Rat} (hb : 0 < b) (h : a ≤ c * b) : a / b ≤ c := by
  rw [Rat.div_def]
  have hinv := rat_inv_pos hb
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b⁻¹)
  have hbne : b ≠ 0 := by grind
  have h2 : c * b * b⁻¹ = c := by rw [Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.mul_one]
  grind

theorem rat_le_div_of_mul_le {a b c : Rat} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  rw [Rat.div_def]
  have hinv := rat_inv_pos hb
  have h1 := Rat.mul_le_mul_of_nonneg_right h (by grind : (0 : Rat) ≤ b⁻¹)
  have hbne : b ≠ 0 := by grind
  have h2 : a * b * b⁻¹ = a := by rw [Rat.mul_assoc, Rat.mul_inv_cancel b hbne, Rat.mul_one]
  grind

theorem rat_mul_le_mul {a b c d : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ a * d := Rat.mul_le_mul_of_nonneg_left hcd ha
  have h2 : a * d ≤ b * d := Rat.mul_le_mul_of_nonneg_right hab (by grind)
  exact Rat.le_trans h1 h2

theorem rat_pow_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih =>
    rw [Rat.pow_succ]
    exact Rat.mul_nonneg ih hx

theorem rat_pow_pos {x : Rat} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; decide
  | succ k ih =>
    rw [Rat.pow_succ]
    have h0 := Rat.mul_nonneg (by grind : 0 ≤ x ^ k) (by grind : 0 ≤ x)
    have hne : x ^ k * x ≠ 0 := by
      intro heq
      have h1 : (x ^ k * x) * x⁻¹ = 0 * x⁻¹ := congrArg (· * x⁻¹) heq
      rw [Rat.mul_assoc, Rat.mul_inv_cancel x (by grind), Rat.mul_one] at h1
      grind
    grind

theorem rat_pow_le_pow {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact rat_mul_le_mul (rat_pow_nonneg hx k) ih hx hxy

theorem rat_mul_inv_mul {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (· * b⁻¹) h
    rw [Rat.mul_assoc, Rat.mul_inv_cancel b hb, Rat.mul_one] at h1
    grind
  have h1 : (a * b) * (a⁻¹ * b⁻¹) = 1 := by
    have h2 : (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by grind
    rw [h2, Rat.mul_inv_cancel a ha, Rat.mul_inv_cancel b hb]; grind
  have h3 := congrArg ((a * b)⁻¹ * ·) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h3
  exact h3.symm

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by grind

theorem rat_one_pow (n : Nat) : (1 : Rat) ^ n = 1 := by
  induction n with
  | zero => rw [Rat.pow_zero]
  | succ k ih => rw [Rat.pow_succ, ih]; grind

theorem rat_one_le_pow {x : Rat} (hx : 1 ≤ x) (n : Nat) : (1 : Rat) ≤ x ^ n := by
  have h := rat_pow_le_pow (by decide : (0 : Rat) ≤ 1) hx n
  rwa [rat_one_pow] at h

theorem rat_pow_mono_exp {x : Rat} (hx : 1 ≤ x) {a b : Nat} (hab : a ≤ b) : x ^ a ≤ x ^ b := by
  have hd : b = a + (b - a) := by omega
  rw [hd]
  induction (b - a) with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Rat.pow_succ]
    have hnn := rat_pow_nonneg (by grind : 0 ≤ x) (a + d)
    have h1 := Rat.mul_le_mul_of_nonneg_left hx hnn
    grind

theorem rat_num_div_den (q : Rat) : (q.num : Rat) / (q.den : Rat) = q := by
  rw [← Rat.mkRat_eq_div, Rat.mkRat_self]

theorem rat_natCast_pow (a n : Nat) : ((a ^ n : Nat) : Rat) = (a : Rat) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Rat.pow_succ, Rat.natCast_mul, ih]

theorem rat_archimedean (x : Rat) : ∃ N : Nat, x ≤ (N : Rat) := by
  refine ⟨x.num.natAbs + 1, ?_⟩
  have hden : (1 : Rat) ≤ (x.den : Rat) := by
    have hd : 1 ≤ x.den := x.den_nz |> Nat.pos_of_ne_zero
    have := rat_natCast_nonneg (x.den - 1)
    have hcast : (x.den : Rat) = ((x.den - 1 : Nat) : Rat) + 1 := by
      have : x.den = (x.den - 1) + 1 := by omega
      rw [this, Rat.natCast_add]; rfl
    grind
  have hnum : (x.num : Rat) ≤ ((x.num.natAbs + 1 : Nat) : Rat) := by
    have hi : x.num ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have hcast : (((x.num.natAbs + 1 : Nat) : Int) : Rat) = ((x.num.natAbs + 1 : Nat) : Rat) := rfl
    rw [← hcast]
    exact Rat.intCast_le_intCast.mpr hi
  have hxeq : x = (x.num : Rat) / (x.den : Rat) := (rat_num_div_den x).symm
  rw [hxeq]
  have hdpos : (0 : Rat) < (x.den : Rat) := rat_natCast_pos (Nat.pos_of_ne_zero x.den_nz)
  apply rat_div_le_of_le_mul hdpos
  have hnn : (0 : Rat) ≤ ((x.num.natAbs + 1 : Nat) : Rat) := rat_natCast_nonneg _
  have hmul : ((x.num.natAbs + 1 : Nat) : Rat) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Rat) * (x.den : Rat) :=
    Rat.mul_le_mul_of_nonneg_left hden hnn
  grind

/-! ### 2. Rational Square Root via `Nat.sqrt` -/

/-- Exact rational square-root lower approximation to arbitrary additive precision `ε > 0`. -/
theorem exists_ratSqrt (q : Rat) (hq : 0 ≤ q) (ε : Rat) (hε : 0 < ε) :
    ∃ r : Rat, 0 ≤ r ∧ r * r ≤ q ∧ q - r * r ≤ ε := by
  obtain ⟨M0, hM0⟩ := rat_archimedean ((2 * q + 3) / ε)
  let M : Nat := M0 + 1
  have hMpos : 0 < M := Nat.succ_pos M0
  have hMrat : (0 : Rat) < (M : Rat) := rat_natCast_pos hMpos
  have hqnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  let p : Nat := q.num.natAbs
  let d : Nat := q.den
  have hd_pos : 0 < d := Nat.pos_of_ne_zero q.den_nz
  have hq_eq : q = (p : Rat) / (d : Rat) := by
    have h1 : (q.num : Rat) = (p : Rat) := by
      have hi : q.num = (p : Int) := by dsimp only [p]; omega
      rw [hi]; rfl
    rw [← rat_num_div_den q, h1]
  let n : Nat := p * M * M / d
  let s : Nat := Nat.sqrt n
  let r : Rat := (s : Rat) / (M : Rat)
  refine ⟨r, rat_div_nonneg (rat_natCast_nonneg s) hMrat, ?_, ?_⟩
  · -- r * r ≤ q
    have hs2 : s * s ≤ n := Nat.sqrt_le n
    have hn_le : n * d ≤ p * M * M := Nat.div_mul_le_self (p * M * M) d
    have hnat : s * s * d ≤ p * M * M := Nat.le_trans (Nat.mul_le_mul_right d hs2) hn_le
    have hrat : ((s * s * d : Nat) : Rat) ≤ ((p * M * M : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
    simp only [Rat.natCast_mul] at hrat
    have hd_rat : (0 : Rat) < (d : Rat) := rat_natCast_pos hd_pos
    have hM2_pos : (0 : Rat) < (M : Rat) * (M : Rat) := by
      have := rat_pow_pos hMrat 2; simpa [Rat.pow_succ, Rat.pow_zero] using this
    have hrr : r * r = ((s : Rat) * (s : Rat)) / ((M : Rat) * (M : Rat)) := by
      dsimp only [r]; simp only [Rat.div_def]
      rw [rat_mul_inv_mul (by grind) (by grind)]; grind
    rw [hrr, hq_eq]
    apply rat_div_le_of_le_mul hM2_pos
    have h3 : (s : Rat) * (s : Rat) * (d : Rat) ≤ (p : Rat) * ((M : Rat) * (M : Rat)) := by grind
    have hdiv := rat_le_div_of_mul_le hd_rat h3
    simp only [Rat.div_def] at hdiv ⊢
    grind
  · -- q - r * r ≤ ε
    have hlt_s : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
    have hdiv_lt : p * M * M < (n + 1) * d := by
      have := Nat.lt_div_mul_add (a := p * M * M) hd_pos
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hnat_hi : p * M * M < ((s + 1) * (s + 1)) * d := by
      have : n + 1 ≤ (s + 1) * (s + 1) := hlt_s
      have h1 : (n + 1) * d ≤ ((s + 1) * (s + 1)) * d := Nat.mul_le_mul_right d this
      omega
    have hrat_hi : ((p * M * M : Nat) : Rat) ≤ ((((s + 1) * (s + 1)) * d : Nat) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.le_of_lt hnat_hi)
    simp only [Rat.natCast_mul, Rat.natCast_add] at hrat_hi
    have h1cast : ((1 : Nat) : Rat) = 1 := rfl
    rw [h1cast] at hrat_hi
    have hd_rat : (0 : Rat) < (d : Rat) := rat_natCast_pos hd_pos
    have hM2_pos : (0 : Rat) < (M : Rat) * (M : Rat) := by
      have := rat_pow_pos hMrat 2; simpa [Rat.pow_succ, Rat.pow_zero] using this
    -- From p * M * M ≤ (s+1)^2 * d, divide by d * M^2: q ≤ (r + 1/M)^2 = r^2 + 2r/M + 1/M^2
    have hq_le : q ≤ (r + 1 / (M : Rat)) * (r + 1 / (M : Rat)) := by
      have h1 : r + 1 / (M : Rat) = ((s : Rat) + 1) / (M : Rat) := by
        dsimp only [r]; simp only [Rat.div_def]; grind
      rw [h1, hq_eq]
      have hsq : ((s : Rat) + 1) / (M : Rat) * (((s : Rat) + 1) / (M : Rat))
               = (((s : Rat) + 1) * ((s : Rat) + 1)) / ((M : Rat) * (M : Rat)) := by
        simp only [Rat.div_def]; rw [rat_mul_inv_mul (by grind) (by grind)]; grind
      rw [hsq]
      apply rat_div_le_of_le_mul hd_rat
      have hcross : (p : Rat) * ((M : Rat) * (M : Rat)) ≤ (((s : Rat) + 1) * ((s : Rat) + 1)) * (d : Rat) := by grind
      have hstep := rat_le_div_of_mul_le hM2_pos hcross
      simp only [Rat.div_def] at hstep ⊢
      grind
    -- Also r ≤ q + 1 (since r*r ≤ q; if r ≤ 1 then r ≤ q+1, if r > 1 then r ≤ r*r ≤ q ≤ q+1)
    have hr_nn : 0 ≤ r := rat_div_nonneg (rat_natCast_nonneg s) hMrat
    have hr_le : r ≤ q + 1 := by
      have hs2 : s * s ≤ n := Nat.sqrt_le n
      have hrr_le_q : r * r ≤ q := by
        have hn_le : n * d ≤ p * M * M := Nat.div_mul_le_self (p * M * M) d
        have hnat : s * s * d ≤ p * M * M := Nat.le_trans (Nat.mul_le_mul_right d hs2) hn_le
        have hrat : ((s * s * d : Nat) : Rat) ≤ ((p * M * M : Nat) : Rat) := Rat.natCast_le_natCast.mpr hnat
        simp only [Rat.natCast_mul] at hrat
        have hrr : r * r = ((s : Rat) * (s : Rat)) / ((M : Rat) * (M : Rat)) := by
          dsimp only [r]; simp only [Rat.div_def]
          rw [rat_mul_inv_mul (by grind) (by grind)]; grind
        rw [hrr, hq_eq]
        apply rat_div_le_of_le_mul hM2_pos
        have h3 : (s : Rat) * (s : Rat) * (d : Rat) ≤ (p : Rat) * ((M : Rat) * (M : Rat)) := by grind
        have hdiv := rat_le_div_of_mul_le hd_rat h3
        simp only [Rat.div_def] at hdiv ⊢
        grind
      by_cases h1 : r ≤ 1
      · grind
      · have hgt : 1 ≤ r := by grind
        have := Rat.mul_le_mul_of_nonneg_left hgt hr_nn
        grind
    have hMge1 : (1 : Rat) ≤ (M : Rat) := by
      have : (M : Rat) = (M0 : Rat) + 1 := by dsimp only [M]; rw [Rat.natCast_add]; rfl
      have := rat_natCast_nonneg M0; grind
    have hinvM_le1 : 1 / (M : Rat) ≤ 1 := by
      apply rat_div_le_of_le_mul hMrat; grind
    have hdiff : q - r * r ≤ (2 * q + 3) / (M : Rat) := by
      have h1 : q - r * r ≤ 2 * r * (1 / (M : Rat)) + (1 / (M : Rat)) * (1 / (M : Rat)) := by grind
      have h2 : (1 / (M : Rat)) * (1 / (M : Rat)) ≤ 1 * (1 / (M : Rat)) :=
        Rat.mul_le_mul_of_nonneg_right hinvM_le1 (rat_div_nonneg (by decide) hMrat)
      have h3 : 2 * r * (1 / (M : Rat)) ≤ 2 * (q + 1) * (1 / (M : Rat)) :=
        Rat.mul_le_mul_of_nonneg_right (by grind) (rat_div_nonneg (by decide) hMrat)
      have h4 : (2 * (q + 1) + 1) * (1 / (M : Rat)) = (2 * q + 3) / (M : Rat) := by
        rw [Rat.div_def, Rat.div_def]; grind
      grind
    have hM_ge : (2 * q + 3) / ε ≤ (M : Rat) := by
      have : (M : Rat) = (M0 : Rat) + 1 := by dsimp only [M]; rw [Rat.natCast_add]; rfl
      grind
    have hstep : (2 * q + 3) / (M : Rat) ≤ ε := by
      apply rat_div_le_of_le_mul hMrat
      have h1 := Rat.mul_le_mul_of_nonneg_left hM_ge (by grind : (0 : Rat) ≤ ε)
      have h2 : ε * ((2 * q + 3) / ε) = 2 * q + 3 := by
        rw [Rat.div_def]; have : ε * ((2 * q + 3) * ε⁻¹) = (2 * q + 3) * (ε * ε⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
      grind
    exact Rat.le_trans hdiff hstep

/-! ### 3. Exact Rational Complex Numbers (`QComplex`) with Multiplicative `normSq` & Submultiplicative `bnorm` -/

structure QComplex where
  re : Rat
  im : Rat
deriving DecidableEq

namespace QComplex

def zero : QComplex := ⟨0, 0⟩
def one : QComplex := ⟨1, 0⟩
def imI : QComplex := ⟨0, 1⟩
def negOne : QComplex := ⟨-1, 0⟩

def add (z w : QComplex) : QComplex := ⟨z.re + w.re, z.im + w.im⟩
def sub (z w : QComplex) : QComplex := ⟨z.re - w.re, z.im - w.im⟩
def neg (z : QComplex) : QComplex := ⟨-z.re, -z.im⟩
def mul (z w : QComplex) : QComplex := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : QComplex) : QComplex := ⟨z.re, -z.im⟩
def scale (c : Rat) (z : QComplex) : QComplex := ⟨c * z.re, c * z.im⟩

instance : Add QComplex := ⟨add⟩
instance : Sub QComplex := ⟨sub⟩
instance : Neg QComplex := ⟨neg⟩
instance : Mul QComplex := ⟨mul⟩

def pow (z : QComplex) : Nat → QComplex
  | 0 => one
  | n + 1 => pow z n * z

def normSq (z : QComplex) : Rat := z.re * z.re + z.im * z.im
def bnorm (z : QComplex) : Rat := qabs z.re + qabs z.im

theorem ext {z w : QComplex} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp_all

theorem add_comm (z w : QComplex) : z + w = w + z :=
  ext (by change z.re + w.re = w.re + z.re; grind) (by change z.im + w.im = w.im + z.im; grind)

theorem add_assoc (a b c : QComplex) : a + b + c = a + (b + c) :=
  ext (by change a.re + b.re + c.re = a.re + (b.re + c.re); grind)
      (by change a.im + b.im + c.im = a.im + (b.im + c.im); grind)

theorem zero_add (z : QComplex) : zero + z = z :=
  ext (by change 0 + z.re = z.re; grind) (by change 0 + z.im = z.im; grind)

theorem add_zero (z : QComplex) : z + zero = z :=
  ext (by change z.re + 0 = z.re; grind) (by change z.im + 0 = z.im; grind)

theorem sub_self (z : QComplex) : z - z = zero :=
  ext (by change z.re - z.re = 0; grind) (by change z.im - z.im = 0; grind)

theorem mul_comm (z w : QComplex) : z * w = w * z :=
  ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; grind)
      (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; grind)

theorem mul_assoc (a b c : QComplex) : a * b * c = a * (b * c) :=
  ext (by change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im
               = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); grind)
      (by change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re
               = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); grind)

theorem mul_one (z : QComplex) : z * one = z :=
  ext (by change z.re * 1 - z.im * 0 = z.re; grind) (by change z.re * 0 + z.im * 1 = z.im; grind)

theorem one_mul (z : QComplex) : one * z = z := by rw [mul_comm, mul_one]

theorem mul_zero (z : QComplex) : z * zero = zero :=
  ext (by change z.re * 0 - z.im * 0 = 0; grind) (by change z.re * 0 + z.im * 0 = 0; grind)

theorem mul_add (a b c : QComplex) : a * (b + c) = a * b + a * c :=
  ext (by change a.re * (b.re + c.re) - a.im * (b.im + c.im)
               = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); grind)
      (by change a.re * (b.im + c.im) + a.im * (b.re + c.re)
               = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); grind)

theorem add_mul (a b c : QComplex) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_sub (a b c : QComplex) : a * (b - c) = a * b - a * c :=
  ext (by change a.re * (b.re - c.re) - a.im * (b.im - c.im)
               = (a.re * b.re - a.im * b.im) - (a.re * c.re - a.im * c.im); grind)
      (by change a.re * (b.im - c.im) + a.im * (b.re - c.re)
               = (a.re * b.im + a.im * b.re) - (a.re * c.im + a.im * c.re); grind)

theorem sub_mul (a b c : QComplex) : (a - b) * c = a * c - b * c := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem conj_add (z w : QComplex) : conj (z + w) = conj z + conj w :=
  ext (by change z.re + w.re = z.re + w.re; rfl) (by change -(z.im + w.im) = -z.im + -w.im; grind)

theorem conj_mul (z w : QComplex) : conj (z * w) = conj z * conj w :=
  ext (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im); grind)
      (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re; grind)

theorem mul_conj (z : QComplex) : z * conj z = ⟨normSq z, 0⟩ :=
  ext (by change z.re * z.re - z.im * (-z.im) = z.re * z.re + z.im * z.im; grind)
      (by change z.re * (-z.im) + z.im * z.re = 0; grind)

theorem normSq_nonneg (z : QComplex) : 0 ≤ normSq z := by
  unfold normSq; have h1 := rat_sq_nonneg z.re; have h2 := rat_sq_nonneg z.im; grind

theorem normSq_mul (z w : QComplex) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq; change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im)
    + (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re)
    = (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im); grind

theorem normSq_conj (z : QComplex) : normSq (conj z) = normSq z := by
  unfold normSq conj; dsimp only; grind

theorem normSq_pow (z : QComplex) (n : Nat) : normSq (pow z n) = (normSq z) ^ n := by
  induction n with
  | zero => rw [pow, Rat.pow_zero]; unfold normSq one; grind
  | succ k ih => rw [pow, normSq_mul, ih, Rat.pow_succ]

theorem bnorm_nonneg (z : QComplex) : 0 ≤ bnorm z := by
  unfold bnorm; have h1 := qabs_nonneg z.re; have h2 := qabs_nonneg z.im; grind

theorem bnorm_zero : bnorm zero = 0 := by unfold bnorm zero qabs; grind
theorem bnorm_one : bnorm one = 1 := by unfold bnorm one qabs; grind
theorem bnorm_imI : bnorm imI = 1 := by unfold bnorm imI qabs; grind
theorem bnorm_negOne : bnorm negOne = 1 := by unfold bnorm negOne qabs; grind
theorem bnorm_neg (z : QComplex) : bnorm (-z) = bnorm z := by
  unfold bnorm; change qabs (-z.re) + qabs (-z.im) = qabs z.re + qabs z.im
  rw [qabs_neg, qabs_neg]

theorem bnorm_sub_comm (z w : QComplex) : bnorm (z - w) = bnorm (w - z) := by
  have h : z - w = -(w - z) := ext (by change z.re - w.re = -(w.re - z.re); grind)
                                   (by change z.im - w.im = -(w.im - z.im); grind)
  rw [h, bnorm_neg]

theorem bnorm_add_le (z w : QComplex) : bnorm (z + w) ≤ bnorm z + bnorm w := by
  unfold bnorm
  have h1 := qabs_add_le z.re w.re
  have h2 := qabs_add_le z.im w.im
  change qabs (z.re + w.re) + qabs (z.im + w.im) ≤ qabs z.re + qabs z.im + (qabs w.re + qabs w.im)
  grind

theorem bnorm_sub_le (z w : QComplex) : bnorm (z - w) ≤ bnorm z + bnorm w := by
  unfold bnorm
  have h1 := qabs_sub_le z.re w.re
  have h2 := qabs_sub_le z.im w.im
  change qabs (z.re - w.re) + qabs (z.im - w.im) ≤ qabs z.re + qabs z.im + (qabs w.re + qabs w.im)
  grind

theorem bnorm_sub_trans (a b c : QComplex) : bnorm (a - c) ≤ bnorm (a - b) + bnorm (b - c) := by
  have h : a - c = (a - b) + (b - c) :=
    ext (by change a.re - c.re = (a.re - b.re) + (b.re - c.re); grind)
        (by change a.im - c.im = (a.im - b.im) + (b.im - c.im); grind)
  rw [h]; exact bnorm_add_le _ _

theorem bnorm_mul_le (z w : QComplex) : bnorm (z * w) ≤ bnorm z * bnorm w := by
  unfold bnorm
  change qabs (z.re * w.re - z.im * w.im) + qabs (z.re * w.im + z.im * w.re)
       ≤ (qabs z.re + qabs z.im) * (qabs w.re + qabs w.im)
  have h1 := qabs_sub_le (z.re * w.re) (z.im * w.im)
  have h2 := qabs_add_le (z.re * w.im) (z.im * w.re)
  rw [qabs_mul, qabs_mul] at h1 h2
  grind

theorem bnorm_sq_le_two_normSq (z : QComplex) : bnorm z * bnorm z ≤ 2 * normSq z := by
  unfold bnorm normSq
  have hsq : 0 ≤ (qabs z.re - qabs z.im) * (qabs z.re - qabs z.im) := rat_sq_nonneg _
  have h1 : qabs z.re * qabs z.re = z.re * z.re := by unfold qabs; split <;> grind
  have h2 : qabs z.im * qabs z.im = z.im * z.im := by unfold qabs; split <;> grind
  grind

theorem normSq_le_bnorm_sq (z : QComplex) : normSq z ≤ bnorm z * bnorm z := by
  unfold bnorm normSq
  have h1 : qabs z.re * qabs z.re = z.re * z.re := by unfold qabs; split <;> grind
  have h2 : qabs z.im * qabs z.im = z.im * z.im := by unfold qabs; split <;> grind
  have h3 := Rat.mul_nonneg (qabs_nonneg z.re) (qabs_nonneg z.im)
  grind

theorem pow_add (z : QComplex) (a b : Nat) : pow z (a + b) = pow z a * pow z b := by
  induction b with
  | zero => simp [pow, mul_one]
  | succ k ih => rw [Nat.add_succ, pow, pow, ih, mul_assoc]

theorem pow_mul (z : QComplex) (a b : Nat) : pow z (a * b) = pow (pow z a) b := by
  induction b with
  | zero => simp [pow]
  | succ k ih => rw [Nat.mul_succ, pow_add, ih, pow]

theorem pow_one (z : QComplex) : pow z 1 = z := by
  simp [pow, one_mul]

theorem pow_two (z : QComplex) : pow z 2 = z * z := by
  simp [pow, one_mul]

theorem pow_conj (z : QComplex) (n : Nat) : conj (pow z n) = pow (conj z) n := by
  induction n with
  | zero => exact ext rfl (by simp [pow, conj, one])
  | succ k ih => rw [pow, pow, conj_mul, ih]

theorem pow_one_base (n : Nat) : pow one n = one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow, ih, mul_one]

theorem bnorm_pow_le (z : QComplex) (n : Nat) : bnorm (pow z n) ≤ (bnorm z) ^ n := by
  induction n with
  | zero => rw [pow, bnorm_one, Rat.pow_zero]; exact Rat.le_refl
  | succ k ih =>
    rw [pow, Rat.pow_succ]
    exact Rat.le_trans (bnorm_mul_le _ _) (Rat.mul_le_mul_of_nonneg_right ih (bnorm_nonneg z))

theorem bnorm_pow_sub_pow_le (z w : QComplex) (B : Rat) (hB : 1 ≤ B)
    (hz : bnorm z ≤ B) (hw : bnorm w ≤ B) (n : Nat) :
    bnorm (pow z n - pow w n) ≤ (n : Rat) * B ^ n * bnorm (z - w) := by
  induction n with
  | zero =>
    rw [pow, pow, sub_self, bnorm_zero]; simp
  | succ k ih =>
    have hsplit : pow z (k + 1) - pow w (k + 1)
                = (pow z k - pow w k) * z + pow w k * (z - w) := by
      rw [pow, pow, sub_mul, mul_sub]
      exact ext (by change (pow z k * z).re - (pow w k * w).re
                         = ((pow z k * z).re - (pow w k * z).re) + ((pow w k * z).re - (pow w k * w).re); grind)
                (by change (pow z k * z).im - (pow w k * w).im
                         = ((pow z k * z).im - (pow w k * z).im) + ((pow w k * z).im - (pow w k * w).im); grind)
    rw [hsplit]
    have h1 := bnorm_add_le ((pow z k - pow w k) * z) (pow w k * (z - w))
    have h2 := Rat.le_trans (bnorm_mul_le (pow z k - pow w k) z)
                 (rat_mul_le_mul (bnorm_nonneg _) ih (bnorm_nonneg z) hz)
    have h3 := Rat.le_trans (bnorm_mul_le (pow w k) (z - w))
                 (Rat.mul_le_mul_of_nonneg_right
                   (Rat.le_trans (bnorm_pow_le w k) (rat_pow_le_pow (bnorm_nonneg w) hw k))
                   (bnorm_nonneg (z - w)))
    have hBk_le : B ^ k ≤ B ^ (k + 1) := by
      rw [Rat.pow_succ]
      have h0B : (0 : Rat) ≤ B := by grind
      have := Rat.mul_le_mul_of_nonneg_left hB (rat_pow_nonneg h0B k)
      grind
    have h3' : B ^ k * bnorm (z - w) ≤ B ^ (k + 1) * bnorm (z - w) :=
      Rat.mul_le_mul_of_nonneg_right hBk_le (bnorm_nonneg (z - w))
    have h2' : (k : Rat) * B ^ k * bnorm (z - w) * B = (k : Rat) * B ^ (k + 1) * bnorm (z - w) := by
      rw [Rat.pow_succ]; grind
    have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hcast]
    grind

theorem bnorm_pow_sub_one_le (z : QComplex) (n : Nat) (h1 : bnorm z ≤ 2) :
    bnorm (pow z n - one) ≤ (n : Rat) * (2 : Rat) ^ n * bnorm (z - one) := by
  have h := bnorm_pow_sub_pow_le z one 2 (by decide) h1 (by rw [bnorm_one]; decide) n
  rwa [pow_one_base] at h

/-- Finite sum of `QComplex` values `∑_{i=0}^{N-1} f i`. -/
def sumQC : Nat → (Nat → QComplex) → QComplex
  | 0, _ => zero
  | n + 1, f => sumQC n f + f n

theorem sumQC_mul_left (N : Nat) (c : QComplex) (f : Nat → QComplex) :
    sumQC N (fun i => c * f i) = c * sumQC N f := by
  induction N with
  | zero => simp [sumQC, mul_zero]
  | succ k ih => simp only [sumQC, ih, mul_add]

theorem sumQC_add (N : Nat) (f g : Nat → QComplex) :
    sumQC N (fun i => f i + g i) = sumQC N f + sumQC N g := by
  induction N with
  | zero => simp [sumQC, zero_add]
  | succ k ih =>
    simp only [sumQC, ih]
    exact ext (by change ((sumQC k f).re + (sumQC k g).re) + ((f k).re + (g k).re)
                       = ((sumQC k f).re + (f k).re) + ((sumQC k g).re + (g k).re); grind)
              (by change ((sumQC k f).im + (sumQC k g).im) + ((f k).im + (g k).im)
                       = ((sumQC k f).im + (f k).im) + ((sumQC k g).im + (g k).im); grind)

theorem sumQC_sub (N : Nat) (f g : Nat → QComplex) :
    sumQC N (fun i => f i - g i) = sumQC N f - sumQC N g := by
  induction N with
  | zero => simp [sumQC, sub_self]
  | succ k ih =>
    simp only [sumQC, ih]
    exact ext (by change ((sumQC k f).re - (sumQC k g).re) + ((f k).re - (g k).re)
                       = ((sumQC k f).re + (f k).re) - ((sumQC k g).re + (g k).re); grind)
              (by change ((sumQC k f).im - (sumQC k g).im) + ((f k).im - (g k).im)
                       = ((sumQC k f).im + (f k).im) - ((sumQC k g).im + (g k).im); grind)

theorem sumQC_congr (N : Nat) (f g : Nat → QComplex) (h : ∀ i, i < N → f i = g i) :
    sumQC N f = sumQC N g := by
  induction N with
  | zero => rfl
  | succ k ih => simp only [sumQC, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumQC_swap (M N : Nat) (F : Nat → Nat → QComplex) :
    sumQC M (fun i => sumQC N (fun j => F i j)) =
    sumQC N (fun j => sumQC M (fun i => F i j)) := by
  induction M with
  | zero =>
    simp only [sumQC]
    symm
    induction N with
    | zero => rfl
    | succ n ihn => simp [sumQC, ihn, zero_add]
  | succ m ih =>
    simp only [sumQC, ih, ← sumQC_add]

theorem sumQC_conj (N : Nat) (f : Nat → QComplex) :
    conj (sumQC N f) = sumQC N (fun i => conj (f i)) := by
  induction N with
  | zero => exact ext rfl (by simp [sumQC, conj, zero])
  | succ k ih => simp only [sumQC, conj_add, ih]

theorem bnorm_sumQC_le (N : Nat) (f : Nat → QComplex) (B : Rat)
    (hf : ∀ i, i < N → bnorm (f i) ≤ B) :
    bnorm (sumQC N f) ≤ (N : Rat) * B := by
  induction N with
  | zero => simp [sumQC, bnorm_zero]
  | succ k ih =>
    simp only [sumQC]
    have h1 := bnorm_add_le (sumQC k f) (f k)
    have h2 := ih (fun i hi => hf i (by omega))
    have h3 := hf k (by omega)
    have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by rw [Rat.natCast_add]; rfl
    rw [hc]; grind

/-- Exact geometric-series telescoping identity `(one - w) * ∑_{x=0}^{N-1} w^x = one - w^N`. -/
theorem geom_sum_identity (w : QComplex) (N : Nat) :
    (one - w) * sumQC N (fun x => pow w x) = one - pow w N := by
  induction N with
  | zero => simp [sumQC, pow, mul_zero, sub_self]
  | succ k ih =>
    simp only [sumQC, mul_add, ih, pow]
    rw [sub_mul, one_mul, mul_comm w (pow w k)]
    exact ext (by change ((one.re - (pow w k).re) + ((pow w k).re - (pow w k * w).re))
                       = one.re - (pow w k * w).re; grind)
              (by change ((one.im - (pow w k).im) + ((pow w k).im - (pow w k * w).im))
                       = one.im - (pow w k * w).im; grind)

/-! ### 4. Half-Angle Dyadic Root-of-Unity Construction (`Q = 2^(k+2)`) -/

/-- One half-angle step: from `(c, s)` in the first quadrant (`0 ≤ c ≤ 1`, `s > 0`),
    produce `(c', s')` with `(c')^2 ≈ (1+c)/2` and `s' = s / (2 c')` so `2 c' s' = s` EXACTLY. -/
theorem half_angle_step (c s δ η : Rat)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs0 : 0 < s)
    (hnorm : qabs (c * c + s * s - 1) ≤ δ)
    (hδ : 0 ≤ δ) (_hδ_small : δ ≤ 1 / 16)
    (hη : 0 < η) (hη_small : η ≤ 1 / 16) :
    ∃ c' s' : Rat,
      1 / 2 ≤ c' ∧ c' ≤ 1 ∧ 0 < s' ∧
      c' * c' ≤ (1 + c) / 2 ∧
      (1 + c) / 2 - c' * c' ≤ η ∧
      s' = s / (2 * c') ∧
      qabs (c' * c' + s' * s' - 1) ≤ 4 * δ + 4 * η ∧
      bnorm (⟨c', s'⟩ * ⟨c', s'⟩ - ⟨c, s⟩) ≤ 4 * δ + 4 * η := by
  have hmid_nn : 0 ≤ (1 + c) / 2 := by grind
  have hmid_ge : 1 / 2 ≤ (1 + c) / 2 := by grind
  have hmid_le : (1 + c) / 2 ≤ 1 := by grind
  obtain ⟨c', hc'0, hc'sq_le, hc'sq_hi⟩ := exists_ratSqrt ((1 + c) / 2) hmid_nn η hη
  have hc'sq_ge : 1 / 4 ≤ c' * c' := by grind
  have hc'ge : 1 / 2 ≤ c' := by
    by_cases hge : 1 / 2 ≤ c'
    · exact hge
    · exfalso
      have hstrict : c' * c' ≤ c' * (1 / 2) := Rat.mul_le_mul_of_nonneg_left (by grind) hc'0
      grind
  have hc'le : c' ≤ 1 := by
    by_cases hle : c' ≤ 1
    · exact hle
    · exfalso
      have hm2 := Rat.mul_le_mul_of_nonneg_right (by grind : (1 : Rat) ≤ c') hc'0
      grind
  let s' : Rat := s / (2 * c')
  have h2c'pos : 0 < 2 * c' := by grind
  have hs'pos : 0 < s' := rat_div_pos hs0 h2c'pos
  have h4c'2_ge : 1 ≤ 4 * (c' * c') := by grind
  have h4c'2_pos : 0 < 4 * (c' * c') := by grind
  -- Express s'^2 = s^2 / (4 c'^2)
  have hs'2 : s' * s' = (s * s) / (4 * (c' * c')) := by
    dsimp only [s']; simp only [Rat.div_def]
    have h4eq : 4 * (c' * c') = (2 * c') * (2 * c') := by grind
    rw [h4eq, rat_mul_inv_mul (by grind) (by grind)]; grind
  -- Exact error bound on s'^2 - (1 - c)/2:
  -- 4 c'^2 * (s'^2 - (1-c)/2) = s^2 - 2 c'^2 (1 - c)
  -- = (1 - c^2 + e_norm) - (1 + c - 2 e_sq)(1 - c) = e_norm + 2 e_sq (1 - c)
  have hdiff_s'2 : qabs (s' * s' - (1 - c) / 2) ≤ δ + 2 * η := by
    have hmul : (s' * s' - (1 - c) / 2) * (4 * (c' * c'))
              = (c * c + s * s - 1) + 2 * ((1 + c) / 2 - c' * c') * (1 - c) := by
      rw [hs'2, rat_sub_mul, Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
      grind
    have h1mc : 0 ≤ 1 - c := by grind
    have h1mc_le : 1 - c ≤ 1 := by grind
    have hesq_nn : 0 ≤ (1 + c) / 2 - c' * c' := by grind
    have h2term : qabs (2 * ((1 + c) / 2 - c' * c') * (1 - c)) ≤ 2 * η := by
      rw [qabs_of_nonneg (Rat.mul_nonneg (by grind) h1mc)]
      have := rat_mul_le_mul (by grind : (0 : Rat) ≤ 2 * ((1 + c) / 2 - c' * c'))
                (by grind : 2 * ((1 + c) / 2 - c' * c') ≤ 2 * η) h1mc h1mc_le
      grind
    have hrhs : qabs ((s' * s' - (1 - c) / 2) * (4 * (c' * c'))) ≤ δ + 2 * η := by
      rw [hmul]
      exact Rat.le_trans (qabs_add_le _ _) (by grind)
    rw [qabs_mul, qabs_of_nonneg (by grind : (0 : Rat) ≤ 4 * (c' * c'))] at hrhs
    have hge1 : qabs (s' * s' - (1 - c) / 2) * 1 ≤ qabs (s' * s' - (1 - c) / 2) * (4 * (c' * c')) :=
      Rat.mul_le_mul_of_nonneg_left h4c'2_ge (qabs_nonneg _)
    grind
  have hdiff_c'2 : qabs (c' * c' - (1 + c) / 2) ≤ η := by
    rw [qabs_le_iff]; constructor <;> grind
  refine ⟨c', s', hc'ge, hc'le, hs'pos, hc'sq_le, hc'sq_hi, rfl, ?_, ?_⟩
  · -- |c'^2 + s'^2 - 1| ≤ 4 δ + 4 η
    have hrew : c' * c' + s' * s' - 1 = (c' * c' - (1 + c) / 2) + (s' * s' - (1 - c) / 2) := by grind
    rw [hrew]
    have := qabs_add_le (c' * c' - (1 + c) / 2) (s' * s' - (1 - c) / 2)
    grind
  · -- bnorm ((c'+is')^2 - (c+is)) ≤ 4 δ + 4 η
    unfold bnorm
    have him : 2 * c' * s' = s := by
      dsimp only [s']; rw [Rat.div_def]
      have : 2 * c' * (s * (2 * c')⁻¹) = s * (2 * c' * (2 * c')⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    have him0 : c' * s' + s' * c' - s = 0 := by grind
    have hre : c' * c' - s' * s' - c = (c' * c' - (1 + c) / 2) - (s' * s' - (1 - c) / 2) := by grind
    change qabs (c' * c' - s' * s' - c) + qabs (c' * s' + s' * c' - s) ≤ 4 * δ + 4 * η
    rw [him0, qabs_zero, hre]
    have := qabs_sub_le (c' * c' - (1 + c) / 2) (s' * s' - (1 - c) / 2)
    grind

/-- **Dyadic Root-of-Unity Construction (`Q = 2^(k+2)`):**
    For EVERY `k : Nat` and EVERY rational tolerance `ε > 0`, there exists a rational complex
    number `z = (c, s)` in the first quadrant approximating `exp(2πi / 2^(k+2))` such that:
    1. `0 ≤ c ≤ 1`, `0 < s`, `1 - 1 / 2^k ≤ c`, and `s ≤ (if k = 0 then 1 else (4 - 4 / 2^k) / 2^k)`,
    2. `|normSq z - 1| ≤ ε`,
    3. `bnorm (z^(2^k) - i) ≤ ε`. -/
theorem exists_dyadic_root : ∀ (k : Nat) (ε : Rat), 0 < ε →
    ∃ z : QComplex,
      0 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧
      1 - 1 / (2 : Rat) ^ k ≤ z.re ∧
      z.im ≤ (if k = 0 then 1 else (4 - 4 / (2 : Rat) ^ k) / (2 : Rat) ^ k) ∧
      qabs (normSq z - 1) ≤ ε ∧
      bnorm (pow z (2 ^ k) - imI) ≤ ε := by
  intro k
  induction k with
  | zero =>
    intro ε hε
    refine ⟨imI, by unfold imI; grind, by unfold imI; grind, by unfold imI; grind,
      by unfold imI; rw [Rat.pow_zero]; grind, by unfold imI; simp, ?_, ?_⟩
    · have : normSq imI - 1 = 0 := by unfold normSq imI; grind
      rw [this, qabs_zero]; grind
    · have : pow imI (2 ^ 0) - imI = zero := by rw [Nat.pow_zero, pow_one, sub_self]
      rw [this, bnorm_zero]; grind
  | succ k ih =>
    intro ε hε
    let mult : Rat := 16 * ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) + 64 * (4 : Rat) ^ (k + 2)
    have hmult_pos : 0 < mult := by
      have h1 : 0 < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by decide))
      have h2 : 0 < (2 : Rat) ^ (2 ^ k) := rat_pow_pos (by decide) (2 ^ k)
      have h3 : 0 < (4 : Rat) ^ (k + 2) := rat_pow_pos (by decide) (k + 2)
      have h12 : 0 < ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) := by
        have := rat_div_pos h1 (rat_inv_pos h2)
        rw [Rat.div_def, Rat.inv_inv] at this; exact this
      grind
    let δ : Rat := if ε / mult ≤ 1 / (64 * (4 : Rat) ^ (k + 2)) then ε / mult else 1 / (64 * (4 : Rat) ^ (k + 2))
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split
      · exact rat_div_pos hε hmult_pos
      · exact rat_div_pos (by decide) (by have := rat_pow_pos (by decide : (0 : Rat) < 4) (k + 2); grind)
    have hδ_le_eps : δ * mult ≤ ε := by
      have h1 : δ ≤ ε / mult := by dsimp only [δ]; split <;> grind
      have h2 := Rat.mul_le_mul_of_nonneg_right h1 (by grind : (0 : Rat) ≤ mult)
      have h3 : ε / mult * mult = ε := by
        rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
      grind
    have h4k2_ge : (16 : Rat) ≤ (4 : Rat) ^ (k + 2) := by
      have h0 : (1 : Rat) ≤ (4 : Rat) ^ k := rat_one_le_pow (by decide) k
      have hpow : (4 : Rat) ^ (k + 2) = (4 : Rat) ^ k * 16 := by rw [Rat.pow_succ, Rat.pow_succ]; grind
      grind
    have hδ_tiny : δ ≤ 1 / (64 * (4 : Rat) ^ (k + 2)) := by dsimp only [δ]; split <;> grind
    have hδ_16 : δ ≤ 1 / 16 := by
      have h1 : 1 / (64 * (4 : Rat) ^ (k + 2)) ≤ 1 / 16 := by
        apply rat_div_le_of_le_mul (by grind)
        have h2 : (1 : Rat) / 16 * (64 * (4 : Rat) ^ (k + 2)) = 4 * (4 : Rat) ^ (k + 2) := by grind
        grind
      exact Rat.le_trans hδ_tiny h1
    obtain ⟨w, hw0, hw1, hws0, hwc_lo, hws_hi, hwnorm, hwpow⟩ := ih δ hδ_pos
    obtain ⟨c', s', hc'half, hc'1, hs'0, hc'sq_le, hc'sq_hi, hs'_def, hnorm', hsq_err⟩ :=
      half_angle_step w.re w.im δ δ hw0 hw1 hws0 hwnorm (by grind) hδ_16 hδ_pos hδ_16
    let z : QComplex := ⟨c', s'⟩
    have hc'_lo : 1 - 1 / (2 : Rat) ^ (k + 1) ≤ c' := by
      cases k with
      | zero =>
        have : (2 : Rat) ^ (0 + 1) = 2 := by rw [Rat.pow_succ, Rat.pow_zero]; grind
        rw [this]; grind
      | succ m =>
        have h2m2_eq : (2 : Rat) ^ (m + 2) = 2 * (2 : Rat) ^ (m + 1) := by rw [Rat.pow_succ]; grind
        have h2m2_pos : (0 : Rat) < (2 : Rat) ^ (m + 2) := rat_pow_pos (by decide) (m + 2)
        have h4m3_eq : (4 : Rat) ^ (m + 3) = 4 * ((2 : Rat) ^ (m + 2) * (2 : Rat) ^ (m + 2)) := by
          have hpow2 : ∀ n : Nat, (4 : Rat) ^ n = (2 : Rat) ^ n * (2 : Rat) ^ n := by
            intro n; induction n with
            | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
            | succ j ihj => rw [Rat.pow_succ, Rat.pow_succ, ihj]; grind
          rw [Rat.pow_succ, hpow2]; grind
        have h1mid : (1 + w.re) / 2 ≥ 1 - 1 / (2 : Rat) ^ (m + 2) := by
          have h1 : 1 - 1 / (2 : Rat) ^ (m + 1) ≤ w.re := hwc_lo
          have h2 : 1 / (2 : Rat) ^ (m + 1) / 2 = 1 / (2 : Rat) ^ (m + 2) := by
            rw [h2m2_eq]; simp only [Rat.div_def]
            have hne : (2 : Rat) ^ (m + 1) ≠ 0 := by have := rat_pow_pos (by decide : (0 : Rat) < 2) (m + 1); grind
            rw [rat_mul_inv_mul (by decide) hne]; grind
          grind
        have hge1_m2 : (1 : Rat) ≤ (2 : Rat) ^ (m + 2) := rat_one_le_pow (by decide) (m + 2)
        have hgap : (1 - 1 / (2 : Rat) ^ (m + 2)) * (1 - 1 / (2 : Rat) ^ (m + 2)) ≤ c' * c' := by
          have h1 : 1 / (2 : Rat) ^ (m + 2) * (1 / (2 : Rat) ^ (m + 2)) ≤ 1 / (2 : Rat) ^ (m + 2) * (1 / 2) := by
            apply Rat.mul_le_mul_of_nonneg_left _ (rat_div_nonneg (by decide) h2m2_pos)
            apply rat_div_le_of_le_mul h2m2_pos
            have : (2 : Rat) ≤ (2 : Rat) ^ (m + 2) := by
              have hge : (1 : Rat) ≤ (2 : Rat) ^ (m + 1) := rat_one_le_pow (by decide) (m + 1)
              rw [Rat.pow_succ]; grind
            grind
          have hδ_le_gap : δ ≤ 1 / (2 : Rat) ^ (m + 2) * (1 / 2) := by
            have hstep : 1 / (64 * (4 : Rat) ^ (m + 3)) ≤ 1 / (2 : Rat) ^ (m + 2) * (1 / 2) := by
              rw [h4m3_eq]
              have hd1 : 0 < 64 * (4 * ((2 : Rat) ^ (m + 2) * (2 : Rat) ^ (m + 2))) := by
                have hsq := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) hge1_m2 (by decide : (0 : Rat) ≤ 1) hge1_m2
                grind
              apply rat_div_le_of_le_mul hd1
              have hsimp : 1 / (2 : Rat) ^ (m + 2) * (1 / 2) * (64 * (4 * ((2 : Rat) ^ (m + 2) * (2 : Rat) ^ (m + 2))))
                         = 128 * (2 : Rat) ^ (m + 2) := by
                rw [Rat.div_def]
                have hne : (2 : Rat) ^ (m + 2) ≠ 0 := by grind
                have : 1 * ((2 : Rat) ^ (m + 2))⁻¹ * (1 / 2) * (64 * (4 * ((2 : Rat) ^ (m + 2) * (2 : Rat) ^ (m + 2))))
                     = 128 * (2 : Rat) ^ (m + 2) * (((2 : Rat) ^ (m + 2))⁻¹ * (2 : Rat) ^ (m + 2)) := by grind
                rw [this, Rat.inv_mul_cancel _ hne, Rat.mul_one]
              rw [hsimp]; grind
            exact Rat.le_trans hδ_tiny hstep
          grind
        by_cases hle_c' : 1 - 1 / (2 : Rat) ^ (m + 2) ≤ c'
        · exact hle_c'
        · exfalso
          have hpos1 : 0 < (1 - 1 / (2 : Rat) ^ (m + 2)) - c' := by grind
          have hpos2 : 0 < (1 - 1 / (2 : Rat) ^ (m + 2)) + c' := by
            have : 1 / (2 : Rat) ^ (m + 2) ≤ 1 := rat_div_le_of_le_mul h2m2_pos (by grind)
            grind
          have hprod : 0 < ((1 - 1 / (2 : Rat) ^ (m + 2)) - c') * ((1 - 1 / (2 : Rat) ^ (m + 2)) + c') := by
            have := rat_div_pos hpos1 (rat_inv_pos hpos2)
            rw [Rat.div_def, Rat.inv_inv] at this; exact this
          have hdiff : (1 - 1 / (2 : Rat) ^ (m + 2)) * (1 - 1 / (2 : Rat) ^ (m + 2)) - c' * c'
                     = ((1 - 1 / (2 : Rat) ^ (m + 2)) - c') * ((1 - 1 / (2 : Rat) ^ (m + 2)) + c') := by grind
          grind
    -- 2. Weierstrass telescoping bound s' ≤ (4 - 4 / 2^(k+1)) / 2^(k+1)
    have hs'_hi : s' ≤ (4 - 4 / (2 : Rat) ^ (k + 1)) / (2 : Rat) ^ (k + 1) := by
      cases k with
      | zero =>
        have h1 : (4 - 4 / (2 : Rat) ^ (0 + 1)) / (2 : Rat) ^ (0 + 1) = 1 := by
          rw [Rat.pow_succ, Rat.pow_zero]; grind
        rw [h1, hs'_def]
        apply rat_div_le_of_le_mul (by grind : 0 < 2 * c')
        have hwim1 : w.im ≤ 1 := by simpa using hws_hi
        grind
      | succ m =>
        have h2m1_pos : (0 : Rat) < (2 : Rat) ^ (m + 1) := rat_pow_pos (by decide) (m + 1)
        have h2m2_eq : (2 : Rat) ^ (m + 2) = 2 * (2 : Rat) ^ (m + 1) := by rw [Rat.pow_succ]; grind
        have h2m2_pos : (0 : Rat) < (2 : Rat) ^ (m + 2) := rat_pow_pos (by decide) (m + 2)
        have hwim : w.im ≤ (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) := by simpa using hws_hi
        rw [hs'_def]
        apply rat_div_le_of_le_mul (by grind : 0 < 2 * c')
        have hstep1 : w.im ≤ (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) := hwim
        have hkey : 4 - 4 / (2 : Rat) ^ (m + 1) ≤ (4 - 4 / (2 : Rat) ^ (m + 2)) * c' := by
          have h4div : 4 / (2 : Rat) ^ (m + 2) = 2 / (2 : Rat) ^ (m + 1) := by
            rw [h2m2_eq]; simp only [Rat.div_def]
            rw [rat_mul_inv_mul (by decide) (by grind)]; grind
          have h1div : 1 / (2 : Rat) ^ (m + 2) * 4 = 2 / (2 : Rat) ^ (m + 1) := by
            have : 1 / (2 : Rat) ^ (m + 2) * 4 = 4 / (2 : Rat) ^ (m + 2) := by simp only [Rat.div_def]; grind
            rw [this, h4div]
          have hfac_nn : 0 ≤ 4 - 4 / (2 : Rat) ^ (m + 2) := by
            have hge1 : (1 : Rat) ≤ (2 : Rat) ^ (m + 2) := rat_one_le_pow (by decide) (m + 2)
            have : 4 / (2 : Rat) ^ (m + 2) ≤ 4 := rat_div_le_of_le_mul h2m2_pos (by grind)
            grind
          have hm1 : (4 - 4 / (2 : Rat) ^ (m + 2)) * (1 - 1 / (2 : Rat) ^ (m + 2))
                   ≤ (4 - 4 / (2 : Rat) ^ (m + 2)) * c' :=
            Rat.mul_le_mul_of_nonneg_left hc'_lo hfac_nn
          have hsq_nn : 0 ≤ (4 / (2 : Rat) ^ (m + 2)) * (1 / (2 : Rat) ^ (m + 2)) :=
            Rat.mul_nonneg (rat_div_nonneg (by decide) h2m2_pos) (rat_div_nonneg (by decide) h2m2_pos)
          have hexp : (4 - 4 / (2 : Rat) ^ (m + 2)) * (1 - 1 / (2 : Rat) ^ (m + 2))
                    = 4 - 4 / (2 : Rat) ^ (m + 1) + (4 / (2 : Rat) ^ (m + 2)) * (1 / (2 : Rat) ^ (m + 2)) := by
            have ha : 4 * (1 / (2 : Rat) ^ (m + 2)) = 2 / (2 : Rat) ^ (m + 1) := by grind
            grind
          grind
        have hstep2 : (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1)
                    ≤ ((4 - 4 / (2 : Rat) ^ (m + 2)) * c') / (2 : Rat) ^ (m + 1) := by
          simp only [Rat.div_def]
          exact Rat.mul_le_mul_of_nonneg_right hkey (by have := rat_inv_pos h2m1_pos; grind)
        have hrew : ((4 - 4 / (2 : Rat) ^ (m + 2)) * c') / (2 : Rat) ^ (m + 1)
                  = (4 - 4 / (2 : Rat) ^ (m + 2)) / (2 : Rat) ^ (m + 2) * (2 * c') := by
          rw [h2m2_eq]; simp only [Rat.div_def]
          rw [rat_mul_inv_mul (by decide) (by grind)]
          have : (4 - 4 * ((2 : Rat)⁻¹ * ((2 : Rat) ^ (m + 1))⁻¹)) * ((2 : Rat)⁻¹ * ((2 : Rat) ^ (m + 1))⁻¹) * (2 * c')
               = (4 - 4 * ((2 : Rat)⁻¹ * ((2 : Rat) ^ (m + 1))⁻¹)) * c' * ((2 : Rat) ^ (m + 1))⁻¹ * ((2 : Rat)⁻¹ * 2) := by grind
          rw [this, Rat.inv_mul_cancel _ (by decide), Rat.mul_one]
        exact Rat.le_trans hstep1 (hrew ▸ hstep2)
    -- 3. Bound bnorm (z^(2^(k+1)) - i) ≤ ε via z^(2^(k+1)) = (z*z)^(2^k)
    have hpow_err : bnorm (pow z (2 ^ (k + 1)) - imI) ≤ ε := by
      have hpow_eq : pow z (2 ^ (k + 1)) = pow (z * z) (2 ^ k) := by
        rw [Nat.pow_succ, Nat.mul_comm, pow_mul, pow_two]
      rw [hpow_eq]
      have htri := bnorm_sub_trans (pow (z * z) (2 ^ k)) (pow w (2 ^ k)) imI
      have hbw : bnorm w ≤ 2 := by
        unfold bnorm
        rw [qabs_of_nonneg hw0, qabs_of_nonneg (by grind : 0 ≤ w.im)]
        have hwim1 : w.im ≤ 1 := by
          cases k with
          | zero => simpa using hws_hi
          | succ m =>
            have h1 : w.im ≤ (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) := by simpa using hws_hi
            have h2pos : (0 : Rat) < (2 : Rat) ^ (m + 1) := rat_pow_pos (by decide) (m + 1)
            have hsub : (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) ≤ 1 := by
              apply rat_div_le_of_le_mul h2pos
              have hsq : 0 ≤ ((2 : Rat) ^ (m + 1) - 2) * ((2 : Rat) ^ (m + 1) - 2) := rat_sq_nonneg _
              have h4 : 4 * (2 : Rat) ^ (m + 1) - 4 ≤ (2 : Rat) ^ (m + 1) * (2 : Rat) ^ (m + 1) := by grind
              have hdiv := rat_div_le_of_le_mul h2pos h4
              have hrew2 : (4 * (2 : Rat) ^ (m + 1) - 4) / (2 : Rat) ^ (m + 1) = 4 - 4 / (2 : Rat) ^ (m + 1) := by
                simp only [Rat.div_def]
                rw [rat_sub_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
              grind
            exact Rat.le_trans h1 hsub
        grind
      have h8δ_err : bnorm (z * z - w) ≤ 8 * δ := by
        have hw_eq : ({ re := w.re, im := w.im } : QComplex) = w := by cases w; rfl
        rw [hw_eq] at hsq_err
        have h44 : 4 * δ + 4 * δ = 8 * δ := by grind
        rw [h44] at hsq_err
        exact hsq_err
      have hbzz : bnorm (z * z) ≤ 2 := by
        have h1 : bnorm (z * z) ≤ bnorm (z * z - w) + bnorm w := by
          have heq : z * z = (z * z - w) + w :=
            ext (by change (z * z).re = ((z * z).re - w.re) + w.re; grind)
                (by change (z * z).im = ((z * z).im - w.im) + w.im; grind)
          calc bnorm (z * z) = bnorm ((z * z - w) + w) := congrArg bnorm heq
            _ ≤ bnorm (z * z - w) + bnorm w := bnorm_add_le _ _
        have hbw' : bnorm w ≤ 3 / 2 := by
          have hsq := bnorm_sq_le_two_normSq w
          have hns : normSq w ≤ 1 + δ := by
            have hle := (qabs_le_iff.mp hwnorm).2
            grind
          have hsq_lt : bnorm w * bnorm w ≤ (3 / 2 : Rat) * (3 / 2 : Rat) := by grind
          by_cases hle_w : bnorm w ≤ 3 / 2
          · exact hle_w
          · exfalso
            have ha : 0 < bnorm w - 3 / 2 := by grind
            have hb : 0 < bnorm w + 3 / 2 := by have := bnorm_nonneg w; grind
            have hc : 0 < (bnorm w - 3 / 2) * (bnorm w + 3 / 2) := by
              have := rat_div_pos ha (rat_inv_pos hb); rw [Rat.div_def, Rat.inv_inv] at this; exact this
            grind
        have h8le : 8 * δ ≤ 1 / 2 := by grind
        have hsum : bnorm (z * z - w) + bnorm w ≤ 2 := by grind
        exact Rat.le_trans h1 hsum
      have hdiff := bnorm_pow_sub_pow_le (z * z) w 2 (by decide) hbzz hbw (2 ^ k)
      have hterm1 : bnorm (pow (z * z) (2 ^ k) - pow w (2 ^ k))
                  ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) :=
        Rat.le_trans hdiff (Rat.mul_le_mul_of_nonneg_left h8δ_err
          (Rat.mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg (by decide) _)))
      have hsum_le : ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + δ ≤ δ * mult := by
        have h1 : 0 ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) :=
          Rat.mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg (by decide) _)
        have h2 : (1 : Rat) ≤ 64 * (4 : Rat) ^ (k + 2) := by grind
        have h3 : δ * (8 * ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) + 1) ≤ δ * mult :=
          Rat.mul_le_mul_of_nonneg_left (by dsimp only [mult]; grind) (by grind)
        have heq : ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + δ
                 = δ * (8 * ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) + 1) := by grind
        rw [heq]; exact h3
      have hadd_err : bnorm (pow (z * z) (2 ^ k) - pow w (2 ^ k)) + bnorm (pow w (2 ^ k) - imI)
                    ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + δ := by
        have hA := hterm1
        have hB := hwpow
        have h1 : bnorm (pow (z * z) (2 ^ k) - pow w (2 ^ k)) + bnorm (pow w (2 ^ k) - imI)
                ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + bnorm (pow w (2 ^ k) - imI) :=
          Rat.add_le_add_right.mpr hA
        have h2 : ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + bnorm (pow w (2 ^ k) - imI)
                ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) * (8 * δ) + δ :=
          Rat.add_le_add_left.mpr hB
        exact Rat.le_trans h1 h2
      exact Rat.le_trans htri (Rat.le_trans hadd_err (Rat.le_trans hsum_le hδ_le_eps))
    have hnorm_eps : qabs (normSq z - 1) ≤ ε := by
      have h1 : 8 * δ ≤ δ * mult := by
        have h2 : 8 ≤ mult := by
          have ha : 0 ≤ ((2 ^ k : Nat) : Rat) * (2 : Rat) ^ (2 ^ k) :=
            Rat.mul_nonneg (rat_natCast_nonneg _) (rat_pow_nonneg (by decide) _)
          dsimp only [mult]; grind
        have := Rat.mul_le_mul_of_nonneg_left h2 (by grind : 0 ≤ δ); grind
      exact Rat.le_trans (by unfold normSq; dsimp only [z]; grind) (Rat.le_trans h1 hδ_le_eps)
    refine ⟨z, by grind, hc'1, hs'0, hc'_lo, ?_, hnorm_eps, hpow_err⟩
    simpa [z] using hs'_hi

/-! ### 5. Lipschitz Step Bound, Dyadic Odd-Exponent Non-Degeneracy & Near-Orthogonality -/

/-- Exact Lipschitz step bound: for a dyadic root `z` of order `Q = 2^(k+2)` with `ε ≤ 1`,
    `bnorm (z - one) ≤ 25 / 2^k = 100 / Q`. -/
theorem dyadic_root_step_lipschitz {k : Nat} {z : QComplex} {ε : Rat}
    (hre0 : 0 ≤ z.re) (hre1 : z.re ≤ 1) (him0 : 0 < z.im)
    (him_hi : z.im ≤ (if k = 0 then 1 else (4 - 4 / (2 : Rat) ^ k) / (2 : Rat) ^ k))
    (hnorm : qabs (normSq z - 1) ≤ ε) (hε : ε ≤ 1 / (2 : Rat) ^ k) :
    bnorm (z - one) ≤ 25 / (2 : Rat) ^ k := by
  have h2k_pos : (0 : Rat) < (2 : Rat) ^ k := rat_pow_pos (by decide) k
  have h2k_ge1 : (1 : Rat) ≤ (2 : Rat) ^ k := rat_one_le_pow (by decide) k
  have him_le4 : z.im ≤ 4 / (2 : Rat) ^ k := by
    cases k with
    | zero =>
      rw [Rat.pow_zero]
      have h1 : z.im ≤ 1 := by simpa using him_hi
      grind
    | succ m =>
      have h1 : z.im ≤ (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) := by simpa using him_hi
      have hnn : 0 ≤ 4 / (2 : Rat) ^ (m + 1) := rat_div_nonneg (by decide) h2k_pos
      have h2 : (4 - 4 / (2 : Rat) ^ (m + 1)) / (2 : Rat) ^ (m + 1) ≤ 4 / (2 : Rat) ^ (m + 1) := by
        simp only [Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_right (by grind) (by have := rat_inv_pos h2k_pos; grind)
      exact Rat.le_trans h1 h2
  have him_sq : z.im * z.im ≤ 16 / (2 : Rat) ^ k := by
    have h1 := rat_mul_le_mul (by grind : 0 ≤ z.im) him_le4 (by grind : 0 ≤ z.im) him_le4
    have h2 : (4 / (2 : Rat) ^ k) * (4 / (2 : Rat) ^ k) ≤ 16 / (2 : Rat) ^ k := by
      simp only [Rat.div_def]
      have hinv_le1 : ((2 : Rat) ^ k)⁻¹ ≤ 1 := by
        have := rat_div_le_of_le_mul h2k_pos (a := (1 : Rat)) (c := 1) (by grind)
        rwa [Rat.div_def, Rat.one_mul] at this
      have hinv_nn : 0 ≤ ((2 : Rat) ^ k)⁻¹ := by have := rat_inv_pos h2k_pos; grind
      have hm := Rat.mul_le_mul_of_nonneg_right hinv_le1 hinv_nn
      have hrew : 4 * ((2 : Rat) ^ k)⁻¹ * (4 * ((2 : Rat) ^ k)⁻¹) = 16 * (((2 : Rat) ^ k)⁻¹ * ((2 : Rat) ^ k)⁻¹) := by grind
      rw [hrew]; grind
    exact Rat.le_trans h1 h2
  have h1mre : 1 - z.re ≤ 1 - z.re * z.re := by
    have h1 : z.re * z.re ≤ z.re * 1 := Rat.mul_le_mul_of_nonneg_left hre1 hre0
    grind
  have h1mre2 : 1 - z.re * z.re ≤ z.im * z.im + ε := by
    have := qabs_le_iff.mp hnorm; unfold normSq at this; grind
  unfold bnorm
  change qabs (z.re - 1) + qabs (z.im - 0) ≤ 25 / (2 : Rat) ^ k
  have ha1 : qabs (z.re - 1) = 1 - z.re := by
    rw [← qabs_neg]; have : -(z.re - 1) = 1 - z.re := by grind
    rw [this, qabs_of_nonneg (by grind)]
  have ha2 : qabs (z.im - 0) = z.im := by
    have : z.im - 0 = z.im := by grind
    rw [this, qabs_of_nonneg (by grind)]
  rw [ha1, ha2]
  have hsum : 16 / (2 : Rat) ^ k + 1 / (2 : Rat) ^ k + 4 / (2 : Rat) ^ k = 21 / (2 : Rat) ^ k := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]; grind
  have h21_25 : 21 / (2 : Rat) ^ k ≤ 25 / (2 : Rat) ^ k := by
    rw [Rat.div_def, Rat.div_def]
    exact Rat.mul_le_mul_of_nonneg_right (by decide) (by have := rat_inv_pos h2k_pos; grind)
  grind

/-- Every nonzero `r < 2^(k+2)` factors as `r = 2^a * u` with `u` odd and `a ≤ k + 1`. -/
theorem exists_dyadic_odd_factor : ∀ (r : Nat), 0 < r →
    ∃ a u : Nat, r = 2 ^ a * u ∧ u % 2 = 1 := by
  intro r
  induction r using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, by simp, hodd⟩
    · have hev : n % 2 = 0 := by omega
      have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨a, u, hfac, hu⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨a + 1, u, ?_, hu⟩
      have hn_eq : n = 2 * (n / 2) := by omega
      rw [hn_eq, hfac, Nat.pow_succ]; grind

/-- Exact odd power of `negOne`: `pow negOne u = negOne` for every odd `u`. -/
theorem pow_negOne_odd (u : Nat) (hu : u % 2 = 1) : pow negOne u = negOne := by
  have heq : u = 2 * (u / 2) + 1 := by omega
  rw [heq, pow_add, pow_mul, pow_one]
  have hsq : pow negOne 2 = one := by
    rw [pow_two]; exact ext (by change (-1 : Rat) * (-1) - 0 * 0 = 1; grind) (by change (-1 : Rat) * 0 + 0 * (-1) = 0; grind)
  rw [hsq, pow_one_base, one_mul]

/-- Squaring step inequality: if `bnorm w ≤ 3`, then `bnorm (w * w - one) ≤ 4 * bnorm (w - one)`. -/
theorem bnorm_sq_sub_one_le (w : QComplex) (hw : bnorm w ≤ 3) :
    bnorm (w * w - one) ≤ 4 * bnorm (w - one) := by
  have hfac : w * w - one = (w - one) * (w + one) := by
    exact ext
      (by change (w.re * w.re - w.im * w.im) - 1 = (w.re - 1) * (w.re + 1) - (w.im - 0) * (w.im + 0); grind)
      (by change (w.re * w.im + w.im * w.re) - 0 = (w.re - 1) * (w.im + 0) + (w.im - 0) * (w.re + 1); grind)
  rw [hfac]
  have h1 := bnorm_mul_le (w - one) (w + one)
  have h2 : bnorm (w + one) ≤ 4 := by
    have := bnorm_add_le w one; rw [bnorm_one] at this; grind
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (bnorm_nonneg (w - one))
  grind

/-- Iterated squaring unroll: if `bnorm (pow w (2^t)) ≤ 3` for all `t ≤ m`,
    then `bnorm (pow w (2^m) - one) ≤ 4^m * bnorm (w - one)`. -/
theorem bnorm_pow_two_pow_sub_one_le (w : QComplex) :
    ∀ m : Nat, (∀ t ≤ m, bnorm (pow w (2 ^ t)) ≤ 3) →
      bnorm (pow w (2 ^ m) - one) ≤ (4 : Rat) ^ m * bnorm (w - one) := by
  intro m
  induction m with
  | zero => intro _; rw [Nat.pow_zero, pow_one, Rat.pow_zero, Rat.one_mul]; exact Rat.le_refl
  | succ m ih =>
    intro hbd
    have hpow : pow w (2 ^ (m + 1)) = pow w (2 ^ m) * pow w (2 ^ m) := by
      rw [Nat.pow_succ, Nat.mul_two, pow_add]
    rw [hpow]
    have h1 := bnorm_sq_sub_one_le (pow w (2 ^ m)) (hbd m (Nat.le_succ m))
    have h2 := ih (fun t ht => hbd t (Nat.le_trans ht (Nat.le_succ m)))
    rw [Rat.pow_succ]
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (by decide : (0 : Rat) ≤ 4)
    grind

/-- **MASTER DYADIC ROOT-OF-UNITY ENGINE (`Q = 2^(k+2)`):**
    For EVERY `k : Nat` (`Q = 2^(k+2)`) and EVERY target rational tolerance `δ > 0`,
    there exists a rational complex primitive root `z : QComplex` satisfying simultaneously:
    1. `bnorm (pow z t) ≤ 2` and `qabs (normSq (pow z t) - 1) ≤ δ` for ALL `t ≤ 4 * Q * Q`,
    2. `bnorm (pow z Q - one) ≤ δ`,
    3. Lipschitz step: `bnorm (z - one) ≤ 100 / (Q : Rat)`,
    4. Exact near-orthogonality for EVERY `1 ≤ r < Q`:
       `normSq (sumQC Q (fun x => pow z (r * x))) ≤ δ` and `bnorm (sumQC Q (fun x => pow z (r * x))) ≤ δ`. -/
theorem exists_master_dyadic_root (k : Nat) (δ : Rat) (hδ : 0 < δ) :
    let Q := 2 ^ (k + 2)
    ∃ z : QComplex,
      (∀ t, t ≤ 4 * Q * Q → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ) ∧
      bnorm (pow z Q - one) ≤ δ ∧
      bnorm (z - one) ≤ 100 / (Q : Rat) ∧
      (∀ r, 1 ≤ r → r < Q →
        normSq (sumQC Q (fun x => pow z (r * x))) ≤ δ ∧
        bnorm (sumQC Q (fun x => pow z (r * x))) ≤ δ) := by
  intro Q
  -- Pick tiny ε > 0 driving ALL errors simultaneously below δ!
  let M : Nat := 4 * Q * Q + 4
  let Dbig : Rat := (1024 : Rat) * (M : Rat) * (4 : Rat) ^ M * (16 : Rat) ^ (k + 3)
  have hQ_pos : 0 < Q := Nat.pow_pos (by decide)
  have hM_pos : 0 < M := by omega
  have hDbig_pos : 0 < Dbig := by
    have h1 : (0 : Rat) < (M : Rat) := rat_natCast_pos hM_pos
    have h2 : (0 : Rat) < (4 : Rat) ^ M := rat_pow_pos (by decide) M
    have h3 : (0 : Rat) < (16 : Rat) ^ (k + 3) := rat_pow_pos (by decide) (k + 3)
    have h12 : 0 < (M : Rat) * (4 : Rat) ^ M := by
      have := rat_div_pos h1 (rat_inv_pos h2); rw [Rat.div_def, Rat.inv_inv] at this; exact this
    have h123 : 0 < ((M : Rat) * (4 : Rat) ^ M) * (16 : Rat) ^ (k + 3) := by
      have := rat_div_pos h12 (rat_inv_pos h3); rw [Rat.div_def, Rat.inv_inv] at this; exact this
    grind
  let δ1 : Rat := if δ ≤ 1 then δ else 1
  have hδ1_pos : 0 < δ1 := by dsimp only [δ1]; split <;> grind
  have hδ1_le : δ1 ≤ δ := by dsimp only [δ1]; split <;> grind
  have hδ1_le1 : δ1 ≤ 1 := by dsimp only [δ1]; split <;> grind
  let ε : Rat := δ1 / Dbig
  have hε_pos : 0 < ε := rat_div_pos hδ1_pos hDbig_pos
  have h4M_ge : (1 : Rat) ≤ (4 : Rat) ^ M := rat_one_le_pow (by decide) M
  have h16k_ge : (16 : Rat) ≤ (16 : Rat) ^ (k + 3) := by
    have h : (1 : Rat) ≤ (16 : Rat) ^ (k + 2) := rat_one_le_pow (by decide) (k + 2)
    rw [Rat.pow_succ]; grind
  have hM_ge4 : (4 : Rat) ≤ (M : Rat) := by
    have : 4 ≤ M := by omega
    exact Rat.natCast_le_natCast.mpr this
  have hε_le_1_over_2k : ε ≤ 1 / (2 : Rat) ^ k := by
    -- Dbig ≥ 16^(k+3) ≥ 2^k and δ1 ≤ 1
    have h2k_le_16 : (2 : Rat) ^ k ≤ (16 : Rat) ^ (k + 3) := by
      have h1 : (2 : Rat) ^ k ≤ (16 : Rat) ^ k := rat_pow_le_pow (by decide) (by decide) k
      have h2 : (16 : Rat) ^ k ≤ (16 : Rat) ^ (k + 3) := by
        rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_succ]
        have := rat_pow_nonneg (by decide : (0 : Rat) ≤ 16) k; grind
      exact Rat.le_trans h1 h2
    have hDge : (2 : Rat) ^ k ≤ Dbig := by
      have hm1 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 4) hM_ge4 (by decide : (0 : Rat) ≤ 1) h4M_ge
      have hM4M_ge4 : 4 ≤ (M : Rat) * (4 : Rat) ^ M := by grind
      have hD_ge_16 : (16 : Rat) ^ (k + 3) ≤ Dbig := by
        have h16nn := rat_pow_nonneg (by decide : (0 : Rat) ≤ 16) (k + 3)
        have hmul1 : 1 * (16 : Rat) ^ (k + 3) ≤ (1024 * ((M : Rat) * (4 : Rat) ^ M)) * (16 : Rat) ^ (k + 3) :=
          Rat.mul_le_mul_of_nonneg_right (by grind) h16nn
        have hD_eq : Dbig = (1024 * ((M : Rat) * (4 : Rat) ^ M)) * (16 : Rat) ^ (k + 3) := by dsimp only [Dbig]; grind
        rw [hD_eq]; grind
      exact Rat.le_trans h2k_le_16 hD_ge_16
    dsimp only [ε]
    apply rat_div_le_of_le_mul hDbig_pos
    have h2 : 1 / (2 : Rat) ^ k * (2 : Rat) ^ k = 1 := by
      rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel _ (by have := rat_pow_pos (by decide : (0 : Rat) < 2) k; grind)]
    have h3 : 1 / (2 : Rat) ^ k * (2 : Rat) ^ k ≤ 1 / (2 : Rat) ^ k * Dbig :=
      Rat.mul_le_mul_of_nonneg_left hDge (rat_div_nonneg (by decide) (rat_pow_pos (by decide) k))
    grind
  obtain ⟨z, hre0, hre1, him0, hre_lo, him_hi, hnorm, hpow_i⟩ := exists_dyadic_root k ε hε_pos
  -- Bound |normSq (pow z t) - 1| for all t ≤ M via Bernoulli-like induction on |u^t - 1| ≤ t * 2^t * |u - 1|
  have hpow_norm_err : ∀ t, t ≤ M → qabs (normSq (pow z t) - 1) ≤ (t : Rat) * (2 : Rat) ^ t * ε := by
    intro t ht
    rw [normSq_pow]
    have hns_le2 : normSq z ≤ 2 := by
      have := qabs_le_iff.mp hnorm
      have hε1 : ε ≤ 1 := Rat.le_trans hε_le_1_over_2k (rat_div_le_of_le_mul (rat_pow_pos (by decide) k)
        (by have h := rat_one_le_pow (x := (2 : Rat)) (by decide) k; grind))
      grind
    have hns_nn : 0 ≤ normSq z := normSq_nonneg z
    clear ht
    induction t with
    | zero => rw [Rat.pow_zero]; have : (1 : Rat) - 1 = 0 := by grind
              rw [this, qabs_zero]; simp
    | succ j ihj =>
      have hsplit : (normSq z) ^ (j + 1) - 1 = ((normSq z) ^ j - 1) * normSq z + (normSq z - 1) := by
        rw [Rat.pow_succ]; grind
      rw [hsplit]
      have h1 := qabs_add_le (((normSq z) ^ j - 1) * normSq z) (normSq z - 1)
      rw [qabs_mul, qabs_of_nonneg hns_nn] at h1
      have h2 := rat_mul_le_mul (qabs_nonneg _) ihj hns_nn hns_le2
      have h2j_ge1 : (1 : Rat) ≤ (2 : Rat) ^ (j + 1) := rat_one_le_pow (by decide) (j + 1)
      have hcast : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by rw [Rat.natCast_add]; rfl
      rw [hcast, Rat.pow_succ]
      have heps_1 : ε ≤ (2 : Rat) ^ j * 2 * ε := by
        have h2j : (1 : Rat) ≤ (2 : Rat) ^ j * 2 := by rw [← Rat.pow_succ]; exact h2j_ge1
        have := Rat.mul_le_mul_of_nonneg_right h2j (by grind : 0 ≤ ε); grind
      grind
  -- Helper: (M : Rat) * 4^M * ε ≤ δ1 / (1024 * 16^(k+3))
  have hM4M_eps : (M : Rat) * (4 : Rat) ^ M * ε ≤ δ1 / (1024 * (16 : Rat) ^ (k + 3)) := by
    dsimp only [ε, Dbig]
    simp only [Rat.div_def]
    have hposA : (0 : Rat) < 1024 * (16 : Rat) ^ (k + 3) := by grind
    have hposB : (0 : Rat) < (M : Rat) * (4 : Rat) ^ M := by
      have h1 := rat_natCast_pos hM_pos; have h2 := rat_pow_pos (by decide : (0 : Rat) < 4) M
      have := rat_div_pos h1 (rat_inv_pos h2); rw [Rat.div_def, Rat.inv_inv] at this; exact this
    have hfac : 1024 * (M : Rat) * (4 : Rat) ^ M * (16 : Rat) ^ (k + 3)
              = ((M : Rat) * (4 : Rat) ^ M) * (1024 * (16 : Rat) ^ (k + 3)) := by grind
    rw [hfac, rat_mul_inv_mul (by grind) (by grind)]
    have hrew : (M : Rat) * (4 : Rat) ^ M * (δ1 * (((M : Rat) * (4 : Rat) ^ M)⁻¹ * (1024 * (16 : Rat) ^ (k + 3))⁻¹))
              = (((M : Rat) * (4 : Rat) ^ M) * ((M : Rat) * (4 : Rat) ^ M)⁻¹) * (δ1 * (1024 * (16 : Rat) ^ (k + 3))⁻¹) := by grind
    rw [hrew, Rat.mul_inv_cancel _ (by grind), Rat.one_mul]; exact Rat.le_refl
  -- Bound normSq and bnorm for all t ≤ M
  have hbd_all : ∀ t, t ≤ M → bnorm (pow z t) ≤ 2 ∧ qabs (normSq (pow z t) - 1) ≤ δ1 / (1024 * (16 : Rat) ^ (k + 3)) := by
    intro t ht
    have h1 := hpow_norm_err t ht
    have htM : (t : Rat) ≤ (M : Rat) := Rat.natCast_le_natCast.mpr ht
    have h2t_le_4M : (2 : Rat) ^ t ≤ (4 : Rat) ^ M := by
      have ha : (2 : Rat) ^ t ≤ (4 : Rat) ^ t := rat_pow_le_pow (by decide) (by decide) t
      have hb : (4 : Rat) ^ t ≤ (4 : Rat) ^ M := rat_pow_mono_exp (by decide) ht
      exact Rat.le_trans ha hb
    have hprod : (t : Rat) * (2 : Rat) ^ t * ε ≤ (M : Rat) * (4 : Rat) ^ M * ε :=
      Rat.mul_le_mul_of_nonneg_right
        (rat_mul_le_mul (rat_natCast_nonneg t) htM (rat_pow_nonneg (by decide) t) h2t_le_4M)
        (by grind)
    have hne_err : qabs (normSq (pow z t) - 1) ≤ δ1 / (1024 * (16 : Rat) ^ (k + 3)) :=
      Rat.le_trans h1 (Rat.le_trans hprod hM4M_eps)
    have hns_le2 : normSq (pow z t) ≤ 2 := by
      have hsmall : δ1 / (1024 * (16 : Rat) ^ (k + 3)) ≤ 1 := by
        apply rat_div_le_of_le_mul (by grind); grind
      have := qabs_le_iff.mp (Rat.le_trans hne_err hsmall)
      grind
    have hbn : bnorm (pow z t) ≤ 2 := by
      have hsq := bnorm_sq_le_two_normSq (pow z t)
      by_cases hle_b : bnorm (pow z t) ≤ 2
      · exact hle_b
      · exfalso
        have ha : 0 < bnorm (pow z t) - 2 := by grind
        have hb : 0 < bnorm (pow z t) + 2 := by have := bnorm_nonneg (pow z t); grind
        have hc : 0 < (bnorm (pow z t) - 2) * (bnorm (pow z t) + 2) := by
          have := rat_div_pos ha (rat_inv_pos hb); rw [Rat.div_def, Rat.inv_inv] at this; exact this
        grind
    exact ⟨hbn, hne_err⟩
  have hMdef : M = 4 * (Q * Q) + 4 := by dsimp only [M]; rw [Nat.mul_assoc]
  have hQ_le_QQ : Q ≤ Q * Q := Nat.le_mul_self Q
  have hQ_le_M : Q ≤ M := by omega
  -- z^(Q/2) ≈ -1 and z^Q ≈ 1!
  have hQhalf : bnorm (pow z (2 ^ (k + 1)) - negOne) ≤ 4 * ε := by
    have hpow2 : pow z (2 ^ (k + 1)) = pow z (2 ^ k) * pow z (2 ^ k) := by
      rw [Nat.pow_succ, Nat.mul_two, pow_add]
    have hi2 : imI * imI = negOne := ext (by change (0 : Rat) * 0 - 1 * 1 = -1; grind) (by change (0 : Rat) * 1 + 1 * 0 = 0; grind)
    rw [hpow2, ← hi2]
    have hsub : pow z (2 ^ k) * pow z (2 ^ k) - imI * imI
              = (pow z (2 ^ k) - imI) * (pow z (2 ^ k) + imI) := by
      rw [sub_mul, mul_add, mul_add, mul_comm imI (pow z (2 ^ k))]
      exact ext (by change (pow z (2 ^ k) * pow z (2 ^ k)).re - (imI * imI).re
                         = ((pow z (2 ^ k) * pow z (2 ^ k)).re + (pow z (2 ^ k) * imI).re)
                           - ((pow z (2 ^ k) * imI).re + (imI * imI).re); grind)
                (by change (pow z (2 ^ k) * pow z (2 ^ k)).im - (imI * imI).im
                         = ((pow z (2 ^ k) * pow z (2 ^ k)).im + (pow z (2 ^ k) * imI).im)
                           - ((pow z (2 ^ k) * imI).im + (imI * imI).im); grind)
    rw [hsub]
    have h1 := bnorm_mul_le (pow z (2 ^ k) - imI) (pow z (2 ^ k) + imI)
    have h2 : bnorm (pow z (2 ^ k) + imI) ≤ 3 := by
      have ha := bnorm_add_le (pow z (2 ^ k)) imI
      have hlt : 2 ^ k ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : bnorm (pow z (2 ^ k)) ≤ 2 := (hbd_all (2 ^ k) (by omega)).1
      have hc : bnorm imI = 1 := bnorm_imI
      grind
    exact Rat.le_trans h1 (Rat.le_trans (rat_mul_le_mul (bnorm_nonneg _) hpow_i (bnorm_nonneg _) h2) (by grind))
  have hQone : bnorm (pow z Q - one) ≤ 16 * ε := by
    have hpow2 : pow z Q = pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1)) := by
      dsimp only [Q]; rw [Nat.pow_succ, Nat.mul_two, pow_add]
    have hn2 : negOne * negOne = one := ext (by change (-1 : Rat) * (-1) - 0 * 0 = 1; grind) (by change (-1 : Rat) * 0 + 0 * (-1) = 0; grind)
    rw [hpow2, ← hn2]
    have hsub : pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1)) - negOne * negOne
              = (pow z (2 ^ (k + 1)) - negOne) * (pow z (2 ^ (k + 1)) + negOne) := by
      rw [sub_mul, mul_add, mul_add, mul_comm negOne (pow z (2 ^ (k + 1)))]
      exact ext (by change (pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1))).re - (negOne * negOne).re
                         = ((pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1))).re + (pow z (2 ^ (k + 1)) * negOne).re)
                           - ((pow z (2 ^ (k + 1)) * negOne).re + (negOne * negOne).re); grind)
                (by change (pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1))).im - (negOne * negOne).im
                         = ((pow z (2 ^ (k + 1)) * pow z (2 ^ (k + 1))).im + (pow z (2 ^ (k + 1)) * negOne).im)
                           - ((pow z (2 ^ (k + 1)) * negOne).im + (negOne * negOne).im); grind)
    rw [hsub]
    have h1 := bnorm_mul_le (pow z (2 ^ (k + 1)) - negOne) (pow z (2 ^ (k + 1)) + negOne)
    have h2 : bnorm (pow z (2 ^ (k + 1)) + negOne) ≤ 3 := by
      have ha := bnorm_add_le (pow z (2 ^ (k + 1))) negOne
      have hlt : 2 ^ (k + 1) ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
      have hb : bnorm (pow z (2 ^ (k + 1))) ≤ 2 := (hbd_all (2 ^ (k + 1)) (by omega)).1
      have hc : bnorm negOne = 1 := bnorm_negOne
      grind
    exact Rat.le_trans h1 (Rat.le_trans (rat_mul_le_mul (bnorm_nonneg _) hQhalf (bnorm_nonneg _) h2) (by grind))
  have hsub_δ : δ1 / (1024 * (16 : Rat) ^ (k + 3)) ≤ δ := by
    apply rat_div_le_of_le_mul (by grind)
    have h1 : (1 : Rat) ≤ 1024 * (16 : Rat) ^ (k + 3) := by grind
    have h2 := Rat.mul_le_mul_of_nonneg_left h1 (by grind : 0 ≤ δ)
    grind
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have ⟨h1, h2⟩ := hbd_all t (by omega)
    exact ⟨h1, Rat.le_trans h2 hsub_δ⟩
  · have h16eps : 16 * ε ≤ δ := by
      have h1 : 16 * ε ≤ (M : Rat) * (4 : Rat) ^ M * ε := by
        have h4m : (4 : Rat) ≤ (4 : Rat) ^ M := by
          have := rat_pow_mono_exp (x := (4 : Rat)) (by decide) (a := 1) (b := M) (by omega)
          rwa [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] at this
        have h16 : (16 : Rat) ≤ (M : Rat) * (4 : Rat) ^ M := by
          have hm := rat_mul_le_mul (by decide) hM_ge4 (by decide) h4m
          grind
        exact Rat.mul_le_mul_of_nonneg_right h16 (by grind)
      exact Rat.le_trans h1 (Rat.le_trans hM4M_eps hsub_δ)
    exact Rat.le_trans hQone h16eps
  · have hlip := dyadic_root_step_lipschitz hre0 hre1 him0 him_hi hnorm hε_le_1_over_2k
    have hQeq : (Q : Rat) = 4 * (2 : Rat) ^ k := by
      dsimp only [Q]; rw [rat_natCast_pow, Rat.pow_succ, Rat.pow_succ]; grind
    rw [hQeq]
    have heq : 100 / (4 * (2 : Rat) ^ k) = 25 / (2 : Rat) ^ k := by
      simp only [Rat.div_def]
      have hne : (2 : Rat) ^ k ≠ 0 := by have := rat_pow_pos (by decide : (0 : Rat) < 2) k; grind
      rw [rat_mul_inv_mul (by decide) hne]; grind
    rwa [heq]
  · -- Near-orthogonality for every 1 ≤ r < Q
    intro r hr1 hrQ
    let w := pow z r
    let S := sumQC Q (fun x => pow z (r * x))
    have hS_eq : S = sumQC Q (fun x => pow w x) := by
      apply sumQC_congr; intro x _; dsimp only [w]; rw [pow_mul]
    have hgeom : (one - w) * S = one - pow w Q := by rw [hS_eq]; exact geom_sum_identity w Q
    -- Lower bound bnorm (w - one) ≥ 1 / 4^(k+1) using r = 2^a * u with u odd!
    obtain ⟨a, u, hr_fac, hu_odd⟩ := exists_dyadic_odd_factor r (by omega)
    have ha_le : a ≤ k + 1 := by
      by_cases hle : a ≤ k + 1
      · exact hle
      · exfalso
        have hge : k + 2 ≤ a := by omega
        have hpow : Q ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hge
        have hu_pos : 1 ≤ u := by omega
        have : Q ≤ r := by
          rw [hr_fac]
          have := Nat.mul_le_mul_left (2 ^ a) hu_pos; omega
        omega
    let m : Nat := (k + 1) - a
    have hm_le : m ≤ k + 1 := by omega
    have hrm_eq : r * 2 ^ m = 2 ^ (k + 1) * u := by
      rw [hr_fac, Nat.mul_assoc, Nat.mul_comm u (2 ^ m), ← Nat.mul_assoc, ← Nat.pow_add]
      have : a + m = k + 1 := by omega
      rw [this]
    -- Show bnorm (pow w (2^m) - negOne) ≤ 1/2!
    have hwm_neg1 : bnorm (pow w (2 ^ m) - negOne) ≤ 1 / 2 := by
      have h1 : pow w (2 ^ m) = pow (pow z (2 ^ (k + 1))) u := by
        dsimp only [w]; rw [← pow_mul, hrm_eq, pow_mul]
      rw [h1, ← pow_negOne_odd u hu_odd]
      have hlt2k1 : 2 ^ (k + 1) ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
      have hbd1 : bnorm (pow z (2 ^ (k + 1))) ≤ 2 := (hbd_all (2 ^ (k + 1)) (by omega)).1
      have hbd2 : bnorm negOne ≤ 2 := by rw [bnorm_negOne]; decide
      have hdiff := bnorm_pow_sub_pow_le (pow z (2 ^ (k + 1))) negOne 2 (by decide) hbd1 hbd2 u
      have hu_leQ : u ≤ Q := by
        have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
        have : u ≤ 2 ^ a * u := by
          have := Nat.mul_le_mul_right u h2a; simpa using this
        omega
      have hu_leM : u ≤ M := by omega
      have h2u_4M : (2 : Rat) ^ u ≤ (4 : Rat) ^ M := by
        have ha1 : (2 : Rat) ^ u ≤ (4 : Rat) ^ u := rat_pow_le_pow (by decide) (by decide) u
        have hb1 : (4 : Rat) ^ u ≤ (4 : Rat) ^ M := rat_pow_mono_exp (by decide) hu_leM
        exact Rat.le_trans ha1 hb1
      have hstep : (u : Rat) * (2 : Rat) ^ u * bnorm (pow z (2 ^ (k + 1)) - negOne)
                 ≤ 4 * ((M : Rat) * (4 : Rat) ^ M * ε) := by
        have hp1 := rat_mul_le_mul (rat_natCast_nonneg u) (Rat.natCast_le_natCast.mpr hu_leM)
                      (rat_pow_nonneg (by decide) u) h2u_4M
        have hp2 := rat_mul_le_mul (Rat.mul_nonneg (rat_natCast_nonneg u) (rat_pow_nonneg (by decide) u))
                      hp1 (bnorm_nonneg _) hQhalf
        grind
      have hsmall : 4 * (δ1 / (1024 * (16 : Rat) ^ (k + 3))) ≤ 1 / 2 := by
        have h1 : δ1 / (1024 * (16 : Rat) ^ (k + 3)) ≤ 1 / 16 := by
          apply rat_div_le_of_le_mul (by grind); grind
        grind
      exact Rat.le_trans hdiff (Rat.le_trans hstep (Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hM4M_eps (by decide)) hsmall))
    -- Therefore bnorm (pow w (2^m) - one) ≥ 2 - 1/2 = 3/2 ≥ 1!
    have hwm_one : 1 ≤ bnorm (pow w (2 ^ m) - one) := by
      have htri := bnorm_sub_trans negOne (pow w (2 ^ m)) one
      have h2 : bnorm (negOne - one) = 2 := by
        unfold bnorm; change qabs (-1 - 1) + qabs (0 - 0) = 2; unfold qabs; grind
      rw [bnorm_sub_comm negOne (pow w (2 ^ m))] at htri
      grind
    -- Unroll squaring m ≤ k + 1 times: 1 ≤ 4^m * bnorm (w - one) ≤ 4^(k+1) * bnorm (w - one)!
    have hbd_wt : ∀ t ≤ m, bnorm (pow w (2 ^ t)) ≤ 3 := by
      intro t ht
      dsimp only [w]; rw [← pow_mul]
      have hrt : r * 2 ^ t ≤ M := by
        have hle : r * 2 ^ t ≤ r * 2 ^ m := Nat.mul_le_mul_left r (Nat.pow_le_pow_right (by decide) ht)
        have hrm_le : 2 ^ (k + 1) * u ≤ Q * Q := by
          have h1 : 2 ^ (k + 1) ≤ Q := Nat.pow_le_pow_right (by decide) (by omega)
          have h2 : u ≤ Q := by
            have h2a : 1 ≤ 2 ^ a := Nat.pow_pos (by decide)
            have := Nat.mul_le_mul_right u h2a; omega
          exact Nat.mul_le_mul h1 h2
        omega
      have := (hbd_all (r * 2 ^ t) hrt).1; grind
    have hunroll := bnorm_pow_two_pow_sub_one_le w m hbd_wt
    have h4m_le : (4 : Rat) ^ m ≤ (4 : Rat) ^ (k + 1) := rat_pow_mono_exp (by decide) hm_le
    have hw_gap : 1 ≤ (4 : Rat) ^ (k + 1) * bnorm (one - w) := by
      rw [bnorm_sub_comm one w]
      have h1 := Rat.mul_le_mul_of_nonneg_right h4m_le (bnorm_nonneg (w - one))
      grind
    -- Square to get normSq (one - w) ≥ 1 / (2 * 16^(k+1))!
    have h16_eq : (16 : Rat) ^ (k + 1) = (4 : Rat) ^ (k + 1) * (4 : Rat) ^ (k + 1) := by
      have hsq16 : ∀ n : Nat, (16 : Rat) ^ n = (4 : Rat) ^ n * (4 : Rat) ^ n := by
        intro n; induction n with
        | zero => rw [Rat.pow_zero, Rat.pow_zero]; grind
        | succ j ihj => rw [Rat.pow_succ, Rat.pow_succ, ihj]; grind
      exact hsq16 (k + 1)
    have hns_gap : 1 ≤ 2 * (16 : Rat) ^ (k + 1) * normSq (one - w) := by
      have hsq1 := rat_mul_le_mul (by decide : (0 : Rat) ≤ 1) hw_gap (by decide : (0 : Rat) ≤ 1) hw_gap
      have hsq2 := bnorm_sq_le_two_normSq (one - w)
      have h4sq_nn : 0 ≤ (4 : Rat) ^ (k + 1) * (4 : Rat) ^ (k + 1) :=
        Rat.mul_nonneg (rat_pow_nonneg (by decide) _) (rat_pow_nonneg (by decide) _)
      have h3 := Rat.mul_le_mul_of_nonneg_left hsq2 h4sq_nn
      rw [h16_eq]; grind
    -- Upper bound bnorm (one - pow w Q) = bnorm (pow (pow z Q) r - one) ≤ 16 * r * 2^r * ε
    have hnum_err : bnorm (one - pow w Q) ≤ 16 * ((M : Rat) * (4 : Rat) ^ M * ε) := by
      rw [bnorm_sub_comm one (pow w Q)]
      have heq : pow w Q = pow (pow z Q) r := by dsimp only [w]; rw [← pow_mul, Nat.mul_comm, pow_mul]
      rw [heq]
      have hbdzQ : bnorm (pow z Q) ≤ 2 := (hbd_all Q hQ_le_M).1
      have hdiff := bnorm_pow_sub_one_le (pow z Q) r hbdzQ
      have hr_leM : r ≤ M := by omega
      have h2r_4M : (2 : Rat) ^ r ≤ (4 : Rat) ^ M := by
        have ha1 : (2 : Rat) ^ r ≤ (4 : Rat) ^ r := rat_pow_le_pow (by decide) (by decide) r
        have hb1 : (4 : Rat) ^ r ≤ (4 : Rat) ^ M := rat_pow_mono_exp (by decide) hr_leM
        exact Rat.le_trans ha1 hb1
      have hp1 := rat_mul_le_mul (rat_natCast_nonneg r) (Rat.natCast_le_natCast.mpr hr_leM)
                    (rat_pow_nonneg (by decide) r) h2r_4M
      have hp2 := rat_mul_le_mul (Rat.mul_nonneg (rat_natCast_nonneg r) (rat_pow_nonneg (by decide) r))
                    hp1 (bnorm_nonneg _) hQone
      exact Rat.le_trans hdiff (by grind)
    have hnum_tiny : bnorm (one - pow w Q) ≤ δ1 / (64 * (16 : Rat) ^ (k + 3)) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hM4M_eps (by decide : (0 : Rat) ≤ 16)
      have h2 : 16 * (δ1 / (1024 * (16 : Rat) ^ (k + 3))) = δ1 / (64 * (16 : Rat) ^ (k + 3)) := by
        simp only [Rat.div_def]
        have hpos : (0 : Rat) < (16 : Rat) ^ (k + 3) := rat_pow_pos (by decide) (k + 3)
        have hfac1 : 1024 * (16 : Rat) ^ (k + 3) = 16 * (64 * (16 : Rat) ^ (k + 3)) := by grind
        rw [hfac1, rat_mul_inv_mul (by decide) (by grind)]
        have : 16 * (δ1 * ((16 : Rat)⁻¹ * (64 * (16 : Rat) ^ (k + 3))⁻¹))
             = (16 * (16 : Rat)⁻¹) * (δ1 * (64 * (16 : Rat) ^ (k + 3))⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel _ (by decide), Rat.one_mul]
      exact Rat.le_trans hnum_err (h2 ▸ h1)
    -- Combine: normSq S ≤ 2 * 16^(k+1) * normSq (one - pow w Q) ≤ 2 * 16^(k+1) * bnorm(one - pow w Q)^2
    have hns_S : normSq S ≤ (δ1 * δ1) / 2 := by
      have h1 : normSq S ≤ 2 * (16 : Rat) ^ (k + 1) * normSq (one - w) * normSq S := by
        have := Rat.mul_le_mul_of_nonneg_right hns_gap (normSq_nonneg S); grind
      have h2 : normSq (one - w) * normSq S = normSq (one - pow w Q) := by
        rw [← normSq_mul, hgeom]
      have h3 : normSq (one - pow w Q) ≤ (δ1 / (64 * (16 : Rat) ^ (k + 3))) * (δ1 / (64 * (16 : Rat) ^ (k + 3))) :=
        Rat.le_trans (normSq_le_bnorm_sq _)
          (rat_mul_le_mul (bnorm_nonneg _) hnum_tiny (bnorm_nonneg _) hnum_tiny)
      have h16_le : (16 : Rat) ^ (k + 1) ≤ (16 : Rat) ^ (k + 3) :=
        rat_pow_mono_exp (by decide) (by omega)
      have h16_ge1 : (1 : Rat) ≤ (16 : Rat) ^ (k + 3) := by grind
      have hden_pos : (0 : Rat) < 64 * (16 : Rat) ^ (k + 3) := by grind
      have hratio : 2 * (16 : Rat) ^ (k + 1) * (δ1 / (64 * (16 : Rat) ^ (k + 3))) * (δ1 / (64 * (16 : Rat) ^ (k + 3)))
                  ≤ (δ1 * δ1) / 2 := by
        have h16k1_nn : 0 ≤ (16 : Rat) ^ (k + 1) := rat_pow_nonneg (by decide) (k + 1)
        have hstep : 2 * (16 : Rat) ^ (k + 1) / (64 * (16 : Rat) ^ (k + 3)) ≤ 1 / 2 := by
          apply rat_div_le_of_le_mul hden_pos
          have h1 : 2 * (16 : Rat) ^ (k + 1) ≤ 32 * (16 : Rat) ^ (k + 3) := by grind
          have h2 : (1 / 2 : Rat) * (64 * (16 : Rat) ^ (k + 3)) = 32 * (16 : Rat) ^ (k + 3) := by grind
          rw [h2]; exact h1
        have hstep2 : 1 / (64 * (16 : Rat) ^ (k + 3)) ≤ 1 := by
          apply rat_div_le_of_le_mul hden_pos; grind
        have hrew : 2 * (16 : Rat) ^ (k + 1) * (δ1 / (64 * (16 : Rat) ^ (k + 3))) * (δ1 / (64 * (16 : Rat) ^ (k + 3)))
                  = (2 * (16 : Rat) ^ (k + 1) / (64 * (16 : Rat) ^ (k + 3))) * (1 / (64 * (16 : Rat) ^ (k + 3))) * (δ1 * δ1) := by
          simp only [Rat.div_def]; grind
        rw [hrew]
        have hm := rat_mul_le_mul (rat_div_nonneg (by grind) hden_pos)
                     hstep (rat_div_nonneg (by decide) hden_pos) hstep2
        have hdd_nn : 0 ≤ δ1 * δ1 := Rat.mul_nonneg (by grind) (by grind)
        have hm2 := Rat.mul_le_mul_of_nonneg_right hm hdd_nn
        have hhalf : ((1 : Rat) / 2 * 1) * (δ1 * δ1) = (δ1 * δ1) / 2 := by simp only [Rat.div_def]; grind
        rwa [hhalf] at hm2
      have h4 : 2 * (16 : Rat) ^ (k + 1) * normSq (one - pow w Q)
              ≤ 2 * (16 : Rat) ^ (k + 1) * ((δ1 / (64 * (16 : Rat) ^ (k + 3))) * (δ1 / (64 * (16 : Rat) ^ (k + 3)))) :=
        Rat.mul_le_mul_of_nonneg_left h3 (by have := rat_pow_nonneg (by decide : (0 : Rat) ≤ 16) (k + 1); grind)
      rw [Rat.mul_assoc] at h1; rw [h2] at h1
      exact Rat.le_trans h1 (Rat.le_trans h4 (by grind))
    have hns_le_δ : normSq S ≤ δ := by
      have hsq : δ1 * δ1 ≤ δ1 := by
        have := Rat.mul_le_mul_of_nonneg_left hδ1_le1 (by grind : 0 ≤ δ1); grind
      grind
    have hbn_le_δ : bnorm S ≤ δ := by
      have hsq := bnorm_sq_le_two_normSq S
      have hsq2 : bnorm S * bnorm S ≤ δ1 * δ1 := by grind
      have hle1 : bnorm S ≤ δ1 := by
        by_cases hle_s : bnorm S ≤ δ1
        · exact hle_s
        · exfalso
          have ha : 0 < bnorm S - δ1 := by grind
          have hb : 0 < bnorm S + δ1 := by have := bnorm_nonneg S; grind
          have hc : 0 < (bnorm S - δ1) * (bnorm S + δ1) := by
            have := rat_div_pos ha (rat_inv_pos hb); rw [Rat.div_def, Rat.inv_inv] at this; exact this
          grind
      exact Rat.le_trans hle1 hδ1_le
    exact ⟨hns_le_δ, hbn_le_δ⟩

end QComplex

end RothFrontier.QTrig
