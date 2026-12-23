/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Zero-Mathlib finite-sum, bijection-invariance, Bézout modular inverse,
Cauchy–Schwarz, Jensen 2^k, and pure-integer Weighted AM–GM toolkit
(`FinSumCore`) powering Campaign v66.0.

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib.
-/

namespace RothFrontier.FinSumCore

/-- Finite integer sum `∑_{i=0}^{N-1} f i`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

/-- Finite natural sum `∑_{i=0}^{N-1} f i`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- Finite natural product `∏_{i=0}^{N-1} f i`. -/
def prodNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, f => prodNat n f * f n

theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul_neg] using hmul

theorem sumFin_zero (N : Nat) : sumFin N (fun _ => 0) = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [sumFin, ih]

theorem sumFin_add (N : Nat) (f g : Nat → Int) :
    sumFin N (fun i => f i + g i) = sumFin N f + sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub (N : Nat) (f g : Nat → Int) :
    sumFin N (fun i => f i - g i) = sumFin N f - sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_neg (N : Nat) (f : Nat → Int) :
    sumFin N (fun i => -f i) = -sumFin N f := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (N : Nat) (c : Int) (f : Nat → Int) :
    sumFin N (fun i => c * f i) = c * sumFin N f := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (N : Nat) (f : Nat → Int) (c : Int) :
    sumFin N (fun i => f i * c) = sumFin N f * c := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_const (N : Nat) (c : Int) :
    sumFin N (fun _ => c) = (N : Int) * c := by
  induction N with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin, ih]
    rw [Int.natCast_add, Int.add_mul, Int.natCast_one, Int.one_mul]

theorem sumFin_congr (N : Nat) (f g : Nat → Int) (h : ∀ i, i < N → f i = g i) :
    sumFin N f = sumFin N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sumFin_nonneg (N : Nat) (f : Nat → Int) (h : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ sumFin N f := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumFin_le (N : Nat) (f g : Nat → Int) (h : ∀ i, i < N → f i ≤ g i) :
    sumFin N f ≤ sumFin N g := by
  induction N with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFin]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h n (by omega)
    omega

theorem sumFin_swap (M N : Nat) (F : Nat → Nat → Int) :
    sumFin M (fun i => sumFin N (fun j => F i j)) =
    sumFin N (fun j => sumFin M (fun i => F i j)) := by
  induction M with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_zero N
  | succ m ih =>
    simp only [sumFin, ih]
    rw [← sumFin_add]

theorem sumFin_mul_sumFin (M N : Nat) (f g : Nat → Int) :
    sumFin M f * sumFin N g = sumFin M (fun i => sumFin N (fun j => f i * g j)) := by
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro i _
  rw [sumFin_mul_left]

theorem sumFin_ite_eq (N k : Nat) (hk : k < N) (v : Int) :
    sumFin N (fun i => if i = k then v else 0) = v := by
  induction N with
  | zero => omega
  | succ n ih =>
    simp only [sumFin]
    by_cases hkn : k = n
    · subst hkn
      have h0 : sumFin k (fun i => if i = k then v else 0) = 0 := by
        rw [sumFin_congr k _ (fun _ => 0) (fun i hi => by simp [Nat.ne_of_lt hi])]
        exact sumFin_zero k
      simp [h0]
    · have hlt : k < n := by omega
      have hne : n ≠ k := fun h => hkn h.symm
      simp [hne, ih hlt]

theorem sumFin_ite_eq_symm (N k : Nat) (hk : k < N) (v : Int) :
    sumFin N (fun i => if k = i then v else 0) = v := by
  rw [sumFin_congr N _ (fun i => if i = k then v else 0) (fun i _ => by
    by_cases h : i = k
    · subst h; simp
    · have h2 : k ≠ i := fun e => h e.symm
      simp [h, h2])]
  exact sumFin_ite_eq N k hk v

/-- **Exact Bijection Invariance for `sumFin` (indicator-swap proof, zero `List.Perm`):** -/
theorem sumFin_bijection (N : Nat) (σ τ : Nat → Nat)
    (hσ : ∀ i, i < N → σ i < N)
    (hτ : ∀ j, j < N → τ j < N)
    (hτσ : ∀ i, i < N → τ (σ i) = i)
    (hστ : ∀ j, j < N → σ (τ j) = j)
    (f : Nat → Int) :
    sumFin N (fun i => f (σ i)) = sumFin N f := by
  calc sumFin N (fun i => f (σ i))
      = sumFin N (fun i => sumFin N (fun j => if σ i = j then f j else 0)) := by
          apply sumFin_congr; intro i hi
          rw [sumFin_congr N _ (fun j => if j = σ i then f (σ i) else 0) (fun j _ => by
            by_cases h : j = σ i
            · subst h; simp
            · have h2 : σ i ≠ j := fun e => h e.symm
              simp [h, h2])]
          exact (sumFin_ite_eq N (σ i) (hσ i hi) (f (σ i))).symm
    _ = sumFin N (fun j => sumFin N (fun i => if σ i = j then f j else 0)) := sumFin_swap N N _
    _ = sumFin N (fun j => sumFin N (fun i => if i = τ j then f j else 0)) := by
          apply sumFin_congr; intro j hj
          apply sumFin_congr; intro i hi
          by_cases h : i = τ j
          · simp only [h, hστ j hj, ↓reduceIte]
          · have h2 : σ i ≠ j := fun e => h (by rw [← e, hτσ i hi])
            simp only [h, h2, ↓reduceIte]
    _ = sumFin N f := by
          apply sumFin_congr; intro j hj
          exact sumFin_ite_eq N (τ j) (hτ j hj) (f j)

/-- Exact cyclic shift invariance mod `N`. -/
theorem sumFin_shift_mod (N a : Nat) (hN : 0 < N) (f : Nat → Int) :
    sumFin N (fun x => f ((x + a) % N)) = sumFin N f := by
  let s := a % N
  have hs : s < N := Nat.mod_lt a hN
  refine sumFin_bijection N (fun x => (x + a) % N) (fun y => (y + (N - s)) % N) ?_ ?_ ?_ ?_ f
  · intro i _; exact Nat.mod_lt _ hN
  · intro j _; exact Nat.mod_lt _ hN
  · intro i hi
    have hq : a = N * (a / N) + s := (Nat.div_add_mod a N).symm
    have _htot : True := trivial
    have h1 : ((i + a) % N + (N - s)) % N = (i + a + (N - s)) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : i + a + (N - s) = i + N * (a / N + 1) := by
      have : a + (N - s) = N * (a / N) + N := by omega
      have : N * (a / N) + N = N * (a / N + 1) := by rw [Nat.mul_succ]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  · intro j hj
    have hq : a = N * (a / N) + s := (Nat.div_add_mod a N).symm
    have h1 : ((j + (N - s)) % N + a) % N = (j + (N - s) + a) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : j + (N - s) + a = j + N * (a / N + 1) := by
      have : (N - s) + a = N * (a / N) + N := by omega
      have : N * (a / N) + N = N * (a / N + 1) := by rw [Nat.mul_succ]
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Exact negation invariance mod `N`. -/
theorem sumFin_neg_mod (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    sumFin N (fun x => f ((N - x % N) % N)) = sumFin N f := by
  refine sumFin_bijection N (fun x => (N - x % N) % N) (fun y => (N - y % N) % N) ?_ ?_ ?_ ?_ f
  · intro i _; exact Nat.mod_lt _ hN
  · intro j _; exact Nat.mod_lt _ hN
  · intro i hi
    rw [Nat.mod_eq_of_lt hi]
    by_cases h0 : i = 0
    · subst h0; simp
    · have hlt : N - i < N := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      have heq : N - (N - i) = i := by omega
      rw [heq, Nat.mod_eq_of_lt hi]
  · intro j hj
    rw [Nat.mod_eq_of_lt hj]
    by_cases h0 : j = 0
    · subst h0; simp
    · have hlt : N - j < N := by omega
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      have heq : N - (N - j) = j := by omega
      rw [heq, Nat.mod_eq_of_lt hj]

/-- Exact coprime-scaling invariance mod `N`: whenever `c` has a modular inverse `cInv` mod `N`. -/
theorem sumFin_mul_unit_mod (N c cInv : Nat) (hN : 0 < N)
    (hinv : (c * cInv) % N = 1 % N) (f : Nat → Int) :
    sumFin N (fun x => f ((c * x) % N)) = sumFin N f := by
  refine sumFin_bijection N (fun x => (c * x) % N) (fun y => (cInv * y) % N) ?_ ?_ ?_ ?_ f
  · intro i _; exact Nat.mod_lt _ hN
  · intro j _; exact Nat.mod_lt _ hN
  · intro i hi
    calc (cInv * ((c * i) % N)) % N
        = (cInv * (c * i)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((c * cInv) * i) % N := by rw [← Nat.mul_assoc, Nat.mul_comm cInv c]
      _ = (((c * cInv) % N) * (i % N)) % N := Nat.mul_mod _ _ _
      _ = ((1 % N) * (i % N)) % N := by rw [hinv]
      _ = (1 * i) % N := (Nat.mul_mod 1 i N).symm
      _ = i := by rw [Nat.one_mul, Nat.mod_eq_of_lt hi]
  · intro j hj
    calc (c * ((cInv * j) % N)) % N
        = (c * (cInv * j)) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((c * cInv) * j) % N := by rw [← Nat.mul_assoc]
      _ = (((c * cInv) % N) * (j % N)) % N := Nat.mul_mod _ _ _
      _ = ((1 % N) * (j % N)) % N := by rw [hinv]
      _ = (1 * j) % N := (Nat.mul_mod 1 j N).symm
      _ = j := by rw [Nat.one_mul, Nat.mod_eq_of_lt hj]

/-- Self-contained zero-Mathlib Extended Euclidean Algorithm returning Bézout coefficients `(u, v)`. -/
def extGcd (a b : Nat) : Int × Int :=
  if _hb : b = 0 then
    (1, 0)
  else
    let (u, v) := extGcd b (a % b)
    (v, u - ((a / b : Nat) : Int) * v)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero _hb)

/-- Exact Bézout identity proved by well-founded recursion: `a * u + b * v = gcd a b`. -/
theorem extGcd_bezout (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  by_cases hb : b = 0
  · subst hb
    simp [extGcd]
  · have _hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
    have ih := extGcd_bezout b (a % b)
    rw [extGcd]
    simp only [hb, ↓reduceDIte]
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have h := (Nat.div_add_mod a b).symm
      have hcast : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := congrArg Int.ofNat h
      simpa [Int.natCast_add, Int.natCast_mul] using hcast
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hmul : (a : Int) * (extGcd b (a % b)).2 +
        (b : Int) * ((extGcd b (a % b)).1 - ((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
        (b : Int) * (extGcd b (a % b)).1 + ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
      rw [Int.mul_sub, ← Int.mul_assoc]
      have ha : (a : Int) * (extGcd b (a % b)).2 =
          (b : Int) * ((a / b : Nat) : Int) * (extGcd b (a % b)).2 +
          ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
        rw [hdiv, Int.add_mul]
      rw [ha]; omega
    exact hmul
termination_by b

/-- Existence of a modular inverse whenever `Nat.gcd c N = 1` (zero Mathlib). -/
theorem exists_mod_inv_of_gcd_eq_one (c N : Nat) (hN : 0 < N) (hg : Nat.gcd c N = 1) :
    ∃ cInv : Nat, (c * cInv) % N = 1 % N := by
  have hbez := extGcd_bezout c N
  rw [hg] at hbez
  let u := (extGcd c N).1
  let v := (extGcd c N).2
  let r : Int := u % (N : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg u (by omega)
  let cInv : Nat := Int.toNat r
  have hcInv : (cInv : Int) = r := Int.toNat_of_nonneg hr0
  refine ⟨cInv, ?_⟩
  have hmod : ((c : Int) * (cInv : Int)) % (N : Int) = (1 : Int) % (N : Int) := by
    calc ((c : Int) * (cInv : Int)) % (N : Int)
        = ((c : Int) * (u % (N : Int))) % (N : Int) := by rw [hcInv]
      _ = ((c : Int) * u) % (N : Int) := by rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
      _ = ((c : Int) * u + (N : Int) * v) % (N : Int) := by
            rw [Int.add_mul_emod_self_left]
      _ = (1 : Int) % (N : Int) := by rw [hbez]; rfl
  have hcast : (((c * cInv) % N : Nat) : Int) = ((1 % N : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_emod]
    exact hmod
  exact Int.ofNat.inj hcast

/-- **Exact Lagrange-Identity Cauchy–Schwarz Inequality (`sumFin`):**
    `(∑ f i * g i)^2 ≤ (∑ f i^2) * (∑ g i^2)` for all `N` and `f, g : Nat → Int`. -/
theorem sumFin_cauchy_schwarz (N : Nat) (f g : Nat → Int) :
    (sumFin N (fun i => f i * g i)) ^ 2 ≤
    sumFin N (fun i => f i * f i) * sumFin N (fun i => g i * g i) := by
  have hlag : 0 ≤ sumFin N (fun i => sumFin N (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) := by
    apply sumFin_nonneg; intro i _
    apply sumFin_nonneg; intro j _
    exact int_mul_self_nonneg _
  have hexpand :
      sumFin N (fun i => sumFin N (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
      2 * (sumFin N (fun i => f i * f i) * sumFin N (fun j => g j * g j)) -
      2 * (sumFin N (fun i => f i * g i) * sumFin N (fun j => f j * g j)) := by
    have hpt : ∀ i j,
        (f i * g j - f j * g i) * (f i * g j - f j * g i) =
        ((f i * f i) * (g j * g j) + (g i * g i) * (f j * f j)) -
        2 * ((f i * g i) * (f j * g j)) := by
      intro i j
      have h1 : (f i * g j - f j * g i) * (f i * g j - f j * g i) =
          (f i * g j) * (f i * g j) - (f i * g j) * (f j * g i) -
          (f j * g i) * (f i * g j) + (f j * g i) * (f j * g i) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
      have h2 : (f i * g j) * (f i * g j) = (f i * f i) * (g j * g j) := by
        rw [Int.mul_assoc, Int.mul_left_comm (g j) (f i) (g j), ← Int.mul_assoc]
      have h3 : (f j * g i) * (f j * g i) = (g i * g i) * (f j * f j) := by
        rw [Int.mul_comm (f j) (g i), Int.mul_assoc, Int.mul_left_comm (f j) (g i) (f j), ← Int.mul_assoc]
      have h4 : (f i * g j) * (f j * g i) = (f i * g i) * (f j * g j) := by
        calc (f i * g j) * (f j * g i)
            = f i * (g j * (f j * g i)) := Int.mul_assoc _ _ _
          _ = f i * (g i * (f j * g j)) := by
                congr 1
                rw [Int.mul_comm (f j) (g i), ← Int.mul_assoc, Int.mul_comm (g j) (g i), Int.mul_assoc, Int.mul_comm (g j) (f j)]
          _ = (f i * g i) * (f j * g j) := (Int.mul_assoc _ _ _).symm
      have h5 : (f j * g i) * (f i * g j) = (f i * g i) * (f j * g j) := by
        rw [Int.mul_comm, h4]
      rw [h1, h2, h3, h4, h5]; omega
    have hcongr :
        sumFin N (fun i => sumFin N (fun j => (f i * g j - f j * g i) * (f i * g j - f j * g i))) =
        sumFin N (fun i => sumFin N (fun j => ((f i * f i) * (g j * g j) + (g i * g i) * (f j * f j)) -
          2 * ((f i * g i) * (f j * g j)))) := by
      apply sumFin_congr; intro i _; apply sumFin_congr; intro j _; exact hpt i j
    rw [hcongr]
    simp only [sumFin_sub, sumFin_add, sumFin_mul_left]
    simp only [sumFin_mul_right]
    rw [Int.mul_comm (sumFin N (fun i => g i * g i)) (sumFin N (fun j => f j * f j))]
    omega
  rw [hexpand] at hlag
  have hsq : (sumFin N (fun i => f i * g i)) ^ 2 =
      sumFin N (fun i => f i * g i) * sumFin N (fun i => f i * g i) := by
    rw [Int.pow_succ, Int.pow_one]
  rw [hsq]
  omega

/-- Exact integer Jensen inequality: `(∑ f i)^2 ≤ N * ∑ (f i)^2`. -/
theorem sumFin_jensen_sq (N : Nat) (f : Nat → Int) :
    (sumFin N f) ^ 2 ≤ (N : Int) * sumFin N (fun i => f i * f i) := by
  have hcs := sumFin_cauchy_schwarz N (fun _ => 1) f
  have h1 : sumFin N (fun i => (1 : Int) * f i) = sumFin N f :=
    sumFin_congr N _ _ (fun i _ => Int.one_mul (f i))
  have h2 : sumFin N (fun _ => (1 : Int) * 1) = (N : Int) := by
    have := sumFin_const N 1
    simp only [Int.mul_one] at this
    exact this
  rw [h1, h2] at hcs
  exact hcs

/-- Bound on squares when `|f i| ≤ M` (`-M ≤ f i ≤ M` and `0 ≤ M`). -/
theorem sq_le_of_abs_le {x M : Int} (hlo : -M ≤ x) (hhi : x ≤ M) : x * x ≤ M * M := by
  have h1 : 0 ≤ (M - x) * (M + x) := Int.mul_nonneg (by omega) (by omega)
  have h2 : (M - x) * (M + x) = M * M - x * x := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm x M]; omega
  omega

theorem sumFin_sq_le_of_bound (N : Nat) (f : Nat → Int) (M : Int)
    (hM : ∀ i, i < N → -M ≤ f i ∧ f i ≤ M) :
    sumFin N (fun i => f i * f i) ≤ (N : Int) * (M * M) := by
  calc sumFin N (fun i => f i * f i)
      ≤ sumFin N (fun _ => M * M) := sumFin_le N _ _ (fun i hi => sq_le_of_abs_le (hM i hi).1 (hM i hi).2)
    _ = (N : Int) * (M * M) := sumFin_const N (M * M)

/-- Helper: squaring preserves `≤` on non-negative integers. -/
theorem int_sq_le_sq {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have hb : 0 ≤ b := Int.le_trans ha hab
  rw [Int.pow_succ, Int.pow_one, Int.pow_succ, Int.pow_one]
  exact Int.mul_le_mul hab hab ha hb

/-- Exact `2^k`-th power Jensen inequality for non-negative `f`. -/
theorem sumFin_jensen_pow2_nonneg (N : Nat) (k : Nat) (f : Nat → Int)
    (hf : ∀ i, i < N → 0 ≤ f i) :
    (sumFin N f) ^ (2 ^ k) ≤ (N : Int) ^ (2 ^ k - 1) * sumFin N (fun i => (f i) ^ (2 ^ k)) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.sub_self, Int.pow_zero, Int.one_mul, Int.pow_one]
    exact Int.le_refl _
  | succ k ih =>
    have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    have hsum0 : 0 ≤ sumFin N f := sumFin_nonneg N f hf
    have hpow0 : 0 ≤ (sumFin N f) ^ (2 ^ k) := Int.pow_nonneg hsum0
    have hsq1 : ((sumFin N f) ^ (2 ^ k)) ^ 2 ≤
        ((N : Int) ^ (2 ^ k - 1) * sumFin N (fun i => (f i) ^ (2 ^ k))) ^ 2 :=
      int_sq_le_sq hpow0 ih
    have hsq2 : (sumFin N (fun i => (f i) ^ (2 ^ k))) ^ 2 ≤
        (N : Int) * sumFin N (fun i => (f i) ^ (2 ^ k) * (f i) ^ (2 ^ k)) :=
      sumFin_jensen_sq N (fun i => (f i) ^ (2 ^ k))
    have hN0 : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
    have hNpow0 : 0 ≤ ((N : Int) ^ (2 ^ k - 1)) ^ 2 := Int.pow_nonneg (Int.pow_nonneg hN0)
    have hmul : ((N : Int) ^ (2 ^ k - 1)) ^ 2 * (sumFin N (fun i => (f i) ^ (2 ^ k))) ^ 2 ≤
        ((N : Int) ^ (2 ^ k - 1)) ^ 2 * ((N : Int) * sumFin N (fun i => (f i) ^ (2 ^ k) * (f i) ^ (2 ^ k))) :=
      Int.mul_le_mul_of_nonneg_left hsq2 hNpow0
    have h2pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hexp : 2 ^ (k + 1) - 1 = (2 ^ k - 1) * 2 + 1 := by omega
    have hNid : ((N : Int) ^ (2 ^ k - 1)) ^ 2 * (N : Int) = (N : Int) ^ (2 ^ (k + 1) - 1) := by
      rw [← Int.pow_mul, hexp, Int.pow_succ]
    have hfi : sumFin N (fun i => (f i) ^ (2 ^ k) * (f i) ^ (2 ^ k)) =
        sumFin N (fun i => (f i) ^ (2 ^ (k + 1))) := by
      apply sumFin_congr; intro i _
      rw [hpow2, Int.pow_mul, Int.pow_succ, Int.pow_one]
    calc (sumFin N f) ^ (2 ^ (k + 1))
        = ((sumFin N f) ^ (2 ^ k)) ^ 2 := by rw [hpow2, Int.pow_mul]
      _ ≤ ((N : Int) ^ (2 ^ k - 1) * sumFin N (fun i => (f i) ^ (2 ^ k))) ^ 2 := hsq1
      _ = ((N : Int) ^ (2 ^ k - 1)) ^ 2 * (sumFin N (fun i => (f i) ^ (2 ^ k))) ^ 2 := by
            rw [Int.mul_pow]
      _ ≤ ((N : Int) ^ (2 ^ k - 1)) ^ 2 * ((N : Int) * sumFin N (fun i => (f i) ^ (2 ^ k) * (f i) ^ (2 ^ k))) := hmul
      _ = (N : Int) ^ (2 ^ (k + 1) - 1) * sumFin N (fun i => (f i) ^ (2 ^ (k + 1))) := by
            rw [← Int.mul_assoc, hNid, hfi]

/-- Exact 8th-power Jensen inequality for ANY `f : Nat → Int` (arbitrary signs!). -/
theorem sumFin_jensen_pow8 (N : Nat) (f : Nat → Int) :
    (sumFin N f) ^ 8 ≤ (N : Int) ^ 7 * sumFin N (fun i => (f i) ^ 8) := by
  have h1 : (sumFin N f) ^ 2 ≤ (N : Int) * sumFin N (fun i => (f i) ^ 2) := by
    have h := sumFin_jensen_sq N f
    have hcongr : sumFin N (fun i => f i * f i) = sumFin N (fun i => (f i) ^ 2) :=
      sumFin_congr N _ _ (fun i _ => by rw [Int.pow_succ, Int.pow_one])
    rw [← hcongr]; exact h
  have hsq_nonneg : 0 ≤ (sumFin N f) ^ 2 := by
    rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg _
  have hsq2 : ((sumFin N f) ^ 2) ^ 2 ≤ ((N : Int) * sumFin N (fun i => (f i) ^ 2)) ^ 2 :=
    int_sq_le_sq hsq_nonneg h1
  have h2 : ((sumFin N f) ^ 2) ^ 4 ≤ ((N : Int) * sumFin N (fun i => (f i) ^ 2)) ^ 4 := by
    have h4 := int_sq_le_sq (Int.pow_nonneg hsq_nonneg) hsq2
    simpa [← Int.pow_mul] using h4
  have h3 := sumFin_jensen_pow2_nonneg N 2 (fun i => (f i) ^ 2) (fun i _ => by
    rw [Int.pow_succ, Int.pow_one]; exact int_mul_self_nonneg _)
  have hN4 : 0 ≤ (N : Int) ^ 4 := Int.pow_nonneg (Int.natCast_nonneg N)
  have h4 : (N : Int) ^ 4 * (sumFin N (fun i => (f i) ^ 2)) ^ 4 ≤
      (N : Int) ^ 4 * ((N : Int) ^ 3 * sumFin N (fun i => ((f i) ^ 2) ^ 4)) :=
    Int.mul_le_mul_of_nonneg_left h3 hN4
  have hcongr8 : sumFin N (fun i => ((f i) ^ 2) ^ 4) = sumFin N (fun i => (f i) ^ 8) :=
    sumFin_congr N _ _ (fun i _ => by rw [← Int.pow_mul])
  calc (sumFin N f) ^ 8
      = ((sumFin N f) ^ 2) ^ 4 := by rw [← Int.pow_mul]
    _ ≤ ((N : Int) * sumFin N (fun i => (f i) ^ 2)) ^ 4 := h2
    _ = (N : Int) ^ 4 * (sumFin N (fun i => (f i) ^ 2)) ^ 4 := by rw [Int.mul_pow]
    _ ≤ (N : Int) ^ 4 * ((N : Int) ^ 3 * sumFin N (fun i => ((f i) ^ 2) ^ 4)) := h4
    _ = (N : Int) ^ 7 * sumFin N (fun i => (f i) ^ 8) := by
          rw [← Int.mul_assoc, ← Int.pow_add, hcongr8]

/-! ### Exact Pure-Integer Bernoulli & Unweighted / Weighted AM–GM Inequality -/

/-- **Pure-Integer Bernoulli Inequality:** For all `a ≥ 0`, `a + b ≥ 0`, and `n : Nat`,
    `a^(n+1) + (n+1) * a^n * b ≤ (a + b)^(n+1)`. -/
theorem int_bernoulli (a b : Int) (ha : 0 ≤ a) (hab : 0 ≤ a + b) (n : Nat) :
    a ^ (n + 1) + ((n + 1 : Nat) : Int) * a ^ n * b ≤ (a + b) ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [Int.pow_zero, Int.pow_one, Int.mul_one, Int.one_mul, Nat.zero_add, Int.natCast_one]
    exact Int.le_refl _
  | succ k ih =>
    have hmul : (a + b) * (a ^ (k + 1) + ((k + 1 : Nat) : Int) * a ^ k * b) ≤
        (a + b) * (a + b) ^ (k + 1) := Int.mul_le_mul_of_nonneg_left ih hab
    have hpow : (a + b) * (a + b) ^ (k + 1) = (a + b) ^ (k + 2) := by
      rw [Int.pow_succ (a + b) (k + 1), Int.mul_comm]
    have hnonneg : 0 ≤ ((k + 1 : Nat) : Int) * a ^ k * (b * b) := by
      apply Int.mul_nonneg
      · exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.pow_nonneg ha)
      · exact int_mul_self_nonneg b
    have ha1 : a * a ^ (k + 1) = a ^ (k + 2) := by
      rw [Int.pow_succ a (k + 1), Int.mul_comm]
    have ha2 : a * (((k + 1 : Nat) : Int) * a ^ k * b) = ((k + 1 : Nat) : Int) * a ^ (k + 1) * b := by
      calc a * (((k + 1 : Nat) : Int) * a ^ k * b)
          = ((k + 1 : Nat) : Int) * (a ^ k * a) * b := by
              rw [Int.mul_comm a, Int.mul_assoc, Int.mul_comm b a, ← Int.mul_assoc, Int.mul_assoc ((k + 1 : Nat) : Int)]
        _ = ((k + 1 : Nat) : Int) * a ^ (k + 1) * b := by rw [← Int.pow_succ a k]
    have hb2 : b * (((k + 1 : Nat) : Int) * a ^ k * b) = ((k + 1 : Nat) : Int) * a ^ k * (b * b) := by
      rw [Int.mul_comm b, Int.mul_assoc]
    have hcast : ((k + 2 : Nat) : Int) = ((k + 1 : Nat) : Int) + 1 := by omega
    have hexp :
        (a + b) * (a ^ (k + 1) + ((k + 1 : Nat) : Int) * a ^ k * b) =
        a ^ (k + 2) + ((k + 2 : Nat) : Int) * a ^ (k + 1) * b +
        ((k + 1 : Nat) : Int) * a ^ k * (b * b) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, ha1, ha2, hb2, hcast, Int.add_mul, Int.add_mul,
          Int.one_mul, Int.mul_comm b (a ^ (k + 1))]
      omega
    have hcomb : a ^ (k + 2) + ((k + 2 : Nat) : Int) * a ^ (k + 1) * b +
        ((k + 1 : Nat) : Int) * a ^ k * (b * b) ≤ (a + b) ^ (k + 2) := by
      rw [← hexp, ← hpow]; exact hmul
    show a ^ (k + 2) + ((k + 2 : Nat) : Int) * a ^ (k + 1) * b ≤ (a + b) ^ (k + 2)
    omega

/-- **Exact Pure-Integer AM–GM Inequality over `Nat`:**
    For every `m` and every `f : Nat → Nat`,
    `m^m * ∏_{i < m} f i ≤ (∑_{i < m} f i)^m`. -/
theorem nat_am_gm (m : Nat) (f : Nat → Nat) :
    m ^ m * prodNat m f ≤ (sumNat m f) ^ m := by
  induction m with
  | zero => simp [prodNat, sumNat]
  | succ m ih =>
    cases m with
    | zero =>
      simp [prodNat, sumNat]
    | succ k =>
      let n := k + 1
      have hn : 0 < n := by omega
      let S := sumNat n f
      let P := prodNat n f
      let x := f n
      have hstep_int :
          (((n + 1) ^ (n + 1) * x * S ^ n : Nat) : Int) ≤ (((n ^ n * (x + S) ^ (n + 1) : Nat) : Int)) := by
        have hab : ((n + 1 : Nat) : Int) * (S : Int) + ((n : Int) * (x : Int) - (S : Int)) =
            (n : Int) * ((x : Int) + (S : Int)) := by
          rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_add]; omega
        have hbern := int_bernoulli (((n + 1 : Nat) : Int) * (S : Int))
          ((n : Int) * (x : Int) - (S : Int))
          (Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))
          (by
            rw [hab]
            exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
          n
        have hlhs :
            (((n + 1 : Nat) : Int) * (S : Int)) ^ (n + 1) +
            ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) * (S : Int)) ^ n * ((n : Int) * (x : Int) - (S : Int)) =
            (n : Int) * (((n + 1 : Nat) : Int) ^ (n + 1) * (x : Int) * (S : Int) ^ n) := by
          rw [Int.mul_pow, Int.mul_pow]
          have h1 : ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ (n + 1) =
              ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * (S : Int) := by
            rw [Int.pow_succ (S : Int) n, ← Int.mul_assoc]
          have h2 : ((n + 1 : Nat) : Int) * (((n + 1 : Nat) : Int) ^ n * (S : Int) ^ n) =
              ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n := by
            rw [← Int.mul_assoc, Int.mul_comm ((n + 1 : Nat) : Int) (((n + 1 : Nat) : Int) ^ n),
                ← Int.pow_succ ((n + 1 : Nat) : Int) n]
          rw [h1, h2, Int.mul_sub]
          have hcancel :
              ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * (S : Int) +
              (((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * ((n : Int) * (x : Int)) -
               ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * (S : Int)) =
              ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * ((n : Int) * (x : Int)) := by omega
          rw [hcancel]
          calc ((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * ((n : Int) * (x : Int))
              = (n : Int) * (((n + 1 : Nat) : Int) ^ (n + 1) * (S : Int) ^ n * (x : Int)) := by
                  rw [Int.mul_left_comm]
            _ = (n : Int) * (((n + 1 : Nat) : Int) ^ (n + 1) * (x : Int) * (S : Int) ^ n) := by
                  congr 1
                  rw [Int.mul_assoc, Int.mul_comm ((S : Int) ^ n) (x : Int), ← Int.mul_assoc]
        rw [hlhs, hab, Int.mul_pow] at hbern
        have hrhs : (n : Int) ^ (n + 1) * ((x : Int) + (S : Int)) ^ (n + 1) =
            (n : Int) * ((n : Int) ^ n * ((x : Int) + (S : Int)) ^ (n + 1)) := by
          rw [Int.pow_succ (n : Int) n, Int.mul_comm ((n : Int) ^ n) (n : Int), Int.mul_assoc]
        rw [hrhs] at hbern
        have hn_pos : (0 : Int) < (n : Int) := by omega
        have hcancel_n : (((n + 1 : Nat) : Int) ^ (n + 1) * (x : Int) * (S : Int) ^ n) ≤
            ((n : Int) ^ n * ((x : Int) + (S : Int)) ^ (n + 1)) :=
          Int.le_of_mul_le_mul_left hbern hn_pos
        simpa [Int.natCast_mul, Int.natCast_pow, Int.natCast_add] using hcancel_n
      have hstep : (n + 1) ^ (n + 1) * x * S ^ n ≤ n ^ n * (x + S) ^ (n + 1) :=
        Int.ofNat_le.mp hstep_int
      have hnn_pos : 0 < n ^ n := Nat.pow_pos hn
      have h1 : n ^ n * ((n + 1) ^ (n + 1) * (P * x)) =
          (n + 1) ^ (n + 1) * x * (n ^ n * P) := by
        calc n ^ n * ((n + 1) ^ (n + 1) * (P * x))
            = (n + 1) ^ (n + 1) * (n ^ n * (P * x)) := by rw [Nat.mul_left_comm]
          _ = (n + 1) ^ (n + 1) * ((n ^ n * P) * x) := by rw [Nat.mul_assoc]
          _ = (n + 1) ^ (n + 1) * (x * (n ^ n * P)) := by rw [Nat.mul_comm (n ^ n * P) x]
          _ = (n + 1) ^ (n + 1) * x * (n ^ n * P) := by rw [← Nat.mul_assoc]
      have h2 : n ^ n * ((n + 1) ^ (n + 1) * (P * x)) ≤ n ^ n * (S + x) ^ (n + 1) := by
        calc n ^ n * ((n + 1) ^ (n + 1) * (P * x))
            = (n + 1) ^ (n + 1) * x * (n ^ n * P) := h1
          _ ≤ (n + 1) ^ (n + 1) * x * S ^ n := Nat.mul_le_mul_left _ ih
          _ ≤ n ^ n * (x + S) ^ (n + 1) := hstep
          _ = n ^ n * (S + x) ^ (n + 1) := by rw [Nat.add_comm x S]
      exact Nat.le_of_mul_le_mul_left h2 hnn_pos

def sumW : List (Nat × Nat) → Nat
  | [] => 0
  | (w, _) :: rest => w + sumW rest

def sumWV : List (Nat × Nat) → Nat
  | [] => 0
  | (w, v) :: rest => w * v + sumWV rest

def prodVPowW : List (Nat × Nat) → Nat
  | [] => 1
  | (w, v) :: rest => v ^ w * prodVPowW rest

def expandList : List (Nat × Nat) → List Nat
  | [] => []
  | (w, v) :: rest => List.replicate w v ++ expandList rest

theorem expandList_length (L : List (Nat × Nat)) : (expandList L).length = sumW L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp [expandList, sumW, ih]

theorem sumNat_list_append (A B : List Nat) :
    sumNat (A ++ B).length (fun i => (A ++ B).getD i 0) =
    sumNat A.length (fun i => A.getD i 0) + sumNat B.length (fun i => B.getD i 0) := by
  have haux : ∀ (k : Nat), k ≤ B.length →
      sumNat (A.length + k) (fun i => (A ++ B).getD i 0) =
      sumNat A.length (fun i => A.getD i 0) + sumNat k (fun i => B.getD i 0) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, sumNat]
      have hcongr : ∀ n, n ≤ A.length →
          sumNat n (fun i => (A ++ B).getD i 0) = sumNat n (fun i => A.getD i 0) := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [sumNat, ihn (by omega)]
          have hget : (A ++ B).getD n 0 = A.getD n 0 := by
            simp [List.getD, List.getElem?_append_left (show n < A.length by omega)]
          rw [hget]
      exact hcongr A.length (Nat.le_refl _)
    | succ k ihk =>
      rw [← Nat.add_assoc, sumNat, sumNat, ihk (by omega), Nat.add_assoc]
      have hget : (A ++ B).getD (A.length + k) 0 = B.getD k 0 := by
        simp [List.getD, List.getElem?_append_right (Nat.le_add_right A.length k)]
      rw [hget]
  rw [List.length_append]
  exact haux B.length (Nat.le_refl _)

theorem prodNat_list_append (A B : List Nat) :
    prodNat (A ++ B).length (fun i => (A ++ B).getD i 0) =
    prodNat A.length (fun i => A.getD i 0) * prodNat B.length (fun i => B.getD i 0) := by
  have haux : ∀ (k : Nat), k ≤ B.length →
      prodNat (A.length + k) (fun i => (A ++ B).getD i 0) =
      prodNat A.length (fun i => A.getD i 0) * prodNat k (fun i => B.getD i 0) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, prodNat, Nat.mul_one]
      have hcongr : ∀ n, n ≤ A.length →
          prodNat n (fun i => (A ++ B).getD i 0) = prodNat n (fun i => A.getD i 0) := by
        intro n hn
        induction n with
        | zero => rfl
        | succ n ihn =>
          simp only [prodNat, ihn (by omega)]
          have hget : (A ++ B).getD n 0 = A.getD n 0 := by
            simp [List.getD, List.getElem?_append_left (show n < A.length by omega)]
          rw [hget]
      exact hcongr A.length (Nat.le_refl _)
    | succ k ihk =>
      rw [← Nat.add_assoc, prodNat, prodNat, ihk (by omega), Nat.mul_assoc]
      have hget : (A ++ B).getD (A.length + k) 0 = B.getD k 0 := by
        simp [List.getD, List.getElem?_append_right (Nat.le_add_right A.length k)]
      rw [hget]
  rw [List.length_append]
  exact haux B.length (Nat.le_refl _)

theorem sumNat_replicate (w v : Nat) :
    sumNat (List.replicate w v).length (fun i => (List.replicate w v).getD i 0) = w * v := by
  have haux : ∀ k, k ≤ w → sumNat k (fun i => (List.replicate w v).getD i 0) = k * v := by
    intro k hk
    induction k with
    | zero => simp [sumNat]
    | succ k ih =>
      simp only [sumNat, ih (by omega)]
      have hget : (List.replicate w v).getD k 0 = v := by
        simp [List.getD, show k < w by omega]
      rw [hget, Nat.succ_mul]
  rw [List.length_replicate]
  exact haux w (Nat.le_refl _)

theorem prodNat_replicate (w v : Nat) :
    prodNat (List.replicate w v).length (fun i => (List.replicate w v).getD i 0) = v ^ w := by
  have haux : ∀ k, k ≤ w → prodNat k (fun i => (List.replicate w v).getD i 0) = v ^ k := by
    intro k hk
    induction k with
    | zero => simp [prodNat]
    | succ k ih =>
      simp only [prodNat, ih (by omega)]
      have hget : (List.replicate w v).getD k 0 = v := by
        simp [List.getD, show k < w by omega]
      rw [hget, Nat.pow_succ]
  rw [List.length_replicate]
  exact haux w (Nat.le_refl _)

theorem expandList_sum (L : List (Nat × Nat)) :
    sumNat (expandList L).length (fun i => (expandList L).getD i 0) = sumWV L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [expandList, sumWV]
    rw [sumNat_list_append, sumNat_replicate, ih]

theorem expandList_prod (L : List (Nat × Nat)) :
    prodNat (expandList L).length (fun i => (expandList L).getD i 0) = prodVPowW L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨w, v⟩
    simp only [expandList, prodVPowW]
    rw [prodNat_list_append, prodNat_replicate, ih]

/-- **CROWN CORE LEMMA — Exact Pure-Integer Weighted AM–GM Inequality:**
    `(∑ w_i)^(∑ w_i) * ∏ v_i^(w_i) ≤ (∑ w_i * v_i)^(∑ w_i)`. -/
theorem nat_weighted_am_gm (L : List (Nat × Nat)) :
    (sumW L) ^ (sumW L) * prodVPowW L ≤ (sumWV L) ^ (sumW L) := by
  have h := nat_am_gm (expandList L).length (fun i => (expandList L).getD i 0)
  rw [expandList_prod, expandList_sum, expandList_length] at h
  exact h

end RothFrontier.FinSumCore
