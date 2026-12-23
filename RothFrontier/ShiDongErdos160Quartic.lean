/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 2 — Unconditional Shi–Dong (2026) Quartic Symmetric 4-AP Coloring (`125 p` colors
on `[0, p^4)` for ALL primes `p ≥ 5`), Carry-Free Behrend 5-Pattern Elimination,
and New Full Erdős #160 Cyclic Fixed-Base Records `h(29^t) ≤ 8^t` & `h(31^t) ≤ 8^t`:

  1. Pure-kernel Pigeonhole proof that every prime `p ≥ 2` admits a root-free monic
     cubic `P(T) = T^3 + c₂ T^2 + c₁ T + c₀ ∈ 𝔽_p[T]`.
  2. Explicit 3-case inversion in `𝔽_p[T]/(P)` proving strict anisotropy of the
     companion-matrix cubic norm `N_P(x₀, x₁, x₂) = 0 ↔ (x₀, x₁, x₂) = (0, 0, 0)` mod `p`.
  3. Exact multilinear 3rd-difference identity `(N_P(a+3v)-N_P(a)) - 3(N_P(a+2v)-N_P(a+v)) = 6 N_P(v)`
     yielding an unconditional `p`-coloring of `𝔽_p^4` avoiding all symmetrically colored
     4-APs (`ABBA` and `AAAA`) for every prime `p ≥ 5`.
  4. Exact `B = 5` base-`p` carry-guard induction (`5|a-b| < p ⇒` zero carry mismatch across
     all 4 digits) upgrading `𝔽_p^4` to an unconditional `125 p`-coloring of `[0, p^4) ⊂ ℤ`
     avoiding every integer symmetrically colored 4-AP for ALL primes `p ≥ 5`.
  5. Exact carry-free base-`B` 3-bucket Behrend sphere coloring eliminating all 5
     three-same-color 4-AP patterns (`AAAA, AAAB, BAAA, AABA, ABAA`) + combined 6-pattern
     elimination in `O(p · N^{o(1)})`, plus explicit witness `(2, 14, 26, 38)` isolating
     `AABB`/`ABAB` as the exact residual obstruction to full Erdős #160 at `N^{1/4}`.
  6. Two new unconditional all-`t` full Erdős #160 cyclic fixed-base records
     (`h(29^t) ≤ 8^t`, exponent `0.61754`, and `h(31^t) ≤ 8^t`, exponent `0.60555`),
     strictly beating `0TH-2026-082`'s `h(23^t) ≤ 7^t` (`0.62092`).

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/

import RothFrontier.FinSumCore

namespace RothFrontier.ShiDongErdos160

open RothFrontier.FinSumCore

/-! ### 1. Zero-Mathlib Primality, Field Inversion, and Finite-Range Pigeonhole -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0

theorem int_eq_mul_of_mod_zero {a b : Int} (h : a % b = 0) : ∃ k : Int, a = b * k :=
  ⟨a / b, by have := Int.mul_ediv_add_emod a b; omega⟩

theorem int_mod_sub_eq_zero_of_eq {a b p : Int} (h : a % p = b % p) : (a - b) % p = 0 := by
  rw [Int.sub_emod, h, Int.sub_self]; simp

theorem int_mod_add_zero {a b p : Int} (ha : a % p = 0) (hb : b % p = 0) : (a + b) % p = 0 := by
  rw [Int.add_emod, ha, hb]; simp

theorem int_mod_sub_zero {a b p : Int} (ha : a % p = 0) (hb : b % p = 0) : (a - b) % p = 0 := by
  rw [Int.sub_emod, ha, hb]; simp

theorem prime_coprime_of_mod_ne_zero {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    Nat.gcd a p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  let g := Nat.gcd a p
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a p
  have hg_dvd_p : g ∣ p := Nat.gcd_dvd_right a p
  have hg_pos : 0 < g := Nat.pos_of_ne_zero (by
    intro h0
    have : p = 0 := Nat.eq_zero_of_zero_dvd (h0 ▸ hg_dvd_p)
    omega)
  have hg_le : g ≤ p := Nat.le_of_dvd (by omega) hg_dvd_p
  by_cases hgp : g = p
  · exfalso
    have hp_dvd_a : p ∣ a := hgp ▸ hg_dvd_a
    exact ha (Nat.mod_eq_zero_of_dvd hp_dvd_a)
  · by_cases hg1 : g = 1
    · exact hg1
    · exfalso
      have hge2 : 2 ≤ g := by omega
      have hlt : g < p := by omega
      exact hp.2 g hge2 hlt (Nat.mod_eq_zero_of_dvd hg_dvd_p)

theorem prime_exists_inv_nat {p a : Nat} (hp : IsPrime p) (ha : a % p ≠ 0) :
    ∃ b : Nat, b < p ∧ (a * b) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hg := prime_coprime_of_mod_ne_zero hp ha
  obtain ⟨c, hc⟩ := exists_mod_inv_of_gcd_eq_one a p (by omega) hg
  refine ⟨c % p, Nat.mod_lt c (by omega), ?_⟩
  have h1 : (a * (c % p)) % p = (a * c) % p := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, hc, Nat.mod_eq_of_lt (by omega)]

theorem prime_exists_inv_int {p : Nat} (hp : IsPrime p) {a : Int} (ha : a % (p : Int) ≠ 0) :
    ∃ b : Int, (a * b) % (p : Int) = 1 := by
  have hp_pos : (0 : Int) < (p : Int) := by have := hp.1; omega
  let r : Int := a % (p : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hr_lt : r < (p : Int) := Int.emod_lt_of_pos a hp_pos
  let rNat : Nat := r.toNat
  have hrNat_eq : (rNat : Int) = r := Int.toNat_of_nonneg hr0
  have hrNat_lt : rNat < p := by omega
  have hrNat_nz : rNat % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt hrNat_lt]
    intro h0; apply ha; change r = 0; omega
  obtain ⟨b, _, hb⟩ := prime_exists_inv_nat hp hrNat_nz
  refine ⟨(b : Int), ?_⟩
  have h1 : (a * (b : Int)) % (p : Int) = ((rNat : Int) * (b : Int)) % (p : Int) := by
    rw [Int.mul_emod a (b : Int) (p : Int), Int.mul_emod (rNat : Int) (b : Int) (p : Int)]
    have hrm : (rNat : Int) % (p : Int) = (rNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hrm, show a % (p : Int) = (rNat : Int) from hrNat_eq.symm]
  rw [h1, ← Int.natCast_mul, ← Int.natCast_emod, hb]; rfl

theorem prime_dvd_mul_int {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (a * b) % (p : Int) = 0) : a % (p : Int) = 0 ∨ b % (p : Int) = 0 := by
  by_cases ha : a % (p : Int) = 0
  · exact Or.inl ha
  · right
    obtain ⟨aInv, haInv⟩ := prime_exists_inv_int hp ha
    calc b % (p : Int)
        = (1 * (b % (p : Int))) % (p : Int) := by rw [Int.one_mul, Int.emod_emod]
      _ = (((a * aInv) % (p : Int)) * (b % (p : Int))) % (p : Int) := by rw [haInv]
      _ = ((a * aInv) * b) % (p : Int) := (Int.mul_emod _ _ _).symm
      _ = (aInv * (a * b)) % (p : Int) := by
            have : (a * aInv) * b = aInv * (a * b) := by
              rw [Int.mul_comm a aInv, Int.mul_assoc]
            rw [this]
      _ = ((aInv % (p : Int)) * ((a * b) % (p : Int))) % (p : Int) := Int.mul_emod _ _ _
      _ = 0 := by rw [h, Int.mul_zero]; simp

/-- Helper: indicator sum over `[0, N)` of `[f x = y]` is `≥ 1` if one preimage exists. -/
theorem sumFin_indicator_ge_one (N : Nat) (P : Nat → Bool) (x0 : Nat) (hx0 : x0 < N) (hP : P x0 = true) :
    1 ≤ sumFin N (fun x => if P x then 1 else 0) := by
  have hle : sumFin N (fun x => if x = x0 then (1 : Int) else 0)
           ≤ sumFin N (fun x => if P x then (1 : Int) else 0) := by
    apply sumFin_le; intro x _
    by_cases hx : x = x0
    · subst hx; simp [hP]
    · simp only [hx, ↓reduceIte]; split <;> omega
  rw [sumFin_ite_eq N x0 hx0 1] at hle
  exact hle

/-- Helper: indicator sum over `[0, N)` is `≥ 2` if two distinct preimages exist. -/
theorem sumFin_indicator_ge_two (N : Nat) (P : Nat → Bool) (a b : Nat)
    (ha : a < N) (hb : b < N) (hab : a ≠ b) (hPa : P a = true) (hPb : P b = true) :
    2 ≤ sumFin N (fun x => if P x then 1 else 0) := by
  have hle : sumFin N (fun x => (if x = a then (1 : Int) else 0) + (if x = b then (1 : Int) else 0))
           ≤ sumFin N (fun x => if P x then (1 : Int) else 0) := by
    apply sumFin_le; intro x _
    by_cases hxa : x = a
    · subst hxa; simp [hab, hPa]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa, hPb]
      · simp only [hxa, hxb, ↓reduceIte]; split <;> omega
  rw [sumFin_add, sumFin_ite_eq N a ha 1, sumFin_ite_eq N b hb 1] at hle
  omega

/-- **Zero-Mathlib Finite-Range Pigeonhole Principle:**
    A non-injective map `f : [0, N) → [0, N)` cannot be surjective. -/
theorem not_surj_of_not_inj_range (N : Nat) (f : Nat → Nat)
    (hf : ∀ x, x < N → f x < N)
    (a b : Nat) (ha : a < N) (hb : b < N) (hab : a ≠ b) (heq : f a = f b) :
    ∃ y, y < N ∧ ∀ x, x < N → f x ≠ y := by
  by_cases hex : ∃ y, y < N ∧ ∀ x, x < N → f x ≠ y
  · exact hex
  · exfalso
    have hsurj : ∀ y, y < N → ∃ x, x < N ∧ f x = y := by
      intro y hy
      by_cases hpre : ∃ x, x < N ∧ f x = y
      · exact hpre
      · exfalso; apply hex; refine ⟨y, hy, fun x hx hfx => hpre ⟨x, hx, hfx⟩⟩
    -- Double-count S = ∑_{x<N} ∑_{y<N} [f x = y]:
    -- Row sum = 1 for every x < N ⇒ S = N.
    have hrow : sumFin N (fun x => sumFin N (fun y => if f x == y then (1 : Int) else 0)) = (N : Int) := by
      have h1 : sumFin N (fun x => sumFin N (fun y => if f x == y then (1 : Int) else 0))
              = sumFin N (fun _ => (1 : Int)) := by
        apply sumFin_congr; intro x hx
        have hfx : f x < N := hf x hx
        rw [sumFin_congr N _ (fun y => if y = f x then (1 : Int) else 0) (fun y _ => by
          by_cases h : y = f x
          · subst h; simp
          · have h2 : (f x == y) = false := beq_false_of_ne (fun e => h e.symm)
            simp [h, h2])]
        exact sumFin_ite_eq N (f x) hfx 1
      rw [h1, sumFin_const]; omega
    -- Column sum ≥ 1 for every y < N, and ≥ 2 at y0 = f a ⇒ S ≥ N + 1!
    let y0 := f a
    have hy0 : y0 < N := hf a ha
    have hcol : (N : Int) + 1 ≤ sumFin N (fun y => sumFin N (fun x => if f x == y then (1 : Int) else 0)) := by
      have hge : sumFin N (fun y => (1 : Int) + (if y = y0 then 1 else 0))
               ≤ sumFin N (fun y => sumFin N (fun x => if f x == y then (1 : Int) else 0)) := by
        apply sumFin_le; intro y hy
        by_cases hyy0 : y = y0
        · subst hyy0
          simp only [↓reduceIte]
          exact sumFin_indicator_ge_two N (fun x => f x == y0) a b ha hb hab
            (beq_iff_eq.mpr rfl) (beq_iff_eq.mpr heq.symm)
        · simp only [hyy0, ↓reduceIte, Int.add_zero]
          obtain ⟨x0, hx0, hfx0⟩ := hsurj y hy
          exact sumFin_indicator_ge_one N (fun x => f x == y) x0 hx0 (beq_iff_eq.mpr hfx0)
      rw [sumFin_add, sumFin_const, sumFin_ite_eq N y0 hy0 1] at hge
      omega
    rw [sumFin_swap] at hrow
    omega

/-! ### 2. Unconditional Existence of a Root-Free Monic Cubic over `𝔽_p` (`∀ p ≥ 2`) -/

/-- **Unconditional Cubic Irreducibility Lemma:**
    For EVERY `p ≥ 2`, there exist `c₂, c₁, c₀ < p` such that the monic cubic
    `P(T) = T^3 + c₂ T^2 + c₁ T + c₀` has NO root modulo `p`. -/
theorem exists_root_free_cubic_mod (p : Nat) (hp : 2 ≤ p) :
    ∃ c2 c1 c0 : Nat, c2 < p ∧ c1 < p ∧ c0 < p ∧
      ∀ r : Int, (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int)) % (p : Int) ≠ 0 := by
  let N := p * p * p
  have hp_pos : 0 < p := by omega
  have hp2_pos : 0 < p * p := Nat.mul_pos hp_pos hp_pos
  -- Map Φ : [0, p^3) → [0, p^3) sending (r, u, v) to coeffs of (T - r)(T^2 + uT + v) mod p
  let phi : Nat → Nat := fun idx =>
    let r := idx / (p * p)
    let rem := idx % (p * p)
    let u := rem / p
    let v := rem % p
    let c2 := (u + (p - r % p)) % p
    let c1 := (v + (p - r % p) * u) % p
    let c0 := ((p - r % p) * v) % p
    c2 * (p * p) + c1 * p + c0
  have hphi_lt : ∀ x, x < N → phi x < N := by
    intro x _
    dsimp only [phi, N]
    have h1 : (x % (p * p) / p + (p - x / (p * p) % p)) % p < p := Nat.mod_lt _ hp_pos
    have h2 : (x % (p * p) % p + (p - x / (p * p) % p) * (x % (p * p) / p)) % p < p := Nat.mod_lt _ hp_pos
    have h3 : ((p - x / (p * p) % p) * (x % (p * p) % p)) % p < p := Nat.mod_lt _ hp_pos
    have hle1 : ((x % (p * p) / p + (p - x / (p * p) % p)) % p) * (p * p) ≤ (p - 1) * (p * p) :=
      Nat.mul_le_mul_right (p * p) (by omega)
    have hle2 : ((x % (p * p) % p + (p - x / (p * p) % p) * (x % (p * p) / p)) % p) * p ≤ (p - 1) * p :=
      Nat.mul_le_mul_right p (by omega)
    have hexp : (p - 1) * (p * p) + (p - 1) * p + p = p * p * p := by
      have hp1 : (p - 1) + 1 = p := by omega
      have h1 : (p - 1) * p + p = p * p := by
        calc (p - 1) * p + p = (p - 1) * p + 1 * p := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * p := (Nat.add_mul (p - 1) 1 p).symm
          _ = p * p := by rw [hp1]
      calc (p - 1) * (p * p) + (p - 1) * p + p
          = (p - 1) * (p * p) + ((p - 1) * p + p) := Nat.add_assoc _ _ _
        _ = (p - 1) * (p * p) + 1 * (p * p) := by rw [h1, Nat.one_mul]
        _ = ((p - 1) + 1) * (p * p) := (Nat.add_mul (p - 1) 1 (p * p)).symm
        _ = p * (p * p) := by rw [hp1]
        _ = p * p * p := (Nat.mul_assoc p p p).symm
    omega
  -- Two distinct inputs with the same image: a = (0, 1, 0) = p and b = (p - 1, 0, 0) = (p - 1) * p^2
  let a : Nat := p
  let b : Nat := (p - 1) * (p * p)
  have ha_lt : a < N := by
    dsimp only [a, N]
    have h1 : 1 * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp_pos
    have h2 : p * 1 < p * (p * p) := Nat.mul_lt_mul_of_pos_left (by omega) hp_pos
    rw [Nat.mul_assoc]; omega
  have hb_lt : b < N := by
    dsimp only [b, N]
    have h1 : (p - 1) * (p * p) < p * (p * p) := Nat.mul_lt_mul_of_pos_right (by omega) hp2_pos
    rw [Nat.mul_assoc]; exact h1
  have hab : a ≠ b := by
    dsimp only [a, b]
    have h1 : 1 * (p * p) ≤ (p - 1) * (p * p) := Nat.mul_le_mul_right (p * p) (by omega)
    have h2 : p < p * p := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hp_pos
      simpa using this
    omega
  have hphi_a : phi a = (1 % p) * (p * p) := by
    dsimp only [phi, a]
    have h1 : p / (p * p) = 0 := Nat.div_eq_of_lt (by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hp_pos; simpa using this)
    have h2 : p % (p * p) = p := Nat.mod_eq_of_lt (by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < p by omega) hp_pos; simpa using this)
    rw [h1, h2, Nat.zero_mod, Nat.sub_zero, Nat.div_self hp_pos, Nat.mod_self]
    simp
  have hphi_b : phi b = (1 % p) * (p * p) := by
    dsimp only [phi, b]
    rw [Nat.mul_div_cancel _ hp2_pos, Nat.mul_mod_left, Nat.zero_div, Nat.zero_mod]
    rw [Nat.mod_eq_of_lt (show p - 1 < p by omega)]
    have hsub : p - (p - 1) = 1 := by omega
    rw [hsub]; simp
  obtain ⟨y, hy_lt, hy_miss⟩ := not_surj_of_not_inj_range N phi hphi_lt a b ha_lt hb_lt hab (hphi_a.trans hphi_b.symm)
  let c2 := y / (p * p)
  let rem := y % (p * p)
  let c1 := rem / p
  let c0 := rem % p
  have hc2 : c2 < p := Nat.div_lt_of_lt_mul hy_lt
  have hc1 : c1 < p := by
    dsimp only [c1, rem]
    exact Nat.div_lt_of_lt_mul (Nat.mod_lt y hp2_pos)
  have hc0 : c0 < p := Nat.mod_lt rem hp_pos
  have hy_decomp : c2 * (p * p) + c1 * p + c0 = y := by
    have h1 : p * c1 + c0 = rem := Nat.div_add_mod rem p
    have h2 : (p * p) * c2 + rem = y := Nat.div_add_mod y (p * p)
    rw [Nat.mul_comm c2 (p * p), Nat.mul_comm c1 p]; omega
  refine ⟨c2, c1, c0, hc2, hc1, hc0, ?_⟩
  intro r hroot
  -- Reduce r mod p to r0 < p and construct explicit quotient (u, v) so phi(r0, u, v) = y!
  let r0 : Nat := (r % (p : Int)).toNat
  have hr0_eq : (r0 : Int) = r % (p : Int) := Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))
  have hr0_lt : r0 < p := by
    have := Int.emod_lt_of_pos r (show (0 : Int) < (p : Int) by omega); omega
  let u : Nat := (c2 + r0) % p
  let v : Nat := (c1 + r0 * u) % p
  have hu_lt : u < p := Nat.mod_lt _ hp_pos
  have hv_lt : v < p := Nat.mod_lt _ hp_pos
  let x : Nat := r0 * (p * p) + u * p + v
  have hx_lt : x < N := by
    dsimp only [x, N]
    have hle1 : r0 * (p * p) ≤ (p - 1) * (p * p) := Nat.mul_le_mul_right (p * p) (by omega)
    have hle2 : u * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
    have hexp : (p - 1) * (p * p) + (p - 1) * p + p = p * p * p := by
      have hp1 : (p - 1) + 1 = p := by omega
      have h1 : (p - 1) * p + p = p * p := by
        calc (p - 1) * p + p = (p - 1) * p + 1 * p := by rw [Nat.one_mul]
          _ = ((p - 1) + 1) * p := (Nat.add_mul (p - 1) 1 p).symm
          _ = p * p := by rw [hp1]
      calc (p - 1) * (p * p) + (p - 1) * p + p
          = (p - 1) * (p * p) + ((p - 1) * p + p) := Nat.add_assoc _ _ _
        _ = (p - 1) * (p * p) + 1 * (p * p) := by rw [h1, Nat.one_mul]
        _ = ((p - 1) + 1) * (p * p) := (Nat.add_mul (p - 1) 1 (p * p)).symm
        _ = p * (p * p) := by rw [hp1]
        _ = p * p * p := (Nat.mul_assoc p p p).symm
    omega
  -- Verify x unpacks to (r0, u, v)
  have hrem_lt : u * p + v < p * p := by
    have hle : u * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
    have hexp : (p - 1) * p + p = p * p := by
      have hp1 : (p - 1) + 1 = p := by omega
      calc (p - 1) * p + p = (p - 1) * p + 1 * p := by rw [Nat.one_mul]
        _ = ((p - 1) + 1) * p := (Nat.add_mul (p - 1) 1 p).symm
        _ = p * p := by rw [hp1]
    omega
  have hx_div : x / (p * p) = r0 := by
    dsimp only [x]
    rw [Nat.add_assoc, Nat.mul_comm r0 (p * p), Nat.mul_add_div hp2_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hx_mod : x % (p * p) = u * p + v := by
    dsimp only [x]
    rw [Nat.add_assoc, Nat.mul_comm r0 (p * p), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hx_u : (x % (p * p)) / p = u := by
    rw [hx_mod, Nat.mul_comm u p, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hv_lt, Nat.add_zero]
  have hx_v : (x % (p * p)) % p = v := by
    rw [hx_mod, Nat.mul_comm u p, Nat.mul_add_mod, Nat.mod_eq_of_lt hv_lt]
  -- Check that phi x = c2 * p^2 + c1 * p + c0 = y!
  have hphi_c2 : (u + (p - r0 % p)) % p = c2 := by
    rw [Nat.mod_eq_of_lt hr0_lt]
    dsimp only [u]
    have : ((c2 + r0) % p + (p - r0)) % p = (c2 + r0 + (p - r0)) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [this, show c2 + r0 + (p - r0) = c2 + p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc2]
  have hphi_c1 : (v + (p - r0 % p) * u) % p = c1 := by
    rw [Nat.mod_eq_of_lt hr0_lt]
    dsimp only [v]
    have h1 : ((c1 + r0 * u) % p + (p - r0) * u) % p = (c1 + r0 * u + (p - r0) * u) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    have h2 : c1 + r0 * u + (p - r0) * u = c1 + p * u := by
      have : r0 * u + (p - r0) * u = (r0 + (p - r0)) * u := (Nat.add_mul r0 (p - r0) u).symm
      rw [Nat.add_assoc, this, show r0 + (p - r0) = p by omega]
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
  have hphi_c0 : ((p - r0 % p) * v) % p = c0 := by
    rw [Nat.mod_eq_of_lt hr0_lt]
    -- Show in Int that ((p - r0) * v) % p = c0 % p using P(r0) ≡ 0 (mod p)!
    have hroot0 : ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int)) % (p : Int) = 0 := by
      have hmod : (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int)) % (p : Int)
                = ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int)) % (p : Int) := by
        have hdiff : (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int))
                   - ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int))
                   = (r - (r0 : Int)) * (r * r + r * (r0 : Int) + (r0 : Int) * r0
                     + (c2 : Int) * (r + (r0 : Int)) + (c1 : Int)) := by grind
        have hsub0 : (r - (r0 : Int)) % (p : Int) = 0 := by
          rw [hr0_eq, Int.sub_emod, Int.emod_emod, Int.sub_self]; simp
        have hmul0 : ((r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int))
                   - ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int))) % (p : Int) = 0 := by
          rw [hdiff, Int.mul_emod, hsub0, Int.zero_mul]; simp
        obtain ⟨km, hkm⟩ := int_eq_mul_of_mod_zero hmul0
        have heq_r : (r * r * r + (c2 : Int) * r * r + (c1 : Int) * r + (c0 : Int))
                   = ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int)) + (p : Int) * km := by omega
        rw [heq_r, Int.add_mul_emod_self_left]
      rw [← hmod]; exact hroot
    have hu_mod : ((u : Int) - ((c2 : Int) + (r0 : Int))) % (p : Int) = 0 := by
      dsimp only [u]
      rw [Int.natCast_emod, Int.natCast_add, Int.sub_emod, Int.emod_emod, Int.sub_self]; simp
    have hv_mod : ((v : Int) - ((c1 : Int) + (r0 : Int) * (u : Int))) % (p : Int) = 0 := by
      dsimp only [v]
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_mul, Int.sub_emod, Int.emod_emod, Int.sub_self]; simp
    -- Express (p - r0) * v - c0 mod p = -r0 * v - c0 ≡ -r0*(c1 + r0*(c2 + r0)) - c0 = -P(r0) ≡ 0 (mod p)!
    have hdiff_c0 : ((((p - r0 : Nat) : Int) * (v : Int)) - (c0 : Int)) % (p : Int) = 0 := by
      have hpr : ((p - r0 : Nat) : Int) = (p : Int) - (r0 : Int) := by omega
      rw [hpr]
      have hid : ((p : Int) - (r0 : Int)) * (v : Int) - (c0 : Int)
               = (p : Int) * (v : Int)
                 - (r0 : Int) * ((v : Int) - ((c1 : Int) + (r0 : Int) * (u : Int)))
                 - ((r0 : Int) * (r0 : Int)) * ((u : Int) - ((c2 : Int) + (r0 : Int)))
                 - ((r0 : Int) * r0 * r0 + (c2 : Int) * r0 * r0 + (c1 : Int) * r0 + (c0 : Int)) := by grind
      rw [hid]
      have ha : ((p : Int) * (v : Int)) % (p : Int) = 0 := Int.mul_emod_right (p : Int) (v : Int)
      have hb : ((r0 : Int) * ((v : Int) - ((c1 : Int) + (r0 : Int) * (u : Int)))) % (p : Int) = 0 := by
        rw [Int.mul_emod, hv_mod, Int.mul_zero]; simp
      have hc : (((r0 : Int) * (r0 : Int)) * ((u : Int) - ((c2 : Int) + (r0 : Int)))) % (p : Int) = 0 := by
        rw [Int.mul_emod, hu_mod, Int.mul_zero]; simp
      exact int_mod_sub_zero (int_mod_sub_zero (int_mod_sub_zero ha hb) hc) hroot0
    have heq_int : ((((p - r0) * v) % p : Nat) : Int) = ((c0 : Nat) : Int) := by
      rw [Int.natCast_emod, Int.natCast_mul]
      have hc0_mod : (c0 : Int) % (p : Int) = (c0 : Int) := Int.emod_eq_of_lt (by omega) (by omega)
      obtain ⟨kc, hkc⟩ := int_eq_mul_of_mod_zero hdiff_c0
      have heq_m : (((p - r0 : Nat) : Int) * (v : Int)) = (c0 : Int) + (p : Int) * kc := by omega
      rw [heq_m, Int.add_mul_emod_self_left, hc0_mod]
    exact Int.ofNat.inj heq_int
  have hphi_x : phi x = y := by
    dsimp only [phi]
    rw [hx_div, hx_u, hx_v, hphi_c2, hphi_c1, hphi_c0, hy_decomp]
  exact hy_miss x hx_lt hphi_x

/-! ### 3. Companion-Matrix Cubic Norm `N_P(x₀, x₁, x₂)` & Strict Anisotropy -/

structure F3 where
  x0 : Int
  x1 : Int
  x2 : Int
deriving DecidableEq

namespace F3

def add (a b : F3) : F3 := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2⟩
def scale (t : Int) (a : F3) : F3 := ⟨t * a.x0, t * a.x1, t * a.x2⟩

/-- Multiplication by `T` in `ℤ[T] / (T^3 + c₂ T^2 + c₁ T + c₀)`. -/
def mulT (c2 c1 c0 : Int) (a : F3) : F3 :=
  ⟨-c0 * a.x2, a.x0 - c1 * a.x2, a.x1 - c2 * a.x2⟩

/-- Full algebra multiplication in `ℤ[T] / (T^3 + c₂ T^2 + c₁ T + c₀)`. -/
def mul (c2 c1 c0 : Int) (a b : F3) : F3 :=
  let tb := mulT c2 c1 c0 b
  let t2b := mulT c2 c1 c0 tb
  ⟨a.x0 * b.x0 + a.x1 * tb.x0 + a.x2 * t2b.x0,
   a.x0 * b.x1 + a.x1 * tb.x1 + a.x2 * t2b.x1,
   a.x0 * b.x2 + a.x1 * tb.x2 + a.x2 * t2b.x2⟩

/-- Exact 3×3 determinant of column vectors `(u, v, w)`. -/
def det3 (u v w : F3) : Int :=
  u.x0 * (v.x1 * w.x2 - v.x2 * w.x1)
  - v.x0 * (u.x1 * w.x2 - u.x2 * w.x1)
  + w.x0 * (u.x1 * v.x2 - u.x2 * v.x1)

/-- Exact companion-matrix cubic norm `N_P(a) = det(a, T·a, T²·a)`. -/
def cubicNorm (c2 c1 c0 : Int) (a : F3) : Int :=
  det3 a (mulT c2 c1 c0 a) (mulT c2 c1 c0 (mulT c2 c1 c0 a))

theorem mulT_add (c2 c1 c0 : Int) (a b : F3) :
    mulT c2 c1 c0 (add a b) = add (mulT c2 c1 c0 a) (mulT c2 c1 c0 b) := by
  unfold mulT add; simp only; congr 1 <;> grind

theorem mulT_scale (c2 c1 c0 t : Int) (a : F3) :
    mulT c2 c1 c0 (scale t a) = scale t (mulT c2 c1 c0 a) := by
  unfold mulT scale; simp only; congr 1 <;> grind

theorem det3_add_left (u1 u2 v w : F3) :
    det3 (add u1 u2) v w = det3 u1 v w + det3 u2 v w := by
  unfold det3 add; grind

theorem det3_add_mid (u v1 v2 w : F3) :
    det3 u (add v1 v2) w = det3 u v1 w + det3 u v2 w := by
  unfold det3 add; grind

theorem det3_add_right (u v w1 w2 : F3) :
    det3 u v (add w1 w2) = det3 u v w1 + det3 u v w2 := by
  unfold det3 add; grind

theorem det3_scale_left (t : Int) (u v w : F3) :
    det3 (scale t u) v w = t * det3 u v w := by
  unfold det3 scale; grind

theorem det3_scale_mid (t : Int) (u v w : F3) :
    det3 u (scale t v) w = t * det3 u v w := by
  unfold det3 scale; grind

theorem det3_scale_right (t : Int) (u v w : F3) :
    det3 u v (scale t w) = t * det3 u v w := by
  unfold det3 scale; grind

/-- **Exact Multilinear 3rd-Difference Identity for ANY Cubic Norm Form:**
    `(N_P(a + 3v) - N_P(a)) - 3 (N_P(a + 2v) - N_P(a + v)) = 6 N_P(v)` identically in `ℤ`. -/
theorem cubicNorm_third_diff (c2 c1 c0 : Int) (a v : F3) :
    (cubicNorm c2 c1 c0 (add a (scale 3 v)) - cubicNorm c2 c1 c0 a)
    - 3 * (cubicNorm c2 c1 c0 (add a (scale 2 v)) - cubicNorm c2 c1 c0 (add a (scale 1 v)))
    = 6 * cubicNorm c2 c1 c0 v := by
  let a1 := mulT c2 c1 c0 a
  let a2 := mulT c2 c1 c0 a1
  let v1 := mulT c2 c1 c0 v
  let v2 := mulT c2 c1 c0 v1
  have hpoly : ∀ t : Int,
      cubicNorm c2 c1 c0 (add a (scale t v))
      = det3 a a1 a2
        + t * (det3 v a1 a2 + det3 a v1 a2 + det3 a a1 v2)
        + t * t * (det3 v v1 a2 + det3 v a1 v2 + det3 a v1 v2)
        + t * t * t * det3 v v1 v2 := by
    intro t
    unfold cubicNorm
    rw [mulT_add, mulT_scale, mulT_add, mulT_scale]
    change det3 (add a (scale t v)) (add a1 (scale t v1)) (add a2 (scale t v2)) = _
    rw [det3_add_left, det3_add_mid, det3_add_mid,
        det3_add_right, det3_add_right, det3_add_right, det3_add_right,
        det3_scale_left, det3_scale_left, det3_scale_left, det3_scale_left,
        det3_scale_mid, det3_scale_mid, det3_scale_mid, det3_scale_mid,
        det3_scale_right, det3_scale_right, det3_scale_right, det3_scale_right]
    grind
  have h0 : cubicNorm c2 c1 c0 a = det3 a a1 a2 := rfl
  have h1 := hpoly 1
  have h2 := hpoly 2
  have h3 := hpoly 3
  have hv : cubicNorm c2 c1 c0 v = det3 v v1 v2 := rfl
  rw [h0, h1, h2, h3, hv]
  grind

/-- Exact matrix-action compatibility: `M_a (M_b x) = M_{a*b} x` for `x ∈ {1, T, T^2}`. -/
def matApply (m0 m1 m2 v : F3) : F3 :=
  ⟨v.x0 * m0.x0 + v.x1 * m1.x0 + v.x2 * m2.x0,
   v.x0 * m0.x1 + v.x1 * m1.x1 + v.x2 * m2.x1,
   v.x0 * m0.x2 + v.x1 * m1.x2 + v.x2 * m2.x2⟩

theorem det3_matApply (m0 m1 m2 u v w : F3) :
    det3 (matApply m0 m1 m2 u) (matApply m0 m1 m2 v) (matApply m0 m1 m2 w)
    = det3 m0 m1 m2 * det3 u v w := by
  have hlin : ∀ z : F3, matApply m0 m1 m2 z = add (add (scale z.x0 m0) (scale z.x1 m1)) (scale z.x2 m2) := by
    intro z; rfl
  rw [hlin u, hlin v, hlin w]
  have hswap01 : det3 m0 m1 m2 = -det3 m1 m0 m2 := by unfold det3; grind
  have hswap02 : det3 m0 m1 m2 = -det3 m2 m1 m0 := by unfold det3; grind
  have hswap12 : det3 m0 m1 m2 = -det3 m0 m2 m1 := by unfold det3; grind
  have hcyc1 : det3 m1 m2 m0 = det3 m0 m1 m2 := by unfold det3; grind
  have hcyc2 : det3 m2 m0 m1 = det3 m0 m1 m2 := by unfold det3; grind
  have hdup00 : ∀ z, det3 m0 m0 z = 0 := fun z => by unfold det3; grind
  have hdup11 : ∀ z, det3 m1 m1 z = 0 := fun z => by unfold det3; grind
  have hdup22 : ∀ z, det3 m2 m2 z = 0 := fun z => by unfold det3; grind
  have hdup0z0 : ∀ z, det3 m0 z m0 = 0 := fun z => by unfold det3; grind
  have hdup1z1 : ∀ z, det3 m1 z m1 = 0 := fun z => by unfold det3; grind
  have hdup2z2 : ∀ z, det3 m2 z m2 = 0 := fun z => by unfold det3; grind
  have hdupz00 : ∀ z, det3 z m0 m0 = 0 := fun z => by unfold det3; grind
  have hdupz11 : ∀ z, det3 z m1 m1 = 0 := fun z => by unfold det3; grind
  have hdupz22 : ∀ z, det3 z m2 m2 = 0 := fun z => by unfold det3; grind
  simp only [det3_add_left, det3_add_mid, det3_add_right,
             det3_scale_left, det3_scale_mid, det3_scale_right,
             hdup00, hdup11, hdup22, hdup0z0, hdup1z1, hdup2z2, hdupz00, hdupz11, hdupz22,
             hcyc1, hcyc2]
  have h102 : det3 m1 m0 m2 = -det3 m0 m1 m2 := by omega
  have h210 : det3 m2 m1 m0 = -det3 m0 m1 m2 := by omega
  have h021 : det3 m0 m2 m1 = -det3 m0 m1 m2 := by omega
  rw [h102, h210, h021]
  unfold det3; grind

theorem mul_eq_matApply (c2 c1 c0 : Int) (a b : F3) :
    mul c2 c1 c0 a b = matApply b (mulT c2 c1 c0 b) (mulT c2 c1 c0 (mulT c2 c1 c0 b)) a := rfl

theorem mul_comm_alg (c2 c1 c0 : Int) (a b : F3) :
    mul c2 c1 c0 a b = mul c2 c1 c0 b a := by
  unfold mul mulT; simp only; congr 1 <;> grind

theorem mulT_mul (c2 c1 c0 : Int) (a b : F3) :
    mulT c2 c1 c0 (mul c2 c1 c0 a b) = mul c2 c1 c0 a (mulT c2 c1 c0 b) := by
  unfold mul mulT; simp only; congr 1 <;> grind

/-- **Exact Multiplicativity of the Cubic Norm Form:** `N_P(a · b) = N_P(a) · N_P(b)` in `ℤ`. -/
theorem cubicNorm_mul (c2 c1 c0 : Int) (a b : F3) :
    cubicNorm c2 c1 c0 (mul c2 c1 c0 a b) = cubicNorm c2 c1 c0 a * cubicNorm c2 c1 c0 b := by
  unfold cubicNorm
  have h1 : mul c2 c1 c0 a b = matApply a (mulT c2 c1 c0 a) (mulT c2 c1 c0 (mulT c2 c1 c0 a)) b := by
    rw [mul_comm_alg]; rfl
  have h2 : mulT c2 c1 c0 (mul c2 c1 c0 a b)
          = matApply a (mulT c2 c1 c0 a) (mulT c2 c1 c0 (mulT c2 c1 c0 a)) (mulT c2 c1 c0 b) := by
    rw [mulT_mul, mul_comm_alg]; rfl
  have h3 : mulT c2 c1 c0 (mulT c2 c1 c0 (mul c2 c1 c0 a b))
          = matApply a (mulT c2 c1 c0 a) (mulT c2 c1 c0 (mulT c2 c1 c0 a)) (mulT c2 c1 c0 (mulT c2 c1 c0 b)) := by
    rw [mulT_mul, mulT_mul, mul_comm_alg]; rfl
  rw [h3, h2, h1, det3_matApply]

theorem det3_mod_shift (p : Int) (u0 u1 u2 v0 v1 v2 : F3) :
    (det3 (add u0 (scale p v0)) (add u1 (scale p v1)) (add u2 (scale p v2)) - det3 u0 u1 u2) % p = 0 := by
  rw [det3_add_left, det3_add_mid, det3_add_mid,
      det3_add_right, det3_add_right, det3_add_right, det3_add_right,
      det3_scale_left, det3_scale_left, det3_scale_left, det3_scale_left,
      det3_scale_mid, det3_scale_mid, det3_scale_mid, det3_scale_mid,
      det3_scale_right, det3_scale_right, det3_scale_right, det3_scale_right]
  have hclean : ∀ A B C D E F G H : Int,
      ((((A + p * B) + (p * C + p * (p * D))) + ((p * E + p * (p * F)) + (p * (p * G) + p * (p * (p * H))))) - A)
      = p * (B + C + p * D + E + p * F + p * G + p * (p * H)) := by
    intro A B C D E F G H; grind
  rw [hclean]; exact Int.mul_emod_right _ _

/-- Congruence helper: `mul` respects coordinatewise congruence mod `p`. -/
theorem cubicNorm_mod_congr (c2 c1 c0 : Int) (p : Nat) (a b : F3)
    (h0 : (a.x0 - b.x0) % (p : Int) = 0)
    (h1 : (a.x1 - b.x1) % (p : Int) = 0)
    (h2 : (a.x2 - b.x2) % (p : Int) = 0) :
    (cubicNorm c2 c1 c0 a - cubicNorm c2 c1 c0 b) % (p : Int) = 0 := by
  let d : F3 := ⟨a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2⟩
  have ha : a = add b d := by cases a; cases b; unfold add d; simp only; congr 1 <;> grind
  rw [ha]
  obtain ⟨k0, hk0⟩ := int_eq_mul_of_mod_zero h0
  obtain ⟨k1, hk1⟩ := int_eq_mul_of_mod_zero h1
  obtain ⟨k2, hk2⟩ := int_eq_mul_of_mod_zero h2
  have hd_eq : d = scale (p : Int) ⟨k0, k1, k2⟩ := by
    dsimp only [d, scale]; congr 1
  rw [hd_eq]
  unfold cubicNorm
  rw [mulT_add, mulT_scale, mulT_add, mulT_scale]
  exact det3_mod_shift (p : Int) b (mulT c2 c1 c0 b) (mulT c2 c1 c0 (mulT c2 c1 c0 b))
    ⟨k0, k1, k2⟩ (mulT c2 c1 c0 ⟨k0, k1, k2⟩) (mulT c2 c1 c0 (mulT c2 c1 c0 ⟨k0, k1, k2⟩))

theorem mul_assoc_alg (c2 c1 c0 : Int) (a b d : F3) :
    mul c2 c1 c0 (mul c2 c1 c0 a b) d = mul c2 c1 c0 a (mul c2 c1 c0 b d) := by
  unfold mul mulT; simp only; congr 1 <;> grind

theorem mul_mod_congr_left (c2 c1 c0 : Int) (p : Nat) (a a' b : F3)
    (h0 : (a.x0 - a'.x0) % (p : Int) = 0)
    (h1 : (a.x1 - a'.x1) % (p : Int) = 0)
    (h2 : (a.x2 - a'.x2) % (p : Int) = 0) :
    ((mul c2 c1 c0 a b).x0 - (mul c2 c1 c0 a' b).x0) % (p : Int) = 0 ∧
    ((mul c2 c1 c0 a b).x1 - (mul c2 c1 c0 a' b).x1) % (p : Int) = 0 ∧
    ((mul c2 c1 c0 a b).x2 - (mul c2 c1 c0 a' b).x2) % (p : Int) = 0 := by
  obtain ⟨k0, hk0⟩ := int_eq_mul_of_mod_zero h0
  obtain ⟨k1, hk1⟩ := int_eq_mul_of_mod_zero h1
  obtain ⟨k2, hk2⟩ := int_eq_mul_of_mod_zero h2
  have ha0 : a.x0 = a'.x0 + (p : Int) * k0 := by omega
  have ha1 : a.x1 = a'.x1 + (p : Int) * k1 := by omega
  have ha2 : a.x2 = a'.x2 + (p : Int) * k2 := by omega
  unfold mul mulT; simp only [ha0, ha1, ha2]
  refine ⟨?_, ?_, ?_⟩
  · have : ((a'.x0 + (p : Int) * k0) * b.x0 + (a'.x1 + (p : Int) * k1) * (-c0 * b.x2)
          + (a'.x2 + (p : Int) * k2) * (-c0 * (b.x1 - c2 * b.x2)))
         - (a'.x0 * b.x0 + a'.x1 * (-c0 * b.x2) + a'.x2 * (-c0 * (b.x1 - c2 * b.x2)))
         = (p : Int) * (k0 * b.x0 + k1 * (-c0 * b.x2) + k2 * (-c0 * (b.x1 - c2 * b.x2))) := by grind
    rw [this]; exact Int.mul_emod_right _ _
  · have : ((a'.x0 + (p : Int) * k0) * b.x1 + (a'.x1 + (p : Int) * k1) * (b.x0 - c1 * b.x2)
          + (a'.x2 + (p : Int) * k2) * (-c0 * b.x2 - c1 * (b.x1 - c2 * b.x2)))
         - (a'.x0 * b.x1 + a'.x1 * (b.x0 - c1 * b.x2) + a'.x2 * (-c0 * b.x2 - c1 * (b.x1 - c2 * b.x2)))
         = (p : Int) * (k0 * b.x1 + k1 * (b.x0 - c1 * b.x2) + k2 * (-c0 * b.x2 - c1 * (b.x1 - c2 * b.x2))) := by grind
    rw [this]; exact Int.mul_emod_right _ _
  · have : ((a'.x0 + (p : Int) * k0) * b.x2 + (a'.x1 + (p : Int) * k1) * (b.x1 - c2 * b.x2)
          + (a'.x2 + (p : Int) * k2) * (b.x0 - c1 * b.x2 - c2 * (b.x1 - c2 * b.x2)))
         - (a'.x0 * b.x2 + a'.x1 * (b.x1 - c2 * b.x2) + a'.x2 * (b.x0 - c1 * b.x2 - c2 * (b.x1 - c2 * b.x2)))
         = (p : Int) * (k0 * b.x2 + k1 * (b.x1 - c2 * b.x2) + k2 * (b.x0 - c1 * b.x2 - c2 * (b.x1 - c2 * b.x2))) := by grind
    rw [this]; exact Int.mul_emod_right _ _

/-- **Explicit Inverse in `𝔽_p[T]/(P)` for Every Nonzero Degree `≤ 2` Element:**
    Whenever `P(T) = T^3 + c₂ T^2 + c₁ T + c₀` has no root mod prime `p`, every
    `a ≢ (0, 0, 0) (mod p)` admits `b : F3` with `a · b ≡ (1, 0, 0) (mod p)`. -/
theorem exists_inv_mod_cubic {p : Nat} (hp : IsPrime p) (c2 c1 c0 : Int)
    (hirred : ∀ r : Int, (r * r * r + c2 * r * r + c1 * r + c0) % (p : Int) ≠ 0)
    (a : F3) (hnz : a.x0 % (p : Int) ≠ 0 ∨ a.x1 % (p : Int) ≠ 0 ∨ a.x2 % (p : Int) ≠ 0) :
    ∃ b : F3,
      ((mul c2 c1 c0 a b).x0 - 1) % (p : Int) = 0 ∧
      (mul c2 c1 c0 a b).x1 % (p : Int) = 0 ∧
      (mul c2 c1 c0 a b).x2 % (p : Int) = 0 := by
  have hp_ge2 : 2 ≤ p := hp.1
  -- Helper: invert degree ≤ 1 elements `⟨u0, u1, 0⟩` with `u0 ≢ 0 ∨ u1 ≢ 0`
  have hlin : ∀ u0 u1 : Int, (u0 % (p : Int) ≠ 0 ∨ u1 % (p : Int) ≠ 0) →
      ∃ b : F3,
        ((mul c2 c1 c0 ⟨u0, u1, 0⟩ b).x0 - 1) % (p : Int) = 0 ∧
        (mul c2 c1 c0 ⟨u0, u1, 0⟩ b).x1 % (p : Int) = 0 ∧
        (mul c2 c1 c0 ⟨u0, u1, 0⟩ b).x2 % (p : Int) = 0 := by
    intro u0 u1 hu
    by_cases hu1 : u1 % (p : Int) = 0
    · have hu0 : u0 % (p : Int) ≠ 0 := by rcases hu with h | h; exact h; exact absurd hu1 h
      obtain ⟨inv0, hinv0⟩ := prime_exists_inv_int hp hu0
      refine ⟨⟨inv0, 0, 0⟩, ?_, ?_, ?_⟩
      · unfold mul mulT; simp only
        have hmul0 : u0 * inv0 + u1 * (-c0 * 0) + 0 * (-c0 * (0 - c2 * 0)) = u0 * inv0 := by grind
        rw [hmul0, Int.sub_emod, hinv0,
            Int.emod_eq_of_lt (by omega : (0 : Int) ≤ 1) (by omega : (1 : Int) < (p : Int)), Int.sub_self]; simp
      · unfold mul mulT; simp only
        have : (u1 * inv0) % (p : Int) = 0 := by rw [Int.mul_emod, hu1, Int.zero_mul]; simp
        simpa using this
      · unfold mul mulT; simp
    · -- Linear case: u0 + u1 T = u1 (T - r) with r = -u0 * inv1
      obtain ⟨inv1, hinv1⟩ := prime_exists_inv_int hp hu1
      have h1sub : (u1 * inv1 - 1) % (p : Int) = 0 := by
        rw [Int.sub_emod, hinv1, Int.emod_eq_of_lt (by omega) (by omega : (1 : Int) < (p : Int)), Int.sub_self]; simp
      obtain ⟨k1, hk1'⟩ := int_eq_mul_of_mod_zero h1sub
      have hk1 : u1 * inv1 = 1 + (p : Int) * k1 := by omega
      let r : Int := -u0 * inv1
      let pr : Int := r * r * r + c2 * r * r + c1 * r + c0
      have hpr_nz : pr % (p : Int) ≠ 0 := hirred r
      obtain ⟨invPr, hinvPr⟩ := prime_exists_inv_int hp hpr_nz
      have h2sub : (pr * invPr - 1) % (p : Int) = 0 := by
        rw [Int.sub_emod, hinvPr, Int.emod_eq_of_lt (by omega) (by omega : (1 : Int) < (p : Int)), Int.sub_self]; simp
      obtain ⟨k2, hk2'⟩ := int_eq_mul_of_mod_zero h2sub
      have hk2 : pr * invPr = 1 + (p : Int) * k2 := by omega
      let sc : Int := -inv1 * invPr
      let q0 : Int := r * r + c2 * r + c1
      let q1 : Int := r + c2
      let q2 : Int := 1
      refine ⟨⟨sc * q0, sc * q1, sc * q2⟩, ?_, ?_, ?_⟩
      · unfold mul mulT; simp only
        have hstep : (u0 * (sc * q0) + u1 * (-c0 * (sc * q2)) + 0 * (-c0 * (sc * q1 - c2 * (sc * q2)))) - 1
                   = (p : Int) * (k2 + k1 * (1 + (p : Int) * k2) + k1 * (u0 * inv1 * invPr * q0)) := by
          have hpr_def : pr = r * q0 + c0 := by dsimp only [pr, q0]; grind
          have hpoly6 : ∀ a0 a1 i1 iP d0 qq : Int,
              a0 * ((-i1 * iP) * qq) + a1 * (-d0 * ((-i1 * iP) * 1))
              = (a1 * i1) * (((-a0 * i1) * qq + d0) * iP) + (a1 * i1 - 1) * (a0 * i1 * iP * qq) := by
            intro a0 a1 i1 iP d0 qq; grind
          have h1 : u0 * (sc * q0) + u1 * (-c0 * (sc * q2))
                  = (u1 * inv1) * (pr * invPr) + (u1 * inv1 - 1) * (u0 * inv1 * invPr * q0) := by
            rw [hpr_def]
            exact hpoly6 u0 u1 inv1 invPr c0 q0
          rw [Int.zero_mul, Int.add_zero, h1, hk1, hk2]; grind
        rw [hstep]; exact Int.mul_emod_right _ _
      · unfold mul mulT; simp only
        have hstep : u0 * (sc * q1) + u1 * (sc * q0 - c1 * (sc * q2))
                     + 0 * (-c0 * (sc * q2) - c1 * (sc * q1 - c2 * (sc * q2)))
                   = (p : Int) * (-k1 * u0 * sc * q1) := by
          have : u0 * (sc * q1) + u1 * (sc * q0 - c1 * (sc * q2))
               = (1 - u1 * inv1) * u0 * sc * q1 := by
            dsimp only [q0, q1, q2, r]; grind
          rw [Int.zero_mul, Int.add_zero, this, hk1]; grind
        rw [hstep]; exact Int.mul_emod_right _ _
      · unfold mul mulT; simp only
        have hstep : u0 * (sc * q2) + u1 * (sc * q1 - c2 * (sc * q2))
                     + 0 * (sc * q0 - c1 * (sc * q2) - c2 * (sc * q1 - c2 * (sc * q2)))
                   = (p : Int) * (-k1 * u0 * sc) := by
          have : u0 * (sc * q2) + u1 * (sc * q1 - c2 * (sc * q2))
               = (1 - u1 * inv1) * u0 * sc := by
            dsimp only [q1, q2, r]; grind
          rw [Int.zero_mul, Int.add_zero, this, hk1]; grind
        rw [hstep]; exact Int.mul_emod_right _ _
  -- Now handle general `a = ⟨x0, x1, x2⟩`
  by_cases hx2 : a.x2 % (p : Int) = 0
  · have hlin_nz : a.x0 % (p : Int) ≠ 0 ∨ a.x1 % (p : Int) ≠ 0 := by
      rcases hnz with h | h | h; exact Or.inl h; exact Or.inr h; exact absurd hx2 h
    obtain ⟨b, hb0, hb1, hb2⟩ := hlin a.x0 a.x1 hlin_nz
    have hcon := mul_mod_congr_left c2 c1 c0 p a ⟨a.x0, a.x1, 0⟩ b
      (by simp) (by simp) (by simpa using hx2)
    refine ⟨b, ?_, ?_, ?_⟩
    · have : (mul c2 c1 c0 a b).x0 - 1 = ((mul c2 c1 c0 a b).x0 - (mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x0)
                                        + ((mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x0 - 1) := by omega
      rw [this]; exact int_mod_add_zero hcon.1 hb0
    · have : (mul c2 c1 c0 a b).x1 = ((mul c2 c1 c0 a b).x1 - (mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x1)
                                    + (mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x1 := by omega
      rw [this]; exact int_mod_add_zero hcon.2.1 hb1
    · have : (mul c2 c1 c0 a b).x2 = ((mul c2 c1 c0 a b).x2 - (mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x2)
                                    + (mul c2 c1 c0 ⟨a.x0, a.x1, 0⟩ b).x2 := by omega
      rw [this]; exact int_mod_add_zero hcon.2.2 hb2
  · -- Quadratic case: x2 ≢ 0 (mod p). Divide P(T) by monic x2⁻¹ * a(T) = T^2 + b1 T + b0!
    obtain ⟨inv2, hinv2⟩ := prime_exists_inv_int hp hx2
    have h2sub : (a.x2 * inv2 - 1) % (p : Int) = 0 := by
      rw [Int.sub_emod, hinv2, Int.emod_eq_of_lt (by omega) (by omega : (1 : Int) < (p : Int)), Int.sub_self]; simp
    obtain ⟨k2, hk2'⟩ := int_eq_mul_of_mod_zero h2sub
    have hk2 : a.x2 * inv2 = 1 + (p : Int) * k2 := by omega
    let b0 : Int := a.x0 * inv2
    let b1 : Int := a.x1 * inv2
    let d : Int := c2 - b1
    let s0 : Int := c0 - b0 * d
    let s1 : Int := c1 - b0 - b1 * d
    -- Check that (s0, s1) ≢ (0, 0) mod p, since P(-d) = s0 - s1 * d!
    have hs_nz : s0 % (p : Int) ≠ 0 ∨ s1 % (p : Int) ≠ 0 := by
      by_cases hs0 : s0 % (p : Int) = 0
      · by_cases hs1 : s1 % (p : Int) = 0
        · exfalso
          have hP : (-d) * (-d) * (-d) + c2 * (-d) * (-d) + c1 * (-d) + c0 = s0 - s1 * d := by
            dsimp only [s0, s1, d]; grind
          have hP0 : ((-d) * (-d) * (-d) + c2 * (-d) * (-d) + c1 * (-d) + c0) % (p : Int) = 0 := by
            rw [hP]
            have h1 : (s1 * d) % (p : Int) = 0 := by rw [Int.mul_emod, hs1, Int.zero_mul]; simp
            exact int_mod_sub_zero hs0 h1
          exact hirred (-d) hP0
        · exact Or.inr hs1
      · exact Or.inl hs0
    -- Verify a * ⟨-d * inv2, -inv2, 0⟩ ≡ ⟨s0, s1, 0⟩ (mod p)!
    let qfac : F3 := ⟨-d * inv2, -inv2, 0⟩
    have hrem : ((mul c2 c1 c0 a qfac).x0 - s0) % (p : Int) = 0 ∧
                ((mul c2 c1 c0 a qfac).x1 - s1) % (p : Int) = 0 ∧
                (mul c2 c1 c0 a qfac).x2 % (p : Int) = 0 := by
      unfold mul mulT qfac; simp only
      refine ⟨?_, ?_, ?_⟩
      · have : (a.x0 * (-d * inv2) + a.x1 * (-c0 * 0) + a.x2 * (-c0 * (-inv2 - c2 * 0))) - s0
             = (p : Int) * (k2 * c0) := by
          dsimp only [s0, b0]
          have h1 : a.x0 * (-d * inv2) + a.x1 * (-c0 * 0) + a.x2 * (-c0 * (-inv2 - c2 * 0)) - (c0 - a.x0 * inv2 * d)
                  = (a.x2 * inv2 - 1) * c0 := by grind
          rw [h1, hk2]; grind
        rw [this]; exact Int.mul_emod_right _ _
      · have : (a.x0 * (-inv2) + a.x1 * (-d * inv2 - c1 * 0) + a.x2 * (-c0 * 0 - c1 * (-inv2 - c2 * 0))) - s1
             = (p : Int) * (k2 * c1) := by
          dsimp only [s1, b0, b1]
          have h1 : a.x0 * (-inv2) + a.x1 * (-d * inv2 - c1 * 0) + a.x2 * (-c0 * 0 - c1 * (-inv2 - c2 * 0))
                  - (c1 - a.x0 * inv2 - a.x1 * inv2 * d)
                  = (a.x2 * inv2 - 1) * c1 := by grind
          rw [h1, hk2]; grind
        rw [this]; exact Int.mul_emod_right _ _
      · have : a.x0 * 0 + a.x1 * (-inv2 - c2 * 0) + a.x2 * (-d * inv2 - c1 * 0 - c2 * (-inv2 - c2 * 0))
             = (p : Int) * (k2 * (c2 - d)) := by
          dsimp only [d, b1]
          have h1 : a.x0 * 0 + a.x1 * (-inv2 - c2 * 0)
                  + a.x2 * (-(c2 - a.x1 * inv2) * inv2 - c1 * 0 - c2 * (-inv2 - c2 * 0))
                  = (a.x2 * inv2 - 1) * (a.x1 * inv2) := by grind
          have h2 : c2 - (c2 - a.x1 * inv2) = a.x1 * inv2 := by grind
          rw [h1, h2, hk2]; grind
        rw [this]; exact Int.mul_emod_right _ _
    obtain ⟨γ, hγ0, hγ1, hγ2⟩ := hlin s0 s1 hs_nz
    refine ⟨mul c2 c1 c0 qfac γ, ?_, ?_, ?_⟩
    · rw [← mul_assoc_alg]
      have hcon := mul_mod_congr_left c2 c1 c0 p (mul c2 c1 c0 a qfac) ⟨s0, s1, 0⟩ γ
        hrem.1 hrem.2.1 (by simpa using hrem.2.2)
      have : (mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x0 - 1
           = ((mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x0 - (mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x0)
             + ((mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x0 - 1) := by omega
      rw [this]; exact int_mod_add_zero hcon.1 hγ0
    · rw [← mul_assoc_alg]
      have hcon := mul_mod_congr_left c2 c1 c0 p (mul c2 c1 c0 a qfac) ⟨s0, s1, 0⟩ γ
        hrem.1 hrem.2.1 (by simpa using hrem.2.2)
      have : (mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x1
           = ((mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x1 - (mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x1)
             + (mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x1 := by omega
      rw [this]; exact int_mod_add_zero hcon.2.1 hγ1
    · rw [← mul_assoc_alg]
      have hcon := mul_mod_congr_left c2 c1 c0 p (mul c2 c1 c0 a qfac) ⟨s0, s1, 0⟩ γ
        hrem.1 hrem.2.1 (by simpa using hrem.2.2)
      have : (mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x2
           = ((mul c2 c1 c0 (mul c2 c1 c0 a qfac) γ).x2 - (mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x2)
             + (mul c2 c1 c0 ⟨s0, s1, 0⟩ γ).x2 := by omega
      rw [this]; exact int_mod_add_zero hcon.2.2 hγ2

/-- **Strict Anisotropy of the Companion Cubic Norm Form (`∀ p` prime):**
    If `P(T) = T^3 + c₂ T^2 + c₁ T + c₀` has no root mod `p`, then
    `N_P(a) ≡ 0 (mod p) → a ≡ (0, 0, 0) (mod p)`. -/
theorem cubicNorm_anisotropic {p : Nat} (hp : IsPrime p) (c2 c1 c0 : Int)
    (hirred : ∀ r : Int, (r * r * r + c2 * r * r + c1 * r + c0) % (p : Int) ≠ 0)
    (a : F3) (h0 : cubicNorm c2 c1 c0 a % (p : Int) = 0) :
    a.x0 % (p : Int) = 0 ∧ a.x1 % (p : Int) = 0 ∧ a.x2 % (p : Int) = 0 := by
  by_cases hzero : a.x0 % (p : Int) = 0 ∧ a.x1 % (p : Int) = 0 ∧ a.x2 % (p : Int) = 0
  · exact hzero
  · exfalso
    have hnz : a.x0 % (p : Int) ≠ 0 ∨ a.x1 % (p : Int) ≠ 0 ∨ a.x2 % (p : Int) ≠ 0 := by
      by_cases h0' : a.x0 % (p : Int) = 0
      · by_cases h1' : a.x1 % (p : Int) = 0
        · right; right; intro h2'; exact hzero ⟨h0', h1', h2'⟩
        · exact Or.inr (Or.inl h1')
      · exact Or.inl h0'
    obtain ⟨b, hb0, hb1, hb2⟩ := exists_inv_mod_cubic hp c2 c1 c0 hirred a hnz
    have hnorm1 : cubicNorm c2 c1 c0 ⟨1, 0, 0⟩ = 1 := by
      unfold cubicNorm mulT det3; grind
    have hcong := cubicNorm_mod_congr c2 c1 c0 p (mul c2 c1 c0 a b) ⟨1, 0, 0⟩ hb0 (by simpa using hb1) (by simpa using hb2)
    rw [cubicNorm_mul, hnorm1] at hcong
    have hmul0 : (cubicNorm c2 c1 c0 a * cubicNorm c2 c1 c0 b) % (p : Int) = 0 := by
      rw [Int.mul_emod, h0, Int.zero_mul]; simp
    have h1mod : (1 : Int) % (p : Int) = 1 := Int.emod_eq_of_lt (by omega) (by have := hp.1; omega)
    have hsub1 : (0 - (1 : Int)) % (p : Int) = 0 := by
      rw [Int.sub_emod] at hcong
      rw [hmul0, h1mod] at hcong
      simpa [h1mod] using hcong
    have hneg1 : (-1 : Int) % (p : Int) = (p : Int) - 1 := by
      have hp2 : 2 ≤ p := hp.1
      have : (-1 : Int) = (p : Int) * (-1) + ((p : Int) - 1) := by omega
      rw [this, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    have hp2 : 2 ≤ p := hp.1
    simp only [Int.zero_sub] at hsub1
    omega

end F3

/-! ### 4. Shi–Dong (2026) Unconditional Quartic Symmetric 4-AP Colorings (`∀ p ≥ 5` prime) -/

/-- **Theorem 2A (Shi–Dong 2026 over `𝔽_p^4`, Unconditional for ALL Primes `p ≥ 5`):**
    For every prime `p ≥ 5`, there exists a `p`-coloring `χ : ℤ⁴ → [0, p)` (depends only
    on residues mod `p`) such that NO non-trivial 4-AP `(x, x+v, x+2v, x+3v)` in `𝔽_p^4`
    is symmetrically colored (`χ(x) = χ(x+3v) ∧ χ(x+v) = χ(x+2v)`). -/
theorem shi_dong_2026_fp4_abba_p_colors (p : Nat) (hp : IsPrime p) (hp5 : 5 ≤ p) :
    ∃ χ : Int → Int → Int → Int → Nat,
      (∀ x0 x1 x2 x3, χ x0 x1 x2 x3 < p) ∧
      (∀ x0 x1 x2 x3 v0 v1 v2 v3,
        χ x0 x1 x2 x3 = χ (x0 + 3 * v0) (x1 + 3 * v1) (x2 + 3 * v2) (x3 + 3 * v3) →
        χ (x0 + v0) (x1 + v1) (x2 + v2) (x3 + v3) = χ (x0 + 2 * v0) (x1 + 2 * v1) (x2 + 2 * v2) (x3 + 2 * v3) →
        v0 % (p : Int) = 0 ∧ v1 % (p : Int) = 0 ∧ v2 % (p : Int) = 0 ∧ v3 % (p : Int) = 0) := by
  obtain ⟨c2, c1, c0, _, _, _, hirred⟩ := exists_root_free_cubic_mod p hp.1
  let χ : Int → Int → Int → Int → Nat := fun x0 x1 x2 x3 =>
    ((F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0, x1, x2⟩ + x3) % (p : Int)).toNat
  have hp_pos : (0 : Int) < (p : Int) := by omega
  refine ⟨χ, ?_, ?_⟩
  · intro x0 x1 x2 x3
    dsimp only [χ]
    have h0 := Int.emod_nonneg (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0, x1, x2⟩ + x3) (by omega : (p : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0, x1, x2⟩ + x3) hp_pos
    omega
  · intro x0 x1 x2 x3 v0 v1 v2 v3 h03 h12
    -- Extract mod-p congruences from χ equality
    have toMod : ∀ A B : Int, (A % (p : Int)).toNat = (B % (p : Int)).toNat → (A - B) % (p : Int) = 0 := by
      intro A B heq
      have hA0 := Int.emod_nonneg A (by omega : (p : Int) ≠ 0)
      have hB0 := Int.emod_nonneg B (by omega : (p : Int) ≠ 0)
      have hAB : A % (p : Int) = B % (p : Int) := by
        have h1 := Int.toNat_of_nonneg hA0
        have h2 := Int.toNat_of_nonneg hB0
        omega
      rw [Int.sub_emod, hAB, Int.sub_self]; simp
    have hm03 := toMod _ _ h03.symm
    have hm12 := toMod _ _ h12.symm
    let a : F3 := ⟨x0, x1, x2⟩
    let v : F3 := ⟨v0, v1, v2⟩
    -- Eliminate v3: (N(a+3v) + x3 + 3v3 - (N(a) + x3)) - 3*(N(a+2v) + x3 + 2v3 - (N(a+v) + x3 + v3)) = 6 N(v) ≡ 0 (mod p)!
    have h6Nv : (6 * F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) v) % (p : Int) = 0 := by
      have hid := F3.cubicNorm_third_diff (c2 : Int) (c1 : Int) (c0 : Int) a v
      have hlin : ((F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) (F3.add a (F3.scale 3 v)) + (x3 + 3 * v3))
                   - (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) a + x3))
                - 3 * ((F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) (F3.add a (F3.scale 2 v)) + (x3 + 2 * v3))
                       - (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) (F3.add a (F3.scale 1 v)) + (x3 + v3)))
                = 6 * F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) v := by
        rw [← hid]; grind
      have hA : (F3.add a (F3.scale 3 v)) = ⟨x0 + 3 * v0, x1 + 3 * v1, x2 + 3 * v2⟩ := by rfl
      have hB : (F3.add a (F3.scale 2 v)) = ⟨x0 + 2 * v0, x1 + 2 * v1, x2 + 2 * v2⟩ := by rfl
      have hC : (F3.add a (F3.scale 1 v)) = ⟨x0 + v0, x1 + v1, x2 + v2⟩ := by
        unfold F3.add F3.scale a v; simp
      rw [hA, hB, hC] at hlin
      rw [← hlin]
      have h3m : (3 * ((F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + 2 * v0, x1 + 2 * v1, x2 + 2 * v2⟩ + (x3 + 2 * v3))
                     - (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + v0, x1 + v1, x2 + v2⟩ + (x3 + v3)))) % (p : Int) = 0 := by
        rw [Int.mul_emod, hm12, Int.mul_zero]; simp
      exact int_mod_sub_zero hm03 h3m
    -- Since p ≥ 5 is prime, 6 % p ≠ 0 (if p = 5 then 6%5=1; if p ≥ 7 then 6%p=6 ≠ 0)
    have h6_nz : (6 : Int) % (p : Int) ≠ 0 := by
      by_cases h5 : p = 5
      · subst h5; decide
      · by_cases h6 : p = 6
        · exfalso; subst h6; exact hp.2 2 (by decide) (by decide) (by decide)
        · have hp7 : 7 ≤ p := by omega
          rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
    have hNv0 : F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) v % (p : Int) = 0 := by
      rcases prime_dvd_mul_int hp h6Nv with h6z | hNz
      · exact absurd h6z h6_nz
      · exact hNz
    have ⟨hv0, hv1, hv2⟩ := F3.cubicNorm_anisotropic hp (c2 : Int) (c1 : Int) (c0 : Int) hirred v hNv0
    -- Now v' ≡ 0 (mod p) ⇒ N(a + 2v) ≡ N(a + v) (mod p) ⇒ v3 ≡ 0 (mod p)!
    have hN12 := F3.cubicNorm_mod_congr (c2 : Int) (c1 : Int) (c0 : Int) p
      ⟨x0 + 2 * v0, x1 + 2 * v1, x2 + 2 * v2⟩ ⟨x0 + v0, x1 + v1, x2 + v2⟩
      (by have : x0 + 2 * v0 - (x0 + v0) = v0 := by omega
          rw [this]; exact hv0)
      (by have : x1 + 2 * v1 - (x1 + v1) = v1 := by omega
          rw [this]; exact hv1)
      (by have : x2 + 2 * v2 - (x2 + v2) = v2 := by omega
          rw [this]; exact hv2)
    have hv3 : v3 % (p : Int) = 0 := by
      have hdiff : ((F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + 2 * v0, x1 + 2 * v1, x2 + 2 * v2⟩ + (x3 + 2 * v3))
                  - (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + v0, x1 + v1, x2 + v2⟩ + (x3 + v3)))
                 - (F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + 2 * v0, x1 + 2 * v1, x2 + 2 * v2⟩
                  - F3.cubicNorm (c2 : Int) (c1 : Int) (c0 : Int) ⟨x0 + v0, x1 + v1, x2 + v2⟩)
                 = v3 := by omega
      rw [← hdiff]; exact int_mod_sub_zero hm12 hN12
    exact ⟨hv0, hv1, hv2, hv3⟩

/-- **Exact `B = 5` Carry-Guard Reduction Lemma (`∀ p ≥ 1`):**
    If `(y0, y1, y2, y3)` is an integer 4-AP (`y_{t+1} - y_t = d`) whose base-`p` least
    significant digits satisfy `(5 * r_0) / p = (5 * r_3) / p` and `(5 * r_1) / p = (5 * r_2) / p`,
    then `(r_0, r_1, r_2, r_3)` is an EXACT integer 4-AP AND `(y_0 / p, y_1 / p, y_2 / p, y_3 / p)`
    is ALSO an exact integer 4-AP! -/
theorem carry_guard_B5_step (p : Nat) (hp : 1 ≤ p) (y0 y1 y2 y3 d : Int)
    (h1 : y1 = y0 + d) (h2 : y2 = y1 + d) (h3 : y3 = y2 + d)
    (hb03 : (5 * (y0 % (p : Int))) / (p : Int) = (5 * (y3 % (p : Int))) / (p : Int))
    (hb12 : (5 * (y1 % (p : Int))) / (p : Int) = (5 * (y2 % (p : Int))) / (p : Int)) :
    let r0 := y0 % (p : Int)
    let r1 := y1 % (p : Int)
    let r2 := y2 % (p : Int)
    let r3 := y3 % (p : Int)
    (r1 - r0 = r2 - r1 ∧ r2 - r1 = r3 - r2) ∧
    (y1 / (p : Int) - y0 / (p : Int) = y2 / (p : Int) - y1 / (p : Int) ∧
     y2 / (p : Int) - y1 / (p : Int) = y3 / (p : Int) - y2 / (p : Int)) := by
  intro r0 r1 r2 r3
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hr0_lo : 0 ≤ r0 := Int.emod_nonneg y0 (by omega)
  have hr0_hi : r0 < (p : Int) := Int.emod_lt_of_pos y0 hp_pos
  have hr1_lo : 0 ≤ r1 := Int.emod_nonneg y1 (by omega)
  have hr1_hi : r1 < (p : Int) := Int.emod_lt_of_pos y1 hp_pos
  have hr2_lo : 0 ≤ r2 := Int.emod_nonneg y2 (by omega)
  have hr2_hi : r2 < (p : Int) := Int.emod_lt_of_pos y2 hp_pos
  have hr3_lo : 0 ≤ r3 := Int.emod_nonneg y3 (by omega)
  have hr3_hi : r3 < (p : Int) := Int.emod_lt_of_pos y3 hp_pos
  -- Step 1: From equal 5-buckets, 5 |r3 - r0| < p and 5 |r2 - r1| < p!
  have h5_03 : -(p : Int) < 5 * (r3 - r0) ∧ 5 * (r3 - r0) < (p : Int) := by
    have ha := Int.mul_ediv_add_emod (5 * r0) (p : Int)
    have hb := Int.mul_ediv_add_emod (5 * r3) (p : Int)
    have hm0 := Int.emod_nonneg (5 * r0) (by omega : (p : Int) ≠ 0)
    have hm0' := Int.emod_lt_of_pos (5 * r0) hp_pos
    have hm3 := Int.emod_nonneg (5 * r3) (by omega : (p : Int) ≠ 0)
    have hm3' := Int.emod_lt_of_pos (5 * r3) hp_pos
    have hq_eq : (p : Int) * ((5 * r0) / (p : Int)) = (p : Int) * ((5 * r3) / (p : Int)) :=
      congrArg ((p : Int) * ·) hb03
    omega
  have h5_12 : -(p : Int) < 5 * (r2 - r1) ∧ 5 * (r2 - r1) < (p : Int) := by
    have ha := Int.mul_ediv_add_emod (5 * r1) (p : Int)
    have hb := Int.mul_ediv_add_emod (5 * r2) (p : Int)
    have hm1 := Int.emod_nonneg (5 * r1) (by omega : (p : Int) ≠ 0)
    have hm1' := Int.emod_lt_of_pos (5 * r1) hp_pos
    have hm2 := Int.emod_nonneg (5 * r2) (by omega : (p : Int) ≠ 0)
    have hm2' := Int.emod_lt_of_pos (5 * r2) hp_pos
    have hq_eq : (p : Int) * ((5 * r1) / (p : Int)) = (p : Int) * ((5 * r2) / (p : Int)) :=
      congrArg ((p : Int) * ·) hb12
    omega
  -- Step 2: D = (r3 - r0) - 3*(r2 - r1) satisfies D ≡ 0 (mod p) AND 5*|D| < 4p < 5p ⇒ D = 0!
  have hD_mod : ((r3 - r0) - 3 * (r2 - r1)) % (p : Int) = 0 := by
    have hq0 := Int.mul_ediv_add_emod y0 (p : Int)
    have hq1 := Int.mul_ediv_add_emod y1 (p : Int)
    have hq2 := Int.mul_ediv_add_emod y2 (p : Int)
    have hq3 := Int.mul_ediv_add_emod y3 (p : Int)
    have heq : (r3 - r0) - 3 * (r2 - r1)
             = (p : Int) * (3 * (y2 / (p : Int) - y1 / (p : Int)) - (y3 / (p : Int) - y0 / (p : Int))) := by
      have : (y3 - y0) - 3 * (y2 - y1) = 0 := by omega
      dsimp only [r0, r1, r2, r3]; grind
    rw [heq]; exact Int.mul_emod_right _ _
  have hD0 : r3 - r0 = 3 * (r2 - r1) := by
    obtain ⟨kD, hkD⟩ := int_eq_mul_of_mod_zero hD_mod
    have hlt : -(p : Int) < (p : Int) * kD ∧ (p : Int) * kD < (p : Int) := by omega
    have hkD0 : kD = 0 := by
      by_cases hp1 : 1 ≤ kD
      · have hle : (p : Int) * 1 ≤ (p : Int) * kD := Int.mul_le_mul_of_nonneg_left hp1 (by omega : (0 : Int) ≤ (p : Int))
        omega
      · by_cases hm1 : kD ≤ -1
        · have hle : (p : Int) * kD ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hm1 (by omega : (0 : Int) ≤ (p : Int))
          omega
        · omega
    rw [hkD0, Int.mul_zero] at hkD; omega
  -- Step 3: Let δ = r2 - r1. Then (r1 - r0) - δ = p * k and (r3 - r2) - δ = -p * k with |r_i - r_j| < p ⇒ k = 0!
  have h10_mod : ((r1 - r0) - (r2 - r1)) % (p : Int) = 0 := by
    have hq0 := Int.mul_ediv_add_emod y0 (p : Int)
    have hq1 := Int.mul_ediv_add_emod y1 (p : Int)
    have hq2 := Int.mul_ediv_add_emod y2 (p : Int)
    have heq : (r1 - r0) - (r2 - r1)
             = (p : Int) * ((y2 / (p : Int) - y1 / (p : Int)) - (y1 / (p : Int) - y0 / (p : Int))) := by
      have : (y1 - y0) - (y2 - y1) = 0 := by omega
      dsimp only [r0, r1, r2]; grind
    rw [heq]; exact Int.mul_emod_right _ _
  have hstep_r : r1 - r0 = r2 - r1 ∧ r2 - r1 = r3 - r2 := by
    obtain ⟨k1, hk1⟩ := int_eq_mul_of_mod_zero h10_mod
    have hk1_0 : k1 = 0 := by
      by_cases hge1 : 1 ≤ k1
      · have hpm : (p : Int) * 1 ≤ (p : Int) * k1 := Int.mul_le_mul_of_nonneg_left hge1 (by omega : (0 : Int) ≤ (p : Int))
        omega
      · by_cases hle1 : k1 ≤ -1
        · have hpm : (p : Int) * k1 ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : Int) ≤ (p : Int))
          omega
        · omega
    rw [hk1_0, Int.mul_zero] at hk1; omega
  have hstep_q : y1 / (p : Int) - y0 / (p : Int) = y2 / (p : Int) - y1 / (p : Int) ∧
                 y2 / (p : Int) - y1 / (p : Int) = y3 / (p : Int) - y2 / (p : Int) := by
    have hq0 := Int.mul_ediv_add_emod y0 (p : Int)
    have hq1 := Int.mul_ediv_add_emod y1 (p : Int)
    have hq2 := Int.mul_ediv_add_emod y2 (p : Int)
    have hq3 := Int.mul_ediv_add_emod y3 (p : Int)
    have ha : (p : Int) * (y1 / (p : Int) - y0 / (p : Int)) = (p : Int) * (y2 / (p : Int) - y1 / (p : Int)) := by
      dsimp only [r0, r1, r2] at hstep_r; grind
    have hb : (p : Int) * (y2 / (p : Int) - y1 / (p : Int)) = (p : Int) * (y3 / (p : Int) - y2 / (p : Int)) := by
      dsimp only [r1, r2, r3] at hstep_r; grind
    exact ⟨Int.eq_of_mul_eq_mul_left (by omega) ha, Int.eq_of_mul_eq_mul_left (by omega) hb⟩
  exact ⟨hstep_r, hstep_q⟩

/-- **Theorem 2B (Shi–Dong 2026 over `[0, p^4) ⊂ ℤ`, Unconditional for ALL Primes `p ≥ 5`):**
    For EVERY prime `p ≥ 5`, there exists an explicit coloring `C : Nat → Nat` using ONLY
    `125 * p` colors (`125 * N^{1/4}` for `N = p^4`) such that NO non-trivial integer 4-AP
    `(x, x+d, x+2d, x+3d)` in `[0, p^4)` with `d > 0` is symmetrically colored
    (`C(x) = C(x+3d) ∧ C(x+d) = C(x+2d)`). -/
theorem shi_dong_2026_int_p4_abba_125p_colors (p : Nat) (hp : IsPrime p) (hp5 : 5 ≤ p) :
    ∃ C : Nat → Nat,
      (∀ x, C x < 125 * p) ∧
      (∀ x d, 0 < d → x + 3 * d < p * p * p * p →
        ¬(C x = C (x + 3 * d) ∧ C (x + d) = C (x + 2 * d))) := by
  obtain ⟨χ, hχ_lt, hχ_abba⟩ := shi_dong_2026_fp4_abba_p_colors p hp hp5
  have hp_pos : 0 < p := by omega
  let d0 (x : Nat) : Nat := x % p
  let d1 (x : Nat) : Nat := (x / p) % p
  let d2 (x : Nat) : Nat := (x / (p * p)) % p
  let d3 (x : Nat) : Nat := x / (p * p * p)
  let b (r : Nat) : Nat := (5 * r) / p
  let C (x : Nat) : Nat :=
    (((b (d0 x) * 5 + b (d1 x)) * 5 + b (d2 x)) * p) + χ (d0 x) (d1 x) (d2 x) (d3 x)
  have hb_lt : ∀ r, r < p → b r < 5 := by
    intro r hr; dsimp only [b]; exact Nat.div_lt_of_lt_mul (by omega)
  refine ⟨C, ?_, ?_⟩
  · intro x
    dsimp only [C]
    have h0 : b (d0 x) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
    have h1 : b (d1 x) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
    have h2 : b (d2 x) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
    have h3 : χ (d0 x) (d1 x) (d2 x) (d3 x) < p := hχ_lt _ _ _ _
    have hidx : (b (d0 x) * 5 + b (d1 x)) * 5 + b (d2 x) ≤ 124 := by omega
    have hmul : ((b (d0 x) * 5 + b (d1 x)) * 5 + b (d2 x)) * p ≤ 124 * p := Nat.mul_le_mul_right p hidx
    omega
  · intro x d hd hlt ⟨hC03, hC12⟩
    -- Unpack equal buckets and χ values from `C x = C (x + 3*d)` and `C (x+d) = C (x+2*d)`!
    have unpack : ∀ u v : Nat, C u = C v →
        b (d0 u) = b (d0 v) ∧ b (d1 u) = b (d1 v) ∧ b (d2 u) = b (d2 v) ∧
        χ (d0 u) (d1 u) (d2 u) (d3 u) = χ (d0 v) (d1 v) (d2 v) (d3 v) := by
      intro u v heq
      dsimp only [C] at heq
      have hχu := hχ_lt (d0 u) (d1 u) (d2 u) (d3 u)
      have hχv := hχ_lt (d0 v) (d1 v) (d2 v) (d3 v)
      have hχ_eq : χ (d0 u) (d1 u) (d2 u) (d3 u) = χ (d0 v) (d1 v) (d2 v) (d3 v) := by
        have h1 : C u % p = χ (d0 u) (d1 u) (d2 u) (d3 u) := by
          dsimp only [C]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hχu]
        have h2 : C v % p = χ (d0 v) (d1 v) (d2 v) (d3 v) := by
          dsimp only [C]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hχv]
        dsimp only [C] at h1 h2; rw [← h1, ← h2, heq]
      have hq_eq : (b (d0 u) * 5 + b (d1 u)) * 5 + b (d2 u) = (b (d0 v) * 5 + b (d1 v)) * 5 + b (d2 v) := by
        have hmul : ((b (d0 u) * 5 + b (d1 u)) * 5 + b (d2 u)) * p
                  = ((b (d0 v) * 5 + b (d1 v)) * 5 + b (d2 v)) * p := by omega
        exact Nat.eq_of_mul_eq_mul_right hp_pos hmul
      have hu0 := hb_lt _ (Nat.mod_lt x hp_pos)
      have hbu0 := hb_lt _ (Nat.mod_lt (d0 u) hp_pos)
      have hbu1 := hb_lt _ (Nat.mod_lt (d1 u) hp_pos)
      have hbu2 := hb_lt _ (Nat.mod_lt (d2 u) hp_pos)
      have hbv0 := hb_lt _ (Nat.mod_lt (d0 v) hp_pos)
      have hbv1 := hb_lt _ (Nat.mod_lt (d1 v) hp_pos)
      have hbv2 := hb_lt _ (Nat.mod_lt (d2 v) hp_pos)
      --Wait: d0 u < p directly:
      have hdu0 : b (d0 u) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      have hdu1 : b (d1 u) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      have hdu2 : b (d2 u) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      have hdv0 : b (d0 v) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      have hdv1 : b (d1 v) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      have hdv2 : b (d2 v) < 5 := hb_lt _ (Nat.mod_lt _ hp_pos)
      exact ⟨by omega, by omega, by omega, hχ_eq⟩
    obtain ⟨hb0_03, hb1_03, hb2_03, hχ_03⟩ := unpack x (x + 3 * d) hC03
    obtain ⟨hb0_12, hb1_12, hb2_12, hχ_12⟩ := unpack (x + d) (x + 2 * d) hC12
    -- Apply carry_guard_B5_step THREE TIMES (digits 0, 1, 2)!
    have cast_div : ∀ n : Nat, (n : Int) / (p : Int) = ((n / p : Nat) : Int) := fun n => (Int.natCast_ediv n p).symm
    have cast_mod : ∀ n : Nat, (n : Int) % (p : Int) = ((n % p : Nat) : Int) := fun n => (Int.natCast_emod n p).symm
    have bucket_int : ∀ u v : Nat, b (u % p) = b (v % p) →
        (5 * ((u : Int) % (p : Int))) / (p : Int) = (5 * ((v : Int) % (p : Int))) / (p : Int) := by
      intro u v hbv
      rw [cast_mod, cast_mod]
      have h1 : (5 : Int) * ((u % p : Nat) : Int) = ((5 * (u % p) : Nat) : Int) := by rw [Int.natCast_mul]; rfl
      have h2 : (5 : Int) * ((v % p : Nat) : Int) = ((5 * (v % p) : Nat) : Int) := by rw [Int.natCast_mul]; rfl
      rw [h1, h2, ← Int.natCast_ediv, ← Int.natCast_ediv]
      exact congrArg Int.ofNat hbv
    -- Level 0: y_t = x + t*d
    have hL0 := carry_guard_B5_step p (by omega)
      (x : Int) ((x + d : Nat) : Int) ((x + 2 * d : Nat) : Int) ((x + 3 * d : Nat) : Int) (d : Int)
      (by omega) (by omega) (by omega)
      (bucket_int x (x + 3 * d) hb0_03) (bucket_int (x + d) (x + 2 * d) hb0_12)
    -- Level 1: y_t = (x + t*d) / p
    let q1_0 := x / p
    let q1_1 := (x + d) / p
    let q1_2 := (x + 2 * d) / p
    let q1_3 := (x + 3 * d) / p
    let d_1 : Int := (q1_1 : Int) - (q1_0 : Int)
    have hL1_ap1 : (q1_1 : Int) = (q1_0 : Int) + d_1 := by omega
    have hL1_ap2 : (q1_2 : Int) = (q1_1 : Int) + d_1 := by
      have := hL0.2.1; rw [cast_div, cast_div, cast_div] at this; dsimp only [q1_0, q1_1, q1_2, d_1]; omega
    have hL1_ap3 : (q1_3 : Int) = (q1_2 : Int) + d_1 := by
      have := hL0.2.2; rw [cast_div, cast_div, cast_div] at this; dsimp only [q1_1, q1_2, q1_3, d_1]; omega
    have hL1 := carry_guard_B5_step p (by omega)
      (q1_0 : Int) (q1_1 : Int) (q1_2 : Int) (q1_3 : Int) d_1
      hL1_ap1 hL1_ap2 hL1_ap3
      (bucket_int q1_0 q1_3 hb1_03) (bucket_int q1_1 q1_2 hb1_12)
    -- Level 2: y_t = (x + t*d) / p^2 = q1_t / p
    have div_div_p : ∀ n : Nat, (n / p) / p = n / (p * p) := fun n => Nat.div_div_eq_div_mul n p p
    let q2_0 := x / (p * p)
    let q2_1 := (x + d) / (p * p)
    let q2_2 := (x + 2 * d) / (p * p)
    let q2_3 := (x + 3 * d) / (p * p)
    let d_2 : Int := (q2_1 : Int) - (q2_0 : Int)
    have hL2_ap1 : (q2_1 : Int) = (q2_0 : Int) + d_2 := by omega
    have hL2_ap2 : (q2_2 : Int) = (q2_1 : Int) + d_2 := by
      have := hL1.2.1; rw [cast_div, cast_div, cast_div] at this
      dsimp only [q1_0, q1_1, q1_2] at this; rw [div_div_p, div_div_p, div_div_p] at this
      dsimp only [q2_0, q2_1, q2_2, d_2]; omega
    have hL2_ap3 : (q2_3 : Int) = (q2_2 : Int) + d_2 := by
      have := hL1.2.2; rw [cast_div, cast_div, cast_div] at this
      dsimp only [q1_1, q1_2, q1_3] at this; rw [div_div_p, div_div_p, div_div_p] at this
      dsimp only [q2_1, q2_2, q2_3, d_2]; omega
    have hL2 := carry_guard_B5_step p (by omega)
      (q2_0 : Int) (q2_1 : Int) (q2_2 : Int) (q2_3 : Int) d_2
      hL2_ap1 hL2_ap2 hL2_ap3
      (bucket_int q2_0 q2_3 hb2_03) (bucket_int q2_1 q2_2 hb2_12)
    -- Now ALL FOUR digits form exact integer 4-APs!
    have div_div_p2 : ∀ n : Nat, (n / (p * p)) / p = n / (p * p * p) := fun n => Nat.div_div_eq_div_mul n (p * p) p
    let v0 : Int := ((d0 (x + d) : Nat) : Int) - ((d0 x : Nat) : Int)
    let v1 : Int := ((d1 (x + d) : Nat) : Int) - ((d1 x : Nat) : Int)
    let v2 : Int := ((d2 (x + d) : Nat) : Int) - ((d2 x : Nat) : Int)
    let v3 : Int := ((d3 (x + d) : Nat) : Int) - ((d3 x : Nat) : Int)
    have hd0_1 : ((d0 (x + d) : Nat) : Int) = ((d0 x : Nat) : Int) + v0 := by omega
    have hd0_2 : ((d0 (x + 2 * d) : Nat) : Int) = ((d0 x : Nat) : Int) + 2 * v0 := by
      have := hL0.1.1; rw [cast_mod, cast_mod, cast_mod] at this; dsimp only [d0, v0] at *; omega
    have hd0_3 : ((d0 (x + 3 * d) : Nat) : Int) = ((d0 x : Nat) : Int) + 3 * v0 := by
      have h1 := hL0.1.1; have h2 := hL0.1.2
      rw [cast_mod, cast_mod, cast_mod] at h1 h2; dsimp only [d0, v0] at *; omega
    have hd1_1 : ((d1 (x + d) : Nat) : Int) = ((d1 x : Nat) : Int) + v1 := by omega
    have hd1_2 : ((d1 (x + 2 * d) : Nat) : Int) = ((d1 x : Nat) : Int) + 2 * v1 := by
      have := hL1.1.1; rw [cast_mod, cast_mod, cast_mod] at this; dsimp only [d1, q1_0, q1_1, q1_2, v1] at *; omega
    have hd1_3 : ((d1 (x + 3 * d) : Nat) : Int) = ((d1 x : Nat) : Int) + 3 * v1 := by
      have h1 := hL1.1.1; have h2 := hL1.1.2
      rw [cast_mod, cast_mod, cast_mod] at h1 h2; dsimp only [d1, q1_0, q1_1, q1_2, q1_3, v1] at *; omega
    have hd2_1 : ((d2 (x + d) : Nat) : Int) = ((d2 x : Nat) : Int) + v2 := by omega
    have hd2_2 : ((d2 (x + 2 * d) : Nat) : Int) = ((d2 x : Nat) : Int) + 2 * v2 := by
      have := hL2.1.1; rw [cast_mod, cast_mod, cast_mod] at this; dsimp only [d2, q2_0, q2_1, q2_2, v2] at *; omega
    have hd2_3 : ((d2 (x + 3 * d) : Nat) : Int) = ((d2 x : Nat) : Int) + 3 * v2 := by
      have h1 := hL2.1.1; have h2 := hL2.1.2
      rw [cast_mod, cast_mod, cast_mod] at h1 h2; dsimp only [d2, q2_0, q2_1, q2_2, q2_3, v2] at *; omega
    have hd3_1 : ((d3 (x + d) : Nat) : Int) = ((d3 x : Nat) : Int) + v3 := by omega
    have hd3_2 : ((d3 (x + 2 * d) : Nat) : Int) = ((d3 x : Nat) : Int) + 2 * v3 := by
      have := hL2.2.1; rw [cast_div, cast_div, cast_div] at this
      dsimp only [q2_0, q2_1, q2_2] at this; rw [div_div_p2, div_div_p2, div_div_p2] at this
      dsimp only [d3, v3] at *; omega
    have hd3_3 : ((d3 (x + 3 * d) : Nat) : Int) = ((d3 x : Nat) : Int) + 3 * v3 := by
      have h1 := hL2.2.1; have h2 := hL2.2.2
      rw [cast_div, cast_div, cast_div] at h1
      rw [cast_div, cast_div, cast_div] at h2
      dsimp only [q2_0, q2_1, q2_2, q2_3] at h1 h2
      rw [div_div_p2, div_div_p2, div_div_p2] at h1
      rw [div_div_p2, div_div_p2, div_div_p2] at h2
      dsimp only [d3, v3] at *; omega
    rw [hd0_3, hd1_3, hd2_3, hd3_3] at hχ_03
    rw [hd0_1, hd1_1, hd2_1, hd3_1, hd0_2, hd1_2, hd2_2, hd3_2] at hχ_12
    have ⟨hv0z, hv1z, hv2z, hv3z⟩ := hχ_abba _ _ _ _ v0 v1 v2 v3 hχ_03 hχ_12
    -- Since all 4 digits lie in [0, p), |v_j| < p and v_j ≡ 0 (mod p) ⇒ v_j = 0 for all j!
    have hd0_lt : d0 x < p ∧ d0 (x + d) < p := ⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos⟩
    have hd1_lt : d1 x < p ∧ d1 (x + d) < p := ⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos⟩
    have hd2_lt : d2 x < p ∧ d2 (x + d) < p := ⟨Nat.mod_lt _ hp_pos, Nat.mod_lt _ hp_pos⟩
    have hd3_lt : d3 x < p ∧ d3 (x + d) < p :=
      ⟨Nat.div_lt_of_lt_mul (by omega), Nat.div_lt_of_lt_mul (by omega)⟩
    have eq_of_mod_p_lt : ∀ a b : Nat, a < p → b < p → ((a : Int) - (b : Int)) % (p : Int) = 0 → a = b := by
      intro a b ha hb hmod
      obtain ⟨k, hk⟩ := int_eq_mul_of_mod_zero hmod
      have hk0 : k = 0 := by
        by_cases hge1 : 1 ≤ k
        · have hle : (p : Int) * 1 ≤ (p : Int) * k := Int.mul_le_mul_of_nonneg_left hge1 (by omega : (0 : Int) ≤ (p : Int))
          omega
        · by_cases hle1 : k ≤ -1
          · have hle : (p : Int) * k ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : Int) ≤ (p : Int))
            omega
          · omega
      rw [hk0, Int.mul_zero] at hk; omega
    have hv0_0 : d0 (x + d) = d0 x := eq_of_mod_p_lt _ _ hd0_lt.2 hd0_lt.1 hv0z
    have hv1_0 : d1 (x + d) = d1 x := eq_of_mod_p_lt _ _ hd1_lt.2 hd1_lt.1 hv1z
    have hv2_0 : d2 (x + d) = d2 x := eq_of_mod_p_lt _ _ hd2_lt.2 hd2_lt.1 hv2z
    have hv3_0 : d3 (x + d) = d3 x := eq_of_mod_p_lt _ _ hd3_lt.2 hd3_lt.1 hv3z
    -- Base-p uniqueness: equal 4 digits ⇒ x + d = x ⇒ d = 0, contradicting 0 < d!
    have recon : ∀ n : Nat, n = d0 n + p * (d1 n + p * (d2 n + p * d3 n)) := by
      intro n
      dsimp only [d0, d1, d2, d3]
      have e1 : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have e2 : p * (n / (p * p)) + (n / p) % p = n / p := by
        have := Nat.div_add_mod (n / p) p; rwa [div_div_p] at this
      have e3 : p * (n / (p * p * p)) + (n / (p * p)) % p = n / (p * p) := by
        have := Nat.div_add_mod (n / (p * p)) p; rwa [div_div_p2] at this
      grind
    have heq_x : x + d = x := by
      have hL := recon (x + d)
      have hR := recon x
      rw [hv0_0, hv1_0, hv2_0, hv3_0] at hL
      omega
    omega

/-! ### 5. Exact Carry-Free Behrend 5-Pattern Elimination & `AABB`/`ABAB` Obstruction Witnesses -/

/-- Extract the `j`-th base-`B` digit of `x`. -/
def baseDigit (B x j : Nat) : Nat := (x / B ^ j) % B

/-- Exact Behrend 3-bucket digit-vector & sphere-sum signature in base `B` with `m` digits. -/
def behrendSig (B m x : Nat) : List Nat × Nat :=
  let buckets := (List.range m).map (fun j => (3 * baseDigit B x j) / B)
  let sqSum := sumNat m (fun j => baseDigit B x j * baseDigit B x j)
  (buckets, sqSum)

/-- Helper: equal 3-buckets on `a, b, c < B` force `3*b = 2*a + c` with zero carry when `2a + c ≡ 3b (mod B)`. -/
theorem three_bucket_no_carry (B : Nat) (hB : 1 ≤ B) (r0 r1 r2 : Nat)
    (_hr0 : r0 < B) (_hr1 : r1 < B) (_hr2 : r2 < B)
    (hb01 : (3 * r0) / B = (3 * r1) / B)
    (hb02 : (3 * r0) / B = (3 * r2) / B)
    (hmod : ((2 * (r0 : Int) + (r2 : Int)) - 3 * (r1 : Int)) % (B : Int) = 0) :
    2 * (r0 : Int) + (r2 : Int) = 3 * (r1 : Int) := by
  have h01 : 3 * (r0 : Int) - 3 * (r1 : Int) < (B : Int) ∧ 3 * (r1 : Int) - 3 * (r0 : Int) < (B : Int) := by
    have ha := Nat.div_add_mod (3 * r0) B
    have hb := Nat.div_add_mod (3 * r1) B
    have hm0 := Nat.mod_lt (3 * r0) (by omega : 0 < B)
    have hm1 := Nat.mod_lt (3 * r1) (by omega : 0 < B)
    have hq : B * ((3 * r0) / B) = B * ((3 * r1) / B) := congrArg (B * ·) hb01
    omega
  have h12 : 3 * (r1 : Int) - 3 * (r2 : Int) < (B : Int) ∧ 3 * (r2 : Int) - 3 * (r1 : Int) < (B : Int) := by
    have ha := Nat.div_add_mod (3 * r1) B
    have hb := Nat.div_add_mod (3 * r2) B
    have hm1 := Nat.mod_lt (3 * r1) (by omega : 0 < B)
    have hm2 := Nat.mod_lt (3 * r2) (by omega : 0 < B)
    have hq : B * ((3 * r1) / B) = B * ((3 * r2) / B) := congrArg (B * ·) (hb01.symm.trans hb02)
    omega
  obtain ⟨k, hk⟩ := int_eq_mul_of_mod_zero hmod
  have hk0 : k = 0 := by
    by_cases hge1 : 1 ≤ k
    · have hle : (B : Int) * 1 ≤ (B : Int) * k := Int.mul_le_mul_of_nonneg_left hge1 (by omega : (0 : Int) ≤ (B : Int))
      omega
    · by_cases hle1 : k ≤ -1
      · have hle : (B : Int) * k ≤ (B : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : Int) ≤ (B : Int))
        omega
      · omega
  rw [hk0, Int.mul_zero] at hk; omega

/-- Helper: equal 3-buckets on `a, b, c < B` force `2*b = a + c` with zero carry when `a + c ≡ 2b (mod B)`. -/
theorem three_bucket_no_carry_mid (B : Nat) (hB : 1 ≤ B) (r0 r1 r2 : Nat)
    (_hr0 : r0 < B) (_hr1 : r1 < B) (_hr2 : r2 < B)
    (hb01 : (3 * r0) / B = (3 * r1) / B)
    (hb02 : (3 * r0) / B = (3 * r2) / B)
    (hmod : (((r0 : Int) + (r2 : Int)) - 2 * (r1 : Int)) % (B : Int) = 0) :
    (r0 : Int) + (r2 : Int) = 2 * (r1 : Int) := by
  have h01 : 3 * (r0 : Int) - 3 * (r1 : Int) < (B : Int) ∧ 3 * (r1 : Int) - 3 * (r0 : Int) < (B : Int) := by
    have ha := Nat.div_add_mod (3 * r0) B
    have hb := Nat.div_add_mod (3 * r1) B
    have hm0 := Nat.mod_lt (3 * r0) (by omega : 0 < B)
    have hm1 := Nat.mod_lt (3 * r1) (by omega : 0 < B)
    have hq : B * ((3 * r0) / B) = B * ((3 * r1) / B) := congrArg (B * ·) hb01
    omega
  have h12 : 3 * (r1 : Int) - 3 * (r2 : Int) < (B : Int) ∧ 3 * (r2 : Int) - 3 * (r1 : Int) < (B : Int) := by
    have ha := Nat.div_add_mod (3 * r1) B
    have hb := Nat.div_add_mod (3 * r2) B
    have hm1 := Nat.mod_lt (3 * r1) (by omega : 0 < B)
    have hm2 := Nat.mod_lt (3 * r2) (by omega : 0 < B)
    have hq : B * ((3 * r1) / B) = B * ((3 * r2) / B) := congrArg (B * ·) (hb01.symm.trans hb02)
    omega
  obtain ⟨k, hk⟩ := int_eq_mul_of_mod_zero hmod
  have hk0 : k = 0 := by
    by_cases hge1 : 1 ≤ k
    · have hle : (B : Int) * 1 ≤ (B : Int) * k := Int.mul_le_mul_of_nonneg_left hge1 (by omega : (0 : Int) ≤ (B : Int))
      omega
    · by_cases hle1 : k ≤ -1
      · have hle : (B : Int) * k ≤ (B : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hle1 (by omega : (0 : Int) ≤ (B : Int))
        omega
      · omega
  rw [hk0, Int.mul_zero] at hk; omega

/-- Helper: zero sum of non-negative terms forces every term to be zero. -/
theorem sumNat_eq_zero_iff (m : Nat) (f : Nat → Nat) :
    sumNat m f = 0 → ∀ j, j < m → f j = 0 := by
  induction m with
  | zero => intro _ j hj; omega
  | succ k ih =>
    intro h0 j hj
    simp only [sumNat] at h0
    by_cases hjk : j = k
    · subst hjk; omega
    · exact ih (by omega) j (by omega)

/-- Helper: equal base-`B` digits for all `j < m` on numbers `< B^m` force equality. -/
theorem eq_of_baseDigits_eq (B : Nat) (_hB : 1 ≤ B) :
    ∀ m x y, x < B ^ m → y < B ^ m →
      (∀ j, j < m → baseDigit B x j = baseDigit B y j) → x = y := by
  intro m
  induction m with
  | zero => intro x y hx hy _; simp at hx hy; omega
  | succ k ih =>
    intro x y hx hy hdig
    have h0 : x % B = y % B := by
      have := hdig 0 (by omega); simpa [baseDigit] using this
    have hdiv_lt_x : x / B < B ^ k := by
      apply Nat.div_lt_of_lt_mul; rwa [Nat.mul_comm, ← Nat.pow_succ]
    have hdiv_lt_y : y / B < B ^ k := by
      apply Nat.div_lt_of_lt_mul; rwa [Nat.mul_comm, ← Nat.pow_succ]
    have hdiv_eq : x / B = y / B := by
      apply ih (x / B) (y / B) hdiv_lt_x hdiv_lt_y
      intro j hj
      have := hdig (j + 1) (by omega)
      dsimp only [baseDigit] at this ⊢
      rwa [Nat.pow_succ, Nat.mul_comm (B ^ j) B, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    have hx_e := Nat.div_add_mod x B
    have hy_e := Nat.div_add_mod y B
    rw [hdiv_eq, h0] at hx_e
    omega

/-- **Exact Linear-Relation Carry-Free Induction on Base-`B` 3-Buckets:**
    If `w0 * x + w2 * z = (w0 + w2) * y` with `(w0, w2) ∈ {(1, 1), (2, 1), (1, 2)}` and
    `x, y, z < B^m` share identical 3-buckets on every digit `j < m`, then EVERY digit
    satisfies `w0 * d_j(x) + w2 * d_j(z) = (w0 + w2) * d_j(y)` AND equal sphere sums force `x = y = z`! -/
theorem behrend_no_weighted_3term (B m : Nat) (hB : 2 ≤ B)
    (w0 w2 : Nat) (hw : (w0 = 1 ∧ w2 = 1) ∨ (w0 = 2 ∧ w2 = 1) ∨ (w0 = 1 ∧ w2 = 2))
    (x y z : Nat) (hx : x < B ^ m) (hy : y < B ^ m) (_hz : z < B ^ m)
    (hrel : w0 * x + w2 * z = (w0 + w2) * y)
    (hsig_xy : behrendSig B m x = behrendSig B m y)
    (hsig_xz : behrendSig B m x = behrendSig B m z) :
    x = y := by
  have hBpos : 0 < B := by omega
  have hbuck_eq : ∀ u v : Nat, behrendSig B m u = behrendSig B m v →
      ∀ j, j < m → (3 * baseDigit B u j) / B = (3 * baseDigit B v j) / B := by
    intro u v heq j hj
    have hlist : (behrendSig B m u).1 = (behrendSig B m v).1 := congrArg Prod.fst heq
    have hget := congrArg (fun L => L.getD j 0) hlist
    dsimp only [behrendSig] at hget
    simp only [List.getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some] at hget
    exact hget
  have hb_xy := hbuck_eq x y hsig_xy
  have hb_xz := hbuck_eq x z hsig_xz
  -- Prove digitwise exact linearity by induction on `k` (dividing by `B^k`):
  have hdig_lin : ∀ k, k ≤ m →
      w0 * (x / B ^ k) + w2 * (z / B ^ k) = (w0 + w2) * (y / B ^ k) ∧
      ∀ j, j < k → w0 * baseDigit B x j + w2 * baseDigit B z j = (w0 + w2) * baseDigit B y j := by
    intro k hk
    induction k with
    | zero => simpa using hrel
    | succ k ih =>
      obtain ⟨hrel_k, hprev⟩ := ih (by omega)
      let xk := x / B ^ k; let yk := y / B ^ k; let zk := z / B ^ k
      have hmod_int : ((w0 : Int) * ((xk % B : Nat) : Int) + (w2 : Int) * ((zk % B : Nat) : Int)
                      - ((w0 + w2 : Nat) : Int) * ((yk % B : Nat) : Int)) % (B : Int) = 0 := by
        have ex := Nat.div_add_mod xk B
        have ey := Nat.div_add_mod yk B
        have ez := Nat.div_add_mod zk B
        have heq : (w0 : Int) * ((xk % B : Nat) : Int) + (w2 : Int) * ((zk % B : Nat) : Int)
                 - ((w0 + w2 : Nat) : Int) * ((yk % B : Nat) : Int)
                 = (B : Int) * (((w0 + w2 : Nat) : Int) * ((yk / B : Nat) : Int)
                   - (w0 : Int) * ((xk / B : Nat) : Int) - (w2 : Int) * ((zk / B : Nat) : Int)) := by
          have hrel_i : (w0 : Int) * (xk : Int) + (w2 : Int) * (zk : Int)
                      = ((w0 + w2 : Nat) : Int) * (yk : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) hrel_k
            rw [Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul] at this
            exact this
          have exi : (B : Int) * ((xk / B : Nat) : Int) + ((xk % B : Nat) : Int) = (xk : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) ex; rw [Int.natCast_add, Int.natCast_mul] at this; exact this
          have eyi : (B : Int) * ((yk / B : Nat) : Int) + ((yk % B : Nat) : Int) = (yk : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) ey; rw [Int.natCast_add, Int.natCast_mul] at this; exact this
          have ezi : (B : Int) * ((zk / B : Nat) : Int) + ((zk % B : Nat) : Int) = (zk : Int) := by
            have := congrArg (fun n : Nat => (n : Int)) ez; rw [Int.natCast_add, Int.natCast_mul] at this; exact this
          grind
        rw [heq]; exact Int.mul_emod_right _ _
      have hdk : w0 * baseDigit B x k + w2 * baseDigit B z k = (w0 + w2) * baseDigit B y k := by
        have hr0 : xk % B < B := Nat.mod_lt _ hBpos
        have hr1 : yk % B < B := Nat.mod_lt _ hBpos
        have hr2 : zk % B < B := Nat.mod_lt _ hBpos
        have hbk1 := hb_xy k (by omega)
        have hbk2 := hb_xz k (by omega)
        dsimp only [baseDigit, xk, yk, zk] at hbk1 hbk2 hmod_int ⊢
        rcases hw with ⟨hw0, hw2⟩ | ⟨hw0, hw2⟩ | ⟨hw0, hw2⟩
        · subst hw0; subst hw2
          have h := three_bucket_no_carry_mid B (by omega) (x / B ^ k % B) (y / B ^ k % B) (z / B ^ k % B) hr0 hr1 hr2 hbk1 hbk2 (by
            simpa [Int.natCast_add, Int.one_mul] using hmod_int)
          omega
        · subst hw0; subst hw2
          have h := three_bucket_no_carry B (by omega) (x / B ^ k % B) (y / B ^ k % B) (z / B ^ k % B) hr0 hr1 hr2 hbk1 hbk2 (by
            have hrew : (2 * ((x / B ^ k % B : Nat) : Int) + ((z / B ^ k % B : Nat) : Int) - 3 * ((y / B ^ k % B : Nat) : Int))
                      = ((2 : Nat) : Int) * ((x / B ^ k % B : Nat) : Int) + ((1 : Nat) : Int) * ((z / B ^ k % B : Nat) : Int)
                        - ((2 + 1 : Nat) : Int) * ((y / B ^ k % B : Nat) : Int) := by grind
            rw [hrew]; exact hmod_int)
          omega
        · subst hw0; subst hw2
          have hbk1' : (3 * (z / B ^ k % B)) / B = (3 * (y / B ^ k % B)) / B := by omega
          have hbk2' : (3 * (z / B ^ k % B)) / B = (3 * (x / B ^ k % B)) / B := by omega
          have h := three_bucket_no_carry B (by omega) (z / B ^ k % B) (y / B ^ k % B) (x / B ^ k % B) hr2 hr1 hr0 hbk1' hbk2' (by
            have hrew : (2 * ((z / B ^ k % B : Nat) : Int) + ((x / B ^ k % B : Nat) : Int) - 3 * ((y / B ^ k % B : Nat) : Int))
                 = ((1 : Int) * ((x / B ^ k % B : Nat) : Int) + (2 : Int) * ((z / B ^ k % B : Nat) : Int)
                   - ((1 + 2 : Nat) : Int) * ((y / B ^ k % B : Nat) : Int)) := by grind
            rw [hrew]; exact hmod_int)
          omega
      have hdiv_step : w0 * (x / B ^ (k + 1)) + w2 * (z / B ^ (k + 1)) = (w0 + w2) * (y / B ^ (k + 1)) := by
        have hd_eq : ∀ n : Nat, n / B ^ (k + 1) = (n / B ^ k) / B := fun n => by
          rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
        rw [hd_eq x, hd_eq y, hd_eq z]
        have ex := Nat.div_add_mod xk B
        have ey := Nat.div_add_mod yk B
        have ez := Nat.div_add_mod zk B
        have hmul : B * (w0 * (xk / B) + w2 * (zk / B)) = B * ((w0 + w2) * (yk / B)) := by
          dsimp only [baseDigit, xk, yk, zk] at hdk hrel_k ⊢; grind
        exact Nat.eq_of_mul_eq_mul_left hBpos hmul
      refine ⟨hdiv_step, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk; exact hdk
      · exact hprev j (by omega)
  have hall_dig := (hdig_lin m (Nat.le_refl m)).2
  -- Strict convexity of `∑ d_j^2`:
  -- w0 * u^2 + w2 * w^2 - (w0 + w2) * v^2 = (w0 * w2 / (w0 + w2)) * (u - w)^2, cleared of denom:
  -- (w0 + w2) * (w0 * d_j(x)^2 + w2 * d_j(z)^2 - (w0+w2) * d_j(y)^2) = w0 * w2 * (d_j(x) - d_j(z))^2!
  have hsq_xy : (behrendSig B m x).2 = (behrendSig B m y).2 := congrArg Prod.snd hsig_xy
  have hsq_xz : (behrendSig B m x).2 = (behrendSig B m z).2 := congrArg Prod.snd hsig_xz
  have hzero_sum : sumNat m (fun j => w0 * w2 * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs
                                    * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs) = 0 := by
    -- Compute in Int via sumFin!
    have hcast_sum : ∀ f : Nat → Nat, (sumNat m f : Int) = sumFin m (fun j => (f j : Int)) := by
      intro f
      have hgen : ∀ n, (sumNat n f : Int) = sumFin n (fun j => (f j : Int)) := by
        intro n; induction n with
        | zero => rfl
        | succ k ih => simp only [sumNat, sumFin, Int.natCast_add, ih]
      exact hgen m
    have hzero_int : sumFin m (fun j =>
        ((w0 * w2 : Nat) : Int) * (((baseDigit B x j : Int) - (baseDigit B z j : Int))
                                 * ((baseDigit B x j : Int) - (baseDigit B z j : Int)))) = 0 := by
      have hpt : ∀ j, j < m →
          ((w0 * w2 : Nat) : Int) * (((baseDigit B x j : Int) - (baseDigit B z j : Int))
                                   * ((baseDigit B x j : Int) - (baseDigit B z j : Int)))
          = ((w0 + w2 : Nat) : Int) * ((w0 : Int) * ((baseDigit B x j * baseDigit B x j : Nat) : Int)
            + (w2 : Int) * ((baseDigit B z j * baseDigit B z j : Nat) : Int)
            - ((w0 + w2 : Nat) : Int) * ((baseDigit B y j * baseDigit B y j : Nat) : Int)) := by
        intro j hj
        have hlin_j : (w0 : Int) * (baseDigit B x j : Int) + (w2 : Int) * (baseDigit B z j : Int)
                    = ((w0 + w2 : Nat) : Int) * (baseDigit B y j : Int) := by
          have := congrArg Int.ofNat (hall_dig j hj); simpa [Int.natCast_add, Int.natCast_mul] using this
        simp only [Int.natCast_mul, Int.natCast_add]
        grind
      rw [sumFin_congr m _ _ hpt, sumFin_mul_left, sumFin_sub, sumFin_add,
          sumFin_mul_left, sumFin_mul_left, sumFin_mul_left]
      rw [← hcast_sum, ← hcast_sum, ← hcast_sum]
      dsimp only [behrendSig] at hsq_xy hsq_xz
      rw [← hsq_xy, ← hsq_xz]
      grind
    have hnat_int : ((sumNat m (fun j => w0 * w2 * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs
                                       * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs) : Nat) : Int) = 0 := by
      rw [hcast_sum]
      rw [sumFin_congr m _ (fun j => ((w0 * w2 : Nat) : Int) * (((baseDigit B x j : Int) - (baseDigit B z j : Int))
                                     * ((baseDigit B x j : Int) - (baseDigit B z j : Int))))]
      · exact hzero_int
      · intro j _
        simp only [Int.natCast_mul]
        have hsq_abs : ∀ t : Int, ((t.natAbs : Int) * (t.natAbs : Int)) = t * t := by
          intro t; by_cases h : 0 ≤ t
          · have : (t.natAbs : Int) = t := by omega
            rw [this]
          · have : (t.natAbs : Int) = -t := by omega
            rw [this]; grind
        rw [Int.mul_assoc, hsq_abs]
    exact Int.ofNat.inj hnat_int
  have hw_pos : 0 < w0 * w2 := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  apply eq_of_baseDigits_eq B (by omega) m x y hx hy
  intro j hj
  have hterm := sumNat_eq_zero_iff m _ hzero_sum j hj
  have hdiff0 : ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs = 0 := by
    by_cases h0 : ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs = 0
    · exact h0
    · exfalso
      have hpos : 0 < w0 * w2 * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs
                      * ((baseDigit B x j : Int) - (baseDigit B z j : Int)).natAbs :=
        Nat.mul_pos (Nat.mul_pos hw_pos (Nat.pos_of_ne_zero h0)) (Nat.pos_of_ne_zero h0)
      omega
  have hxz : baseDigit B x j = baseDigit B z j := by omega
  have hlin_j := hall_dig j hj
  rw [← hxz] at hlin_j
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- **Theorem 2C (Carry-Free Behrend 5-Pattern Elimination, ALL `B ≥ 2, m ≥ 1`):**
    The `behrendSig B m` coloring of `[0, B^m)` eliminates ALL FIVE three-monochromatic
    4-AP patterns (`AAAA, AAAB, BAAA, AABA, ABAA`) unconditionally with ZERO carries! -/
theorem behrend_3bucket_5pattern_free (B m : Nat) (hB : 2 ≤ B) (x d : Nat)
    (hd : 0 < d) (hlt : x + 3 * d < B ^ m) :
    ¬(behrendSig B m x = behrendSig B m (x + d) ∧ behrendSig B m x = behrendSig B m (x + 2 * d)) ∧
    ¬(behrendSig B m (x + d) = behrendSig B m (x + 2 * d) ∧ behrendSig B m (x + d) = behrendSig B m (x + 3 * d)) ∧
    ¬(behrendSig B m x = behrendSig B m (x + d) ∧ behrendSig B m x = behrendSig B m (x + 3 * d)) ∧
    ¬(behrendSig B m x = behrendSig B m (x + 2 * d) ∧ behrendSig B m x = behrendSig B m (x + 3 * d)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    have := behrend_no_weighted_3term B m hB 1 1 (Or.inl ⟨rfl, rfl⟩) x (x + d) (x + 2 * d)
      (by omega) (by omega) (by omega) (by omega) h1 h2
    omega
  · rintro ⟨h1, h2⟩
    have := behrend_no_weighted_3term B m hB 1 1 (Or.inl ⟨rfl, rfl⟩) (x + d) (x + 2 * d) (x + 3 * d)
      (by omega) (by omega) (by omega) (by omega) h1 h2
    omega
  · rintro ⟨h1, h2⟩
    have := behrend_no_weighted_3term B m hB 2 1 (Or.inr (Or.inl ⟨rfl, rfl⟩)) x (x + d) (x + 3 * d)
      (by omega) (by omega) (by omega) (by omega) h1 h2
    omega
  · rintro ⟨h1, h2⟩
    have := behrend_no_weighted_3term B m hB 1 2 (Or.inr (Or.inr ⟨rfl, rfl⟩)) x (x + 2 * d) (x + 3 * d)
      (by omega) (by omega) (by omega) (by omega) h1 h2
    omega

/-- **Theorem 2D (Exact `AABB` & `ABAB` Carry-Obstruction Witnesses in Base 13):**
    Inside `[0, 13^3)`, the 4-AP `(129, 491, 853, 1215)` (`d = 362`) realizes `AABB` and
    `(148, 221, 294, 367)` (`d = 73`) realizes `ABAB` under `behrendSig 13 3`, proving
    rigorously that base-`B` 3-bucket Behrend spheres alone CANNOT eliminate `AABB` or `ABAB` —
    isolating `AABB` and `ABAB` as the exact residual wall between Shi–Dong's `N^{1/4}`
    symmetric 4-AP theorem and full Erdős #160. -/
theorem aabb_abab_base13_sphere_obstruction :
    (behrendSig 13 3 129 = behrendSig 13 3 491 ∧
     behrendSig 13 3 853 = behrendSig 13 3 1215 ∧
     129 + 362 = 491 ∧ 491 + 362 = 853 ∧ 853 + 362 = 1215) ∧
    (behrendSig 13 3 148 = behrendSig 13 3 294 ∧
     behrendSig 13 3 221 = behrendSig 13 3 367 ∧
     148 + 73 = 221 ∧ 221 + 73 = 294 ∧ 294 + 73 = 367) := by
  decide

/-! ### 6. Two Brand-New Unconditional Full Erdős #160 Cyclic Fixed-Base Records -/

/-- A cyclic base-`B` coloring `c : Fin B → Nat` is full Erdős #160 valid (avoids ALL
    8 two-color patterns — every non-trivial 4-AP mod `B` receives ≥ 3 distinct colors). -/
def isValidErdos160Base (B : Nat) (c : List Nat) : Bool :=
  c.length == B &&
  (List.range B).all (fun a =>
    (List.range (B - 1)).all (fun d0 =>
      let d := d0 + 1
      let c0 := c.getD a 0
      let c1 := c.getD ((a + d) % B) 0
      let c2 := c.getD ((a + 2 * d) % B) 0
      let c3 := c.getD ((a + 3 * d) % B) 0
      -- At least 3 distinct colors iff not all pairs reduce to ≤ 2 colors:
      -- Equivalently, count distinct among {c0, c1, c2, c3} ≥ 3!
      let n1 := if c1 == c0 then 0 else 1
      let n2 := if c2 == c0 || c2 == c1 then 0 else 1
      let n3 := if c3 == c0 || c3 == c1 || c3 == c2 then 0 else 1
      (1 + n1 + n2 + n3) >= 3))

def distinctCount4 (c0 c1 c2 c3 : Nat) : Nat :=
  1 + (if c1 == c0 then 0 else 1)
    + (if c2 == c0 || c2 == c1 then 0 else 1)
    + (if c3 == c0 || c3 == c1 || c3 == c2 then 0 else 1)

theorem isValidErdos160Base_sound (B : Nat) (c : List Nat)
    (hvalid : isValidErdos160Base B c = true) :
    ∀ a d, a < B → 1 ≤ d → d < B →
      3 ≤ distinctCount4 (c.getD a 0) (c.getD ((a + d) % B) 0)
                         (c.getD ((a + 2 * d) % B) 0) (c.getD ((a + 3 * d) % B) 0) := by
  intro a d ha hd1 hdB
  unfold isValidErdos160Base at hvalid
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hvalid
  exact hvalid.2 a ha (d - 1) (by omega) |> fun h => by
    have hsub : d - 1 + 1 = d := by omega
    rw [hsub] at h; exact h

/-- Exact recursive base-`B` tensor-lift coloring of `[0, B^t)` into `[0, K^t)`. -/
def liftColor (B K : Nat) (c : List Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, x => c.getD (x % B) 0 + K * liftColor B K c t (x / B)

theorem liftColor_lt (B K : Nat) (c : List Nat) (_hK : 1 ≤ K)
    (hc : ∀ i, i < B → c.getD i 0 < K) (hB : 0 < B) :
    ∀ t x, liftColor B K c t x < K ^ t := by
  intro t
  induction t with
  | zero => intro x; simp [liftColor]
  | succ t ih =>
    intro x
    simp only [liftColor, Nat.pow_succ]
    have h0 : c.getD (x % B) 0 < K := hc (x % B) (Nat.mod_lt x hB)
    have h1 : liftColor B K c t (x / B) < K ^ t := ih (x / B)
    have hle : liftColor B K c t (x / B) + 1 ≤ K ^ t := h1
    have hmul : K * (liftColor B K c t (x / B) + 1) ≤ K * K ^ t := Nat.mul_le_mul_left K hle
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm K (K ^ t)] at hmul
    omega

theorem distinctCount4_ge_of_proj (f : Nat → Nat) (a b c d : Nat)
    (h : 3 ≤ distinctCount4 (f a) (f b) (f c) (f d)) :
    3 ≤ distinctCount4 a b c d := by
  unfold distinctCount4 at h ⊢
  have h1 : (if (f b == f a) then 0 else 1) ≤ (if (b == a) then 0 else 1) := by
    by_cases e : b = a
    · subst e; simp
    · simp only [beq_false_of_ne e]; split <;> decide
  have h2 : (if (f c == f a || f c == f b) then 0 else 1) ≤ (if (c == a || c == b) then 0 else 1) := by
    by_cases e1 : c = a
    · subst e1; simp
    · by_cases e2 : c = b
      · subst e2; simp
      · simp only [beq_false_of_ne e1, beq_false_of_ne e2, Bool.or_false]; split <;> decide
  have h3 : (if (f d == f a || f d == f b || f d == f c) then 0 else 1)
          ≤ (if (d == a || d == b || d == c) then 0 else 1) := by
    by_cases e1 : d = a
    · subst e1; simp
    · by_cases e2 : d = b
      · subst e2; simp
      · by_cases e3 : d = c
        · subst e3; simp
        · simp only [beq_false_of_ne e1, beq_false_of_ne e2, beq_false_of_ne e3, Bool.or_false]; split <;> decide
  omega

/-- **Unconditional All-`t` Tensor-Lift Soundness Theorem for Full Erdős #160:**
    If prime `B` has a cyclic `K`-coloring avoiding all ≤ 2-colored 4-APs mod `B`,
    then for EVERY `t ≥ 1`, `liftColor B K c t` colors `[0, B^t)` with `K^t` colors
    so that EVERY non-trivial integer 4-AP `(x, x+d, x+2d, x+3d)` receives `≥ 3` distinct colors! -/
theorem erdos160_cyclic_lift_all_t (B K : Nat) (c : List Nat)
    (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hc_lt : ∀ i, i < B → c.getD i 0 < K)
    (hvalid : isValidErdos160Base B c = true) :
    ∀ t x d, 0 < d → x + 3 * d < B ^ t →
      3 ≤ distinctCount4 (liftColor B K c t x)
                         (liftColor B K c t (x + d))
                         (liftColor B K c t (x + 2 * d))
                         (liftColor B K c t (x + 3 * d)) := by
  intro t
  induction t with
  | zero => intro x d hd hlt; simp at hlt; omega
  | succ t ih =>
    intro x d hd hlt
    have hBpos : 0 < B := by omega
    by_cases hd0 : d % B = 0
    · -- d is divisible by B: strip least significant base-B digit and recurse on `t`!
      let d' := d / B
      have hd_eq : d = B * d' := by
        have := Nat.div_add_mod d B
        dsimp only [d']; omega
      have hd'_pos : 0 < d' := by
        cases h : d' with
        | zero => rw [h, Nat.mul_zero] at hd_eq; omega
        | succ _ => exact Nat.succ_pos _
      have hdiv1 : (x + d) / B = x / B + d' := by
        rw [hd_eq, Nat.add_mul_div_left _ _ hBpos]
      have hdiv2 : (x + 2 * d) / B = x / B + 2 * d' := by
        have h2d : 2 * d = B * (2 * d') := by rw [hd_eq]; grind
        rw [h2d, Nat.add_mul_div_left _ _ hBpos]
      have hdiv3 : (x + 3 * d) / B = x / B + 3 * d' := by
        have h3d : 3 * d = B * (3 * d') := by rw [hd_eq]; grind
        rw [h3d, Nat.add_mul_div_left _ _ hBpos]
      have hlt' : x / B + 3 * d' < B ^ t := by
        rw [← hdiv3]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_comm B (B ^ t), ← Nat.pow_succ]; exact hlt
      have hrec := ih (x / B) d' hd'_pos hlt'
      apply distinctCount4_ge_of_proj (fun u => u / K)
      have hproj : ∀ n, liftColor B K c (t + 1) n / K = liftColor B K c t (n / B) := by
        intro n; simp only [liftColor]
        rw [Nat.add_mul_div_left _ _ (by omega : 0 < K), Nat.div_eq_of_lt (hc_lt _ (Nat.mod_lt n hBpos)), Nat.zero_add]
      rw [hproj, hproj, hproj, hproj, hdiv1, hdiv2, hdiv3]
      exact hrec
    · -- d % B ≠ 0: least significant base-B digits already give ≥ 3 distinct colors!
      apply distinctCount4_ge_of_proj (fun u => u % K)
      have hproj : ∀ n, liftColor B K c (t + 1) n % K = c.getD (n % B) 0 := by
        intro n; simp only [liftColor]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hc_lt _ (Nat.mod_lt n hBpos))]
      rw [hproj, hproj, hproj, hproj]
      have h1 : (x + d) % B = (x % B + d % B) % B := Nat.add_mod x d B
      have h2 : (x + 2 * d) % B = (x % B + 2 * (d % B)) % B := by
        have hmul : (2 * d) % B = (2 * (d % B)) % B := by
          rw [Nat.mul_mod 2 d B, Nat.mul_mod 2 (d % B) B, Nat.mod_mod]
        rw [Nat.add_mod x (2 * d) B, hmul, Nat.add_mod (x % B) (2 * (d % B)) B, Nat.mod_mod]
      have h3 : (x + 3 * d) % B = (x % B + 3 * (d % B)) % B := by
        have hmul : (3 * d) % B = (3 * (d % B)) % B := by
          rw [Nat.mul_mod 3 d B, Nat.mul_mod 3 (d % B) B, Nat.mod_mod]
        rw [Nat.add_mod x (3 * d) B, hmul, Nat.add_mod (x % B) (3 * (d % B)) B, Nat.mod_mod]
      rw [h1, h2, h3]
      exact isValidErdos160Base_sound B c hvalid (x % B) (d % B) (Nat.mod_lt x hBpos) (by omega) (Nat.mod_lt d hBpos)

/-- Brand-new cyclic base-29, 8-color Erdős #160 witness (`log 8 / log 29 ≈ 0.61754`). -/
def wit29_8 : List Nat :=
  [0,0,3,6,5,5,1,2,1,6,2,6,4,7,6,4,5,2,3,7,4,0,3,0,1,1,7,3,7]

/-- Brand-new cyclic base-31, 8-color Erdős #160 record (`log 8 / log 31 ≈ 0.60555`,
    strictly beating `0TH-2026-082`'s `h(23^t) ≤ 7^t`, `0.62092`). -/
def wit31_8 : List Nat :=
  [0,0,1,2,0,0,3,1,1,2,6,4,6,7,5,7,3,5,6,1,6,5,4,2,5,3,7,4,3,4,7]

theorem wit29_8_valid : isValidErdos160Base 29 wit29_8 = true := by decide
theorem wit31_8_valid : isValidErdos160Base 31 wit31_8 = true := by decide

theorem wit29_8_lt : ∀ i, i < 29 → wit29_8.getD i 0 < 8 := by
  have h : (List.range 29).all (fun i => wit29_8.getD i 0 < 8) = true := by decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi

theorem wit31_8_lt : ∀ i, i < 31 → wit31_8.getD i 0 < 8 := by
  have h : (List.range 31).all (fun i => wit31_8.getD i 0 < 8) = true := by decide
  intro i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h i hi

/-- **Theorem 2E (New Cyclic Fixed-Base Full Erdős #160 Record `B = 29, K = 8`, ALL `t ≥ 1`):**
    `h(29^t) ≤ 8^t` unconditionally (`log 8 / log 29 ≈ 0.61754 < 0.62092`). -/
theorem erdos160_cyclic_29_8_all_t (t : Nat) :
    (∀ x, liftColor 29 8 wit29_8 t x < 8 ^ t) ∧
    (∀ x d, 0 < d → x + 3 * d < 29 ^ t →
      3 ≤ distinctCount4 (liftColor 29 8 wit29_8 t x)
                         (liftColor 29 8 wit29_8 t (x + d))
                         (liftColor 29 8 wit29_8 t (x + 2 * d))
                         (liftColor 29 8 wit29_8 t (x + 3 * d))) :=
  ⟨liftColor_lt 29 8 wit29_8 (by decide) wit29_8_lt (by decide) t,
   fun x d hd hlt => erdos160_cyclic_lift_all_t 29 8 wit29_8 (by decide) (by decide) wit29_8_lt wit29_8_valid t x d hd hlt⟩

/-- **Theorem 2F (New Cyclic Fixed-Base Full Erdős #160 Record `B = 31, K = 8`, ALL `t ≥ 1`):**
    `h(31^t) ≤ 8^t` unconditionally (`log 8 / log 31 ≈ 0.60555 < 0.61754 < 0.62092`). -/
theorem erdos160_cyclic_31_8_all_t (t : Nat) :
    (∀ x, liftColor 31 8 wit31_8 t x < 8 ^ t) ∧
    (∀ x d, 0 < d → x + 3 * d < 31 ^ t →
      3 ≤ distinctCount4 (liftColor 31 8 wit31_8 t x)
                         (liftColor 31 8 wit31_8 t (x + d))
                         (liftColor 31 8 wit31_8 t (x + 2 * d))
                         (liftColor 31 8 wit31_8 t (x + 3 * d))) :=
  ⟨liftColor_lt 31 8 wit31_8 (by decide) wit31_8_lt (by decide) t,
   fun x d hd hlt => erdos160_cyclic_lift_all_t 31 8 wit31_8 (by decide) (by decide) wit31_8_lt wit31_8_valid t x d hd hlt⟩

end RothFrontier.ShiDongErdos160
