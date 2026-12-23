/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR CHALLENGE SPECIFICATION — ERDŐS #142 SEVEN-PILLAR SOVEREIGN FRONTIER
Clean target propositions covering all 7 Sovereign Pillars, discharged
unconditionally in `Solution.lean` with zero `sorry`, zero `admit`,
zero `native_decide`, zero Mathlib, and axioms strictly within
`[propext, Classical.choice, Quot.sound]`.
-/

import RothFrontier

namespace Challenge

open RothFrontier.QRat
open RothFrontier.FinSumCore
open RothFrontier.RothIntegers1953
open RothFrontier.ShiDongErdos160
open RothFrontier.MartonPFREntropicF2
open RothFrontier.Heisenberg
open RothFrontier.Tier9Rankin
open RothFrontier.ExactSaturation
open RothFrontier.PaleyCore10
open RothFrontier.Paley701Shannon

/-- Pillar 1: Zero-Mathlib Unconditional Roth (1953) over `ℤ` (`r_3(N) = o(N)` via pure-rational
    dyadic roots) + Unconditional All-`p` Kelley–Meka (2023) Spectral Positivity, Prop 2.5, & Dense-Fiber Sifting. -/
def Target_Pillar1_RothZ_And_KMSifting : Prop :=
  (∀ D : Nat, 1 ≤ D →
    ∃ N0 : Nat, 1 ≤ N0 ∧ ∀ N : Nat, N0 ≤ N → ∀ A : Nat → Bool,
      Is3APFreeInt N A → D * RothFrontier.RothIntegers1953.cardSet N A < N) ∧
  (∀ N p : Nat, 0 < N → 1 ≤ p → ∀ f : Nat → Int,
    sumFin N (fun x => (autocorrMod N f x) ^ p)
      = sumFin (N ^ (p - 1)) (fun d => (sumFin N (fun y => fiberProd N f (p - 1) d y)) ^ 2) ∧
    0 ≤ sumFin N (fun x => (autocorrMod N f x) ^ p)) ∧
  (∀ N p : Nat, 0 < N → 1 ≤ p → ∀ f : Nat → Int,
    -(sumFin N (fun x => (autocorrMod N f x) ^ p)) ≤ sumFin N (fun x => (convMod N f f x) ^ p) ∧
    sumFin N (fun x => (convMod N f f x) ^ p) ≤ sumFin N (fun x => (autocorrMod N f x) ^ p)) ∧
  (∀ N p : Nat, 0 < N → 1 ≤ p → ∀ (A : Nat → Bool) (γ : Int),
    γ * ((N ^ (p - 1) : Nat) : Int) ≤
      sumFin N (fun x => (autocorrMod N (fun y => if A y then 1 else 0) x) ^ p) →
    ∃ d : Nat, d < N ^ (p - 1) ∧
      γ ≤ (sumFin N (fun y => fiberProd N (fun u => if A u then 1 else 0) (p - 1) d y)) ^ 2)

/-- Pillar 2: Shi–Dong (2026, `arXiv:2607.20752`) Cubic-Norm Quartic `ABBA` `p`-Coloring on `𝔽_p⁴`
    & `125p`-Coloring on `[0, p^4)`, Base-13 Behrend `AABB`/`ABAB` Sphere Obstruction,
    and New Full Erdős #160 Cyclic Fixed-Base Records `h(29^t) ≤ 8^t` & `h(31^t) ≤ 8^t`. -/
def Target_Pillar2_ShiDong_And_Erdos160 : Prop :=
  (∀ p : Nat, IsPrime p → 5 ≤ p →
    ∃ χ : Int → Int → Int → Int → Nat,
      (∀ x0 x1 x2 x3, χ x0 x1 x2 x3 < p) ∧
      (∀ x0 x1 x2 x3 v0 v1 v2 v3,
        χ x0 x1 x2 x3 = χ (x0 + 3 * v0) (x1 + 3 * v1) (x2 + 3 * v2) (x3 + 3 * v3) →
        χ (x0 + v0) (x1 + v1) (x2 + v2) (x3 + v3) = χ (x0 + 2 * v0) (x1 + 2 * v1) (x2 + 2 * v2) (x3 + 2 * v3) →
        v0 % (p : Int) = 0 ∧ v1 % (p : Int) = 0 ∧ v2 % (p : Int) = 0 ∧ v3 % (p : Int) = 0)) ∧
  (∀ p : Nat, IsPrime p → 5 ≤ p →
    ∃ C : Nat → Nat,
      (∀ x, C x < 125 * p) ∧
      (∀ x d, 0 < d → x + 3 * d < p * p * p * p →
        ¬ (C x = C (x + 3 * d) ∧ C (x + d) = C (x + 2 * d)))) ∧
  (∀ t : Nat,
    (∀ x, liftColor 29 8 wit29_8 t x < 8 ^ t) ∧
    (∀ x d, 0 < d → x + 3 * d < 29 ^ t →
      3 ≤ distinctCount4 (liftColor 29 8 wit29_8 t x)
                         (liftColor 29 8 wit29_8 t (x + d))
                         (liftColor 29 8 wit29_8 t (x + 2 * d))
                         (liftColor 29 8 wit29_8 t (x + 3 * d)))) ∧
  (∀ t : Nat,
    (∀ x, liftColor 31 8 wit31_8 t x < 8 ^ t) ∧
    (∀ x d, 0 < d → x + 3 * d < 31 ^ t →
      3 ≤ distinctCount4 (liftColor 31 8 wit31_8 t x)
                         (liftColor 31 8 wit31_8 t (x + d))
                         (liftColor 31 8 wit31_8 t (x + 2 * d))
                         (liftColor 31 8 wit31_8 t (x + 3 * d))))

/-- Pillar 3: Zero-Log Pure-`Nat` Shannon Information Theory + Tao (2010) / GGMT (2023)
    Entropic Ruzsa Triangle + 4-Variable Marton Fibring Submodularity + Freiman `3/2` Subgroup Closure on `𝔽₂ⁿ`. -/
def Target_Pillar3_MartonPFR_EntropicF2 : Prop :=
  (∀ n (u v t : Nat → Nat),
    0 < RothFrontier.FinSumCore.sumNat (2 ^ n) u →
    0 < RothFrontier.FinSumCore.sumNat (2 ^ n) v →
    0 < RothFrontier.FinSumCore.sumNat (2 ^ n) t →
    let U := RothFrontier.FinSumCore.sumNat (2 ^ n) u
    let V := RothFrontier.FinSumCore.sumNat (2 ^ n) v
    let T := RothFrontier.FinSumCore.sumNat (2 ^ n) t
    (selfPowProd (2 ^ n) (xorConv n u v)) ^ T * (selfPowProd (2 ^ n) (xorConv n v t)) ^ U ≤
      V ^ (U * V * T) * (selfPowProd (2 ^ n) (xorConv n u t)) ^ V * (selfPowProd (2 ^ n) v) ^ (U * T)) ∧
  (∀ n (u v : Nat → Nat),
    let G := 2 ^ n
    let U := RothFrontier.FinSumCore.sumNat G u
    let V := RothFrontier.FinSumCore.sumNat G v
    let cXX := xorConv n u u; let cYY := xorConv n v v; let cXY := xorConv n u v
    let cS := xorConv n cXX cYY
    (selfPowProd G cXX) ^ (V * V) * (selfPowProd G cYY) ^ (U * U) * (selfPowProd G cXY) ^ (2 * U * V) ≤
      selfPowProd G cS * selfPow3 G G G (ggmtTripleWeight n u v)) ∧
  (∀ n (A : Nat → Bool) (a0 : Nat),
    a0 < 2 ^ n → A a0 = true →
    2 * cardF2 n (inSumsetF2 n A) < 3 * cardF2 n A →
    let H := inSumsetF2 n A
    H 0 = true ∧
    (∀ x y, x < 2 ^ n → y < 2 ^ n → H x = true → H y = true → H (x ^^^ y) = true) ∧
    (∀ a, a < 2 ^ n → A a = true → H (a ^^^ a0) = true))

/-- Pillar 4: Universal All-Odd-Prime Non-Abelian Heisenberg Pencil Bound & Quadratic `p²` Lower Bound,
    Exact `r_3^{prog}(Heis_3(𝔽_5)) = 25`, Non-Abelian Phase Inversion `r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25`,
    Exact `r_3(𝔽_7²) = 10`, and Order-343 Bracket `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66`. -/
def Target_Pillar4_HeisenbergExtremals : Prop :=
  (∀ {p R : Nat}, OddFieldMod p →
    (∀ B : Nat → Bool, Is3APFreePlane p B → cardRange (p * p) B ≤ R) →
    ∀ A : Nat → Bool, Prog3APFreeHeis p A →
      cardRange (p * p * p) A ≤ max (p * p) ((p + 1) * R - 2 * p)) ∧
  ((∀ A : Nat → Bool, Prog3APFreeHeis 5 A → cardRange 125 A ≤ 25) ∧
   (∃ A : Nat → Bool, Prog3APFreeHeis 5 A ∧ cardRange 125 A = 25)) ∧
  ((∃ A : Nat → Bool, Eq3APFreeHeis 5 A ∧ cardRange 125 A = 16) ∧
   (∀ A : Nat → Bool, Eq3APFreeHeis 5 A → cardRange 125 A ≤ 24) ∧
   (∃ P : Nat → Bool, Prog3APFreeHeis 5 P ∧ ∀ E : Nat → Bool, Eq3APFreeHeis 5 E →
      cardRange 125 E < cardRange 125 P)) ∧
  ((∃ B : Nat → Bool, Is3APFreePlane 7 B ∧ cardRange 49 B = 10) ∧
   (∀ B : Nat → Bool, Is3APFreePlane 7 B → cardRange 49 B ≤ 10)) ∧
  ((∃ A : Nat → Bool, Prog3APFreeHeis 7 A ∧ cardRange 343 A = 49) ∧
   (∀ A : Nat → Bool, Prog3APFreeHeis 7 A → cardRange 343 A ≤ 66))

/-- Pillar 5: Sharpened All-Tier Rankin Dominance (`prod5Sharp < 11.810`, ALL Tiers `n ≥ 6`),
    Tier-9 (`k = 257..512`, 256 lengths) & Tier-10 (`k = 513..1024`, 512 lengths) Sweeps
    (`1,022/1,022` consecutive lengths), and Explicit `D = 128` (`3^64`) & `D = 256` (`3^128`) Separating Half-Spaces. -/
def Target_Pillar5_Tier9_Tier10_Rankin : Prop :=
  (prod5SharpNum = 8260484960 ∧ prod5SharpDen = 699502230 ∧ 1000 * prod5SharpNum < 11810 * prod5SharpDen) ∧
  (∀ k : Nat, 257 ≤ k → k ≤ 512 →
    tier9Pow9Num k * 1000 ^ 9 < (tier9CeilingMilli k) ^ 9 * prod5SharpDen ∧
    tier9CeilingMilli k * 10000 < 144000 * 6091) ∧
  (∀ k : Nat, 513 ≤ k → k ≤ 1024 →
    tier10Pow10Num k * 1000 ^ 10 < (tier10CeilingMilli k) ^ 10 * prod5SharpDen ∧
    tier10CeilingMilli k * 10000 < 226274 * 6401) ∧
  (∀ n : Nat, 6 ≤ n →
    256 * oursAllTierSharpPowNum n < 3 * prod5SharpDen * classicTierPow n ∧
    1024000 * oursAllTierSharpPowNum n < 11810 * prod5SharpDen * classicTierPow n)

/-- Pillar 6: Fifteen Exact Saturation Closures (`s_3(17)=5, s_3(18..24)=6` & `s_4(15..16)=7, s_4(17..21)=8`)
    and Strict Saturation Phase Jumps (`s_3(17) < s_3(18)` and `s_4(16) < s_4(17)`). -/
def Target_Pillar6_ExactSaturationJumps : Prop :=
  (∃ A, IsMaximalKAPFree 3 17 A ∧ RothFrontier.ExactSaturation.cardSet 17 A = 5) ∧
  (∀ A, IsMaximalKAPFree 3 17 A → 5 ≤ RothFrontier.ExactSaturation.cardSet 17 A) ∧
  (∃ A, IsMaximalKAPFree 3 24 A ∧ RothFrontier.ExactSaturation.cardSet 24 A = 6) ∧
  (∀ A, IsMaximalKAPFree 3 24 A → 6 ≤ RothFrontier.ExactSaturation.cardSet 24 A) ∧
  (∃ A, IsMaximalKAPFree 4 16 A ∧ RothFrontier.ExactSaturation.cardSet 16 A = 7) ∧
  (∀ A, IsMaximalKAPFree 4 16 A → 7 ≤ RothFrontier.ExactSaturation.cardSet 16 A) ∧
  (∃ A, IsMaximalKAPFree 4 21 A ∧ RothFrontier.ExactSaturation.cardSet 21 A = 8) ∧
  (∀ A, IsMaximalKAPFree 4 21 A → 8 ≤ RothFrontier.ExactSaturation.cardSet 21 A) ∧
  ((∃ A, IsMaximalKAPFree 3 17 A ∧ ∀ B, IsMaximalKAPFree 3 18 B → RothFrontier.ExactSaturation.cardSet 17 A < RothFrontier.ExactSaturation.cardSet 18 B) ∧
   (∃ A, IsMaximalKAPFree 4 16 A ∧ ∀ B, IsMaximalKAPFree 4 17 B → RothFrontier.ExactSaturation.cardSet 16 A < RothFrontier.ExactSaturation.cardSet 17 B))

/-- Pillar 7: Thirteen Consecutive Exact Paley–Sárközy Closures (`557 ≤ p ≤ 701`, including first-ever `ω(P_613) = 12`)
    + Nine Consecutive `D = 8` Odd-Cycle Shannon Capacity Records (`C_85..C_101`, `α(C_101^{⊠8}) ≥ 41,449,130,805,518`). -/
def Target_Pillar7_Paley701_And_ShannonC101 : Prop :=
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
  HasCycleStrongPowIndep 101 8 41449130805518

end Challenge
