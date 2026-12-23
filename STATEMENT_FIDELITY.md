# Statement Fidelity & Anti-Vacuity Audit

**Repository:** `erdos-142-roth-shidong-heisenberg-tier8`  
**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`, ORCID `0009-0006-8168-9648`)

This document maps each primary Lean 4.36.0 declaration to its literal mathematical statement, verifies that no formalization loopholes (empty-set trivialities, division-by-zero junk values, misaligned quantifiers, or `native_decide` trust escapes) exist, and explicitly records scope boundaries.

## 1. Zero-Loophole Definition Audit

| Pillar | Mathematical Concept | Lean Definition | Fidelity Verification |
|---|---|---|---|
| 1 | 3-AP-free subset of `{0, ..., N-1}` | `RothIntegers1953.Is3APFreeInt N A` | Quantifies over `x, d : Nat` with `0 < d` and `x + 2 * d < N`; forbids `A x ∧ A (x + d) ∧ A (x + 2*d)`. Matches classical integer 3-AP-freeness (no modular wrap-around). |
| 1 | Cardinality of `A ⊆ [0, N)` | `RothIntegers1953.cardSet N A` | Exact count of `x ∈ [0, N)` with `A x = true`. |
| 1 | Cyclic autocorrelation / convolution on `ℤ/Nℤ` | `autocorrMod N f x`, `convMod N f g x` | Sum over `y ∈ [0, N)` of `f y * f ((y + x) % N)` and `f y * g ((x + N - y % N) % N)`; exact integer `Int` arithmetic with zero float rounding. |
| 2 | Primality | `ShiDongErdos160.IsPrime p` | `2 ≤ p ∧ ∀ d, 2 ≤ d → d < p → p % d ≠ 0`. |
| 2 | `ABBA`-free coloring on `𝔽_p⁴` and `[0, p^4)` | `shi_dong_2026_fp4_abba_p_colors`, `shi_dong_2026_int_p4_abba_125p_colors` | Literal negation of `χ(x) = χ(x+3d) ∧ χ(x+d) = χ(x+2d)` for every non-trivial step `d > 0` (`x + 3d < p^4`) or non-zero vector `v ≢ 0 (mod p)`. |
| 2 | Full Erdős #160 `≥ 3` colors on every 4-AP | `distinctCount4` in `erdos160_cyclic_29_8_all_t`, `erdos160_cyclic_31_8_all_t` | Exact count of distinct values among `(c(x), c(x+d), c(x+2d), c(x+3d))`; strictly `≥ 3` for ALL `x, d` with `0 < d` and `x + 3*d < B^t`. |
| 3 | Pure-`Nat` Shannon Entropy | `selfPowProd M w := ∏_{i < M} w(i)^{w(i)}` | Exact multiplicative exponentiation of `exp(-W · H(X))` (`0^0 = 1`); avoids real logarithms completely while remaining algebraically equivalent to exact rational-weight Shannon entropy inequalities (`log` is strictly monotone). |
| 3 | `𝔽₂ⁿ` group law & sumset | `x ^^^ y`, `xorConv n u v`, `inSumsetF2 n A` | Bitwise XOR on `[0, 2^n)` is canonically isomorphic to `(𝔽₂ⁿ, +)`. |
| 4 | Heisenberg group `Heis_3(𝔽_p)` | `heisMul p g h`, `heisIdx p x y z` | Encodes `(x, y, z) ∈ 𝔽_p³` as `x*p² + y*p + z` with exact multiplication `(x₁+x₂, y₁+y₂, z₁+z₂+x₁y₂) mod p`. |
| 4 | Progressive vs Equation 3-AP-free | `Prog3APFreeHeis p A`, `Eq3APFreeHeis p A` | `Prog3APFreeHeis`: forbids `a, a·g, a·g² ∈ A` (`g ≠ e`). `Eq3APFreeHeis`: forbids distinct `x, y, z ∈ A` with `x·z = y²`. Literally matches the non-abelian dichotomy in additive combinatorics. |
| 4 | Affine plane 3-AP-free | `Is3APFreePlane p B` | Encodes `(x, y) ∈ 𝔽_p²` as `x*p + y` and forbids distinct `a, b, c` with `a + c ≡ 2b (mod p)` in both coordinates. |
| 5 | Exact rational Rankin constants | `prod5SharpNum`, `prod5SharpDen`, `tier9Pow9Num`, `tier10Pow10Num` | Cross-multiplied integer inequalities `lhs * 1000^n < ceiling^n * den` eliminating all division/float error. Note: `tier9_all_256_lengths_beat_rankin_and_obryant` and `tier10_all_512_lengths_beat_rankin_and_obryant` certify the exact algebraic/logarithmic Behrend–Rankin constant inequalities `C_k` cleanly; asymptotic `O(1)` analytic glue remains standard paper-level mathematics. |
| 6 | Maximal `k`-AP-free set on `[0, N)` | `ExactSaturation.IsMaximalKAPFree k N A` | Conjunction of (i) `IsKAPFree k N A` and (ii) for EVERY `x < N` with `A x = false`, inserting `x` creates a `k`-term arithmetic progression inside `[0, N)`. |
| 7 | Square-difference-free subset of `ℤ/pℤ` | `PaleyCore10.IsSqDiffFree p A` | `A.Nodup ∧ (∀ a ∈ A, a < p) ∧ ∀ a ≠ b ∈ A, ¬ IsQR p ((a + p - b) % p)`, equivalent to independent set / clique in the self-complementary Paley graph `P_p` for `p ≡ 1 (mod 4)`. |
| 7 | Strong-product independent set in `C_n^{⊠D}` | `Paley701Shannon.HasCycleStrongPowIndep n D M` | Explicit witness map `enc : Fin M → (Fin D → Fin n)` such that every `i ≠ j` differs in at least one coordinate `t` by cyclic distance `≥ 2` (`¬ CycleNear n (enc i t) (enc j t)`). |

## 2. Trust Base Boundary

- **Trusted kernel:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`) + independent re-checker `lake env leanchecker --fresh`.
- **Axioms:** Strictly within `[propext, Classical.choice, Quot.sound]`. Verified by `VerifyAxioms.lean` and recorded verbatim in `audit_artifacts/verify_axioms_output.txt`.
- **Zero compiler trust:** `native_decide` and `decide +native` are strictly banned and verified absent via AST/source scan.
- **Zero Mathlib dependency:** All rational, complex-dyadic, finite-sum, group-theory, and graph-theory machinery is self-contained inside `RothFrontier/`.
