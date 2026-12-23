# Claims & Epistemic Classification Ledger

**Project:** `erdos-142-roth-shidong-heisenberg-tier8`  
**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)  
**ORCID:** `https://orcid.org/0009-0006-8168-9648`  
**Toolchain:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`, zero Mathlib, `autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `native_decide`)  
**Review Status:** Not peer reviewed; machine-checked in Lean 4.36.0 and replayed via `lake env leanchecker --fresh` + independent zero-float Python oracle. AI assistance in formalization and typesetting is transparently disclosed.

## Epistemic Taxonomy (`A`–`F`)

- **Class A:** Open literature question / finite extremal value answered unconditionally.
- **Class B:** New self-contained mathematical theorem / sharpened universal inequality / structural phase-inversion or obstruction proof.
- **Class C:** Bounded, finite-parameter, or restricted-regime closure.
- **Class D:** Explicit refutation / counterexample / obstruction witness.
- **Class E:** Known published theorem independently formalized in zero-Mathlib Lean 4.
- **Class F:** Engineering / audit invariant or verification harness.

## Audited Claim Table

| Claim ID | Pillar | Lean Declaration | Class | Scope & Verification Status |
|---|---|---|---|---|
| `C1.1` | 1 | `RothFrontier.RothIntegers1953.roth_1953_integers_effective` | **E / B** | Unconditional zero-Mathlib proof of Roth's Theorem (1953) over `ℤ` (`r_3(N) = o(N)`) via pure-rational dyadic-root engine (`QTrig`, density increment `α ↦ α + α²/2400`). Does NOT prove Kelley–Meka or Bloom–Sisask asymptotic rates over `ℤ`. |
| `C1.2` | 1 | `RothFrontier.RothIntegers1953.kelley_meka_spectral_positivity_all_p`, `kelley_meka_conv_le_autocorr_all_p`, `kelley_meka_sifting_dense_fiber` | **E** | Unconditional all-`p` (`∀ N ≥ 1, ∀ p ≥ 1`) Kelley–Meka (2023) physical-space spectral positivity, Prop 2.5 convolution domination, and dense-fiber sifting over `ℤ/Nℤ`. |
| `C2.1` | 2 | `RothFrontier.ShiDongErdos160.shi_dong_2026_fp4_abba_p_colors`, `shi_dong_2026_int_p4_abba_125p_colors` | **E** | Unconditional zero-Mathlib formalization of Shi–Dong (2026, `arXiv:2607.20752`) cubic-norm quartic `ABBA` `p`-coloring on `𝔽_p⁴` and `125p`-coloring on `[0, p^4)` for every prime `p ≥ 5`. |
| `C2.2` | 2 | `RothFrontier.ShiDongErdos160.behrend_3bucket_5pattern_free`, `aabb_abab_base13_sphere_obstruction` | **B / D** | Proves 3-bucket Behrend signatures exclude all five 3-term patterns simultaneously, and exhibits explicit base-13 3-digit `AABB` (`129,491,853,1215`) and `ABAB` (`148,221,294,367`) sphere collisions. |
| `C2.3` | 2 | `RothFrontier.ShiDongErdos160.erdos160_cyclic_29_8_all_t`, `erdos160_cyclic_31_8_all_t` | **B / C** | New full Erdős #160 fixed-base cyclic records `h(29^t) ≤ 8^t` (`log 8 / log 29 ≈ 0.61754`) and `h(31^t) ≤ 8^t` (`log 8 / log 31 ≈ 0.60555`) for ALL `t ≥ 0`. Full Erdős #160 (`h(N) ≪ N^{1/4}` or `N^{o(1)}`) remains OPEN. |
| `C3.1` | 3 | `RothFrontier.MartonPFREntropicF2.nat_gibbs_kl_nonneg`, `shannon_strong_submodularity`, `ruzsa_entropy_triangle_f2`, `ggmt_marton_4var_submodularity_f2`, `marton_comb_to_entropic_bridge`, `marton_f2_freiman_three_halves_subgroup` | **E / B** | Zero-log pure-`Nat` Shannon information theory, Tao (2010)/GGMT (2023) entropic Ruzsa triangle, GGMT 4-variable Marton fibring submodularity on `(𝔽₂ⁿ)⁴`, combinatorial-to-entropic bridge, and sharp `𝔽₂ⁿ` Freiman `3/2` subgroup closure. Does NOT yet close the full GGMT `C = 12` (or `C = 9`) PFR induction loop. |
| `C4.1` | 4 | `RothFrontier.Heisenberg.heis_prog_pencil_upper_all_odd_prime`, `heis_prog_lower_p_sq_all_odd_prime` | **B** | Universal all-odd-prime non-abelian pencil upper bound `r_3^{prog}(Heis_3(𝔽_p)) ≤ max(p², (p+1)R - 2p)` and anisotropic quadratic-graph lower bound `≥ p²`. |
| `C4.2` | 4 | `RothFrontier.Heisenberg.heis3_f5_prog_exact_25` | **A / C** | Exact closure `r_3^{prog}(Heis_3(𝔽_5)) = 25` (`|G| = 125`), closing the prior `[25, 30]` bracket. |
| `C4.3` | 4 | `RothFrontier.Heisenberg.heis3_f5_eq_le_24_phase_inversion` | **B / D** | Strict non-abelian Heisenberg phase inversion `r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25 = r_3^{prog}(Heis_3(𝔽_5))` (opposite of `Heis_3(𝔽_3)` where `10 > 9`), plus verified size-16 `Eq3APFreeHeis 5` witness. |
| `C4.4` | 4 | `RothFrontier.Heisenberg.plane7_r3_exact_10`, `heis3_f7_prog_bracket_49_to_66` | **A / C** | Pure-kernel exact closure `r_3(𝔽_7²) = 10` and order-343 bracket `49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66`. |
| `C5.1` | 5 | `RothFrontier.Tier9Rankin.prod5Sharp_certified_dominance`, `tier9_all_256_lengths_beat_rankin_and_obryant`, `tier10_all_512_lengths_beat_rankin_and_obryant`, `rankin_all_tiers_ge_6_sharpened_infinite_dominance`, `tier9_d128_and_tier10_d256_separating_halfspaces` | **B** | Sharpened pure-integer log-bracket constant `prod5Sharp < 11.810`, universal Tier-9 (`k = 257..512`, 256 lengths) and Tier-10 (`k = 513..1024`, 512 lengths) dominance reaching `1,022/1,022` consecutive lengths `k = 3..1024`, sharpened infinite tail `n ≥ 6`, and explicit `D = 128` (`3^64`) & `D = 256` (`3^128`) separating half-spaces. Does NOT break Rankin's `1/⌈log₂ k⌉` asymptotic exponent. |
| `C6.1` | 6 | `RothFrontier.ExactSaturation.sat_k3_n17_exact`..`sat_k3_n24_exact`, `sat_k4_n15_exact`..`sat_k4_n21_exact`, `exact_saturation_phase_jumps_master` | **A / C** | Fifteen exact saturation closures (`s_3(17) = 5`, `s_3(18..24) = 6`, `s_4(15..16) = 7`, `s_4(17..21) = 8`) and machine-checked strict phase jumps `s_3(17) < s_3(18)` and `s_4(16) < s_4(17)`. |
| `C7.1` | 7 | `RothFrontier.Paley701Shannon.paley_sarkozy_557_exact`..`paley_sarkozy_701_exact` | **A / C** | Thirteen consecutive exact Paley–Sárközy clique closures `557 ≤ p ≤ 701` (`p ≡ 1 (mod 4)`), including first-ever pure-kernel `ω(P_{613}) = 12`. |
| `C7.2` | 7 | `RothFrontier.Paley701Shannon.c85_shannon_d8_record`..`c101_shannon_d8_record` | **B / C** | Nine consecutive pure-kernel `D = 8` odd-cycle Shannon capacity lower-bound records `C_85..C_101`, breaking `C_101` with `α(C_{101}^{⊠8}) ≥ 41,449,130,805,518` (`Θ(C_{101}) ≥ 50.372027115450`). Exact `Θ(C_n)` for odd `n ≥ 7` remains OPEN. |

## Explicitly Open Worldwide Problems (NOT Solved Here)

- **Erdős Problem #142** (\$10,000, asymptotic formula for `r_k(N)`): **REMAINS OPEN WORLDWIDE**.
- **Erdős Problem #3** (\$5,000, divergent reciprocal sum ⇒ arbitrarily long APs): **REMAINS OPEN WORLDWIDE**.
- **Breaking Rankin's `1/⌈log₂ k⌉` exponent for `k ≥ 4`**: **REMAINS OPEN WORLDWIDE**.
- **Full Erdős Problem #160** (4-AP colorings with `≥ 3` colors using `N^{o(1)}` or `O(N^{1/4})` colors): **REMAINS OPEN WORLDWIDE**.
- **Exact Shannon capacity `Θ(C_n)` for odd `n ≥ 7`**: **REMAINS OPEN WORLDWIDE**.
