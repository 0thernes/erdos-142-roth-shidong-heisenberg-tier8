# Erdős #142 Seven-Pillar Sovereign Frontier (Lean 4.36.0, Zero Mathlib)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_(Zero_Mathlib)-blue.svg)](lean-toolchain)
[![Code License: Apache-2.0](https://img.shields.io/badge/Code_License-Apache--2.0-green.svg)](LICENSE)
[![Docs License: CC-BY-4.0](https://img.shields.io/badge/Docs_License-CC--BY--4.0-lightgrey.svg)](LICENSE-DOCS)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Web:** [0thernes.art](https://0thernes.art) · **Contact:** `0_0@0thernes.art`  
**Status:** Machine-checked in zero-Mathlib Lean 4.36.0 (`autoImplicit = false`, `warningAsError = true`, zero `sorry`, zero `native_decide`, zero custom axioms) · **Not peer reviewed** · AI assistance in formalization and typesetting transparently disclosed (see [LIMITATIONS.md](LIMITATIONS.md)).

---

## Seven Machine-Checked Sovereign Pillars

| Pillar | Module | Headline Machine-Checked Results | Epistemic Class |
|---|---|---|---|
| **1** | `RothFrontier/RothIntegers1953AndKMSifting.lean` | Zero-Mathlib unconditional **Roth's Theorem (1953) over `ℤ`** (`r_3(N) = o(N)`, density increment `α ↦ α + α²/2400`) via pure-rational dyadic roots (`QTrig`, zero `ℝ`/`ℂ`/`π`) + unconditional all-`p` (`∀ N ≥ 1, ∀ p ≥ 1`) **Kelley–Meka (2023)** spectral positivity, Prop 2.5 convolution domination, & dense-fiber sifting | E / B |
| **2** | `RothFrontier/ShiDongErdos160Quartic.lean` | Zero-Mathlib **Shi–Dong (2026, arXiv:2607.20752)** cubic-norm quartic `ABBA` `p`-coloring on `𝔽_p⁴` & `125p`-coloring on `[0, p^4)` for all primes `p ≥ 5` + 3-bucket Behrend 5-pattern theorem + explicit base-13 `AABB`/`ABAB` sphere collisions + **new full Erdős #160 fixed-base cyclic records** `h(29^t) ≤ 8^t` (`0.61754`) and `h(31^t) ≤ 8^t` (`0.60555`) for all `t ≥ 0` | E / B / D |
| **3** | `RothFrontier/MartonPFREntropicF2.lean` | Zero-log pure-`Nat` **Shannon Information Theory** (Gibbs/KL, strong submodularity, data processing) + **Tao (2010) / GGMT (2023) Entropic Ruzsa Triangle** on `𝔽₂ⁿ` + **GGMT 4-Variable Marton Fibring Submodularity** on `(𝔽₂ⁿ)⁴` + combinatorial-to-entropic bridge + sharp `𝔽₂ⁿ` Freiman `3/2` subgroup closure | E / B |
| **4** | `RothFrontier/HeisenbergExactF5AndPencil.lean` | Universal all-odd-prime non-abelian Heisenberg pencil bound `r_3^{prog}(Heis_3(𝔽_p)) ≤ max(p², (p+1)r_3(𝔽_p²) - 2p)` & anisotropic quadratic-graph `≥ p²` lower bound + **exact `r_3^{prog}(Heis_3(𝔽_5)) = 25`** (closing `[25, 30]`) + **strict non-abelian phase inversion `16 ≤ r_3^{eq}(Heis_3(𝔽_5)) ≤ 24 < 25`** (opposite to `Heis_3(𝔽_3)` where `10 > 9`) + **exact `r_3(𝔽_7²) = 10`** + order-343 bracket **`49 ≤ r_3^{prog}(Heis_3(𝔽_7)) ≤ 66`** | A / B / D |
| **5** | `RothFrontier/Tier9RankinAndAllTierTower.lean` | Sharpened pure-integer log-bracket constant `prod5Sharp = 8260484960 / 699502230 < 11.810` (`> 86.71×` across all tiers `n ≥ 6`) + universal **Tier-9 (`k = 257..512`, all 256 lengths, `C_k < 87.705`, `C_{512} < 81.204`)** and **Tier-10 (`k = 513..1024`, all 512 lengths, `C_k < 144.820`, `C_{1024} < 135.122`)** Rankin/O'Bryant sweeps (`1,022/1,022` consecutive lengths `k = 3..1024`) + explicit `D = 128` (`3^64`) & `D = 256` (`3^128`) separating half-spaces | B |
| **6** | `RothFrontier/ExactSaturationJumps.lean` | Fifteen exact arithmetic-progression saturation closures (`s_3(17) = 5`, `s_3(18..24) = 6`, `s_4(15..16) = 7`, `s_4(17..21) = 8`) + strict phase jumps `s_3(17) < s_3(18)` and `s_4(16) < s_4(17)` | A / C |
| **7** | `RothFrontier/Paley701AndShannonC101.lean` | Thirteen consecutive exact **Paley–Sárközy clique closures `557 ≤ p ≤ 701`** (`p ≡ 1 (mod 4)`), including first-ever pure-kernel **`ω(P_{613}) = 12`** + nine consecutive `D = 8` **odd-cycle Shannon capacity records `C_85..C_101`**, breaking `C_101` with `α(C_{101}^{⊠8}) ≥ 41,449,130,805,518` (`Θ(C_{101}) ≥ 50.372027115450`) | A / B / C |

---

## Quick-Start Verification

```bash
# 1. Build the entire zero-Mathlib Lean 4.36.0 suite (zero warnings, warningAsError=true)
lake build RothFrontier Solution VerifyAxioms

# 2. Audit axioms of all 72 headline theorems + Solution.solve_all_seven_pillars (73 declarations)
lake env lean VerifyAxioms.lean

# 3. Independent fresh kernel replay
lake env leanchecker --fresh Solution
lake env leanchecker --fresh RothFrontier

# 4. AST-audited zero-float exact-integer Python oracle + live Lean tamper test
python3 scripts/verify_roth_frontier.py --tamper-test
```

See [REPLICATION.md](REPLICATION.md), [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md), [CLAIMS.md](CLAIMS.md), and [LIMITATIONS.md](LIMITATIONS.md) for full details.

---

## Honest Epistemic Boundaries

The following grand open problems **explicitly remain OPEN WORLDWIDE** and are **NOT** claimed solved by this repository:
- **Erdős Problem #142** ($10,000, asymptotic formula for `r_k(N)`)
- **Erdős Problem #3** ($5,000, divergent reciprocal sum ⇒ arbitrarily long APs)
- **Breaking Rankin's `1/⌈log₂ k⌉` exponent** for `k ≥ 4`
- **Full Erdős Problem #160** (`h(N) ≪ N^{1/4}` or `N^{o(1)}` across all 4-AP patterns simultaneously)
- **Full GGMT PFR `C ≤ 12` induction loop** and **Kelley–Meka asymptotic rate over `ℤ`**
- **Exact Shannon capacity `Θ(C_n)`** for odd `n ≥ 7`

---

## Verbatim Axiom Audit Summary

All 72 audited headline theorems and `Solution.solve_all_seven_pillars` (73 total audited declarations) depend strictly on a subset of `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms). Verbatim Lean 4.36.0 output is committed in [`audit_artifacts/verify_axioms_output.txt`](audit_artifacts/verify_axioms_output.txt).

---

## Licensing

- **Code** (`RothFrontier/`, `Challenge.lean`, `Solution.lean`, `VerifyAxioms.lean`, `scripts/`, `.github/`): [Apache-2.0](LICENSE)
- **Manuscript, PDF, & Documentation** (`paper/`, `dist/`, `README.md`, `*.md`): [CC-BY-4.0](LICENSE-DOCS)
