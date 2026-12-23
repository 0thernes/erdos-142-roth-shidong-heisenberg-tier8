# Replication & Clean-Machine Verification Guide

**Repository:** `erdos-142-roth-shidong-heisenberg-tier8`  
**Toolchain:** Lean 4.36.0 (`leanprover/lean4:v4.36.0`, zero Mathlib) · Python `>= 3.9` · Tectonic (optional, for PDF rebuild)

## 1. Full Lean 4.36.0 Build (Zero Mathlib, Zero Warnings)

```bash
lake build RothFrontier Solution VerifyAxioms
```

Expected: Exit code `0`, zero errors, zero warnings (`warningAsError = true`, `autoImplicit = false`).

## 2. Machine-Checked Axiom Audit

```bash
lake env lean VerifyAxioms.lean
```

Expected: Every exported theorem prints axioms strictly contained in `[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms).

## 3. Independent Kernel Replay (`leanchecker`)

```bash
# Full fresh replay of Pillars 1-6 + PaleyCore10 (including Lean Init)
for m in \
  RothFrontier.RothIntegers1953AndKMSifting \
  RothFrontier.ShiDongErdos160Quartic \
  RothFrontier.MartonPFREntropicF2 \
  RothFrontier.HeisenbergExactF5AndPencil \
  RothFrontier.Tier9RankinAndAllTierTower \
  RothFrontier.ExactSaturationJumps \
  RothFrontier.PaleyCore10; do
  lake env leanchecker --fresh "$m"
done

# Isolated per-prime replay of all 13 Paley-Sárközy closures + Shannon/Solution
for p in 557 569 577 593 601 613 617 641 653 661 673 677 701; do
  lake env leanchecker "RothFrontier.PaleyP${p}"
done
lake env leanchecker RothFrontier.Paley701AndShannonC101
lake env leanchecker RothFrontier
lake env leanchecker Challenge
lake env leanchecker Solution
```

Expected: Exit code `0` with no errors (keeps peak RAM under ~3.5 GB per process).

## 4. Independent Zero-Float Python Oracle & Live Lean Tamper Test

```bash
python3 scripts/verify_roth_frontier.py --tamper-test
```

Expected:
- Self-AST zero-float / zero-`ast.Div` / zero-RNG audit passes.
- Source audit confirms zero `sorry`, `admit`, `native_decide`, custom `axiom`, or `Mathlib` imports across all proof files.
- Independent exact-integer verification passes across all 7 pillars.
- Live Lean kernel negative tamper test confirms Lean rejects both a false theorem (`1 = 2`) and `sorry` under `-DwarningAsError=true`.

## 5. Monograph PDF Compilation (Optional)

```bash
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates
```

Verify frozen PDF checksum against `CHECKSUMS.sha256`.
