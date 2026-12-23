/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 673 (omega(P_673) = 11).
Memory-bounded 4-way split over peelK R (cuts 8, 18, 34) so each kernel
reduction runs in < 4 GB RAM on standard 16 GB Ubuntu CI runners.
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW673 : List Nat := [0, 5, 656, 585, 452, 492, 372, 311, 125, 65, 45]

private theorem p673_pre : checkPaleyPrefix10 673 5 11 paleyW673 = true := by decide +kernel
private theorem p673_q1  : checkPaleySlice10 673 5 11 0 8 = true := by decide +kernel
private theorem p673_q2  : checkPaleySlice10 673 5 11 8 18 = true := by decide +kernel
private theorem p673_q3  : checkPaleySlice10 673 5 11 18 34 = true := by decide +kernel
private theorem p673_q4  : checkPaleyTail10  673 5 11 34 = true := by decide +kernel

theorem paley_sarkozy_673_exact :
    (IsSqDiffFree 673 paleyW673 ∧ paleyW673.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 673 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10_split4 (c1 := 8) (c2 := 18) (c3 := 34)
    (by omega) (by omega) p673_pre p673_q1 p673_q2 p673_q3 p673_q4

end RothFrontier.Paley701Shannon
