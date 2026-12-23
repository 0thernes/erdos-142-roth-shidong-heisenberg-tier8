/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 661 (omega(P_661) = 11).
Memory-bounded 4-way split over peelK R (cuts 8, 18, 35) so each kernel
reduction runs in < 4 GB RAM on standard 16 GB Ubuntu CI runners.
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW661 : List Nat := [0, 2, 639, 573, 550, 560, 468, 445, 411, 379, 357]

private theorem p661_pre : checkPaleyPrefix10 661 2 11 paleyW661 = true := by decide +kernel
private theorem p661_q1  : checkPaleySlice10 661 2 11 0 8 = true := by decide +kernel
private theorem p661_q2  : checkPaleySlice10 661 2 11 8 18 = true := by decide +kernel
private theorem p661_q3  : checkPaleySlice10 661 2 11 18 35 = true := by decide +kernel
private theorem p661_q4  : checkPaleyTail10  661 2 11 35 = true := by decide +kernel

theorem paley_sarkozy_661_exact :
    (IsSqDiffFree 661 paleyW661 ∧ paleyW661.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 661 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10_split4 (c1 := 8) (c2 := 18) (c3 := 35)
    (by omega) (by omega) p661_pre p661_q1 p661_q2 p661_q3 p661_q4

end RothFrontier.Paley701Shannon
