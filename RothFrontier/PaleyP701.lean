/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 701 (omega(P_701) = 10).
Memory-bounded 4-way split over peelK R (cuts 9, 21, 40) so each kernel
reduction runs in < 4 GB RAM on standard 16 GB Ubuntu CI runners.
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW701 : List Nat := [0, 2, 664, 641, 630, 494, 338, 437, 202, 129]

private theorem p701_pre : checkPaleyPrefix10 701 2 10 paleyW701 = true := by decide +kernel
private theorem p701_q1  : checkPaleySlice10 701 2 10 0 9 = true := by decide +kernel
private theorem p701_q2  : checkPaleySlice10 701 2 10 9 21 = true := by decide +kernel
private theorem p701_q3  : checkPaleySlice10 701 2 10 21 40 = true := by decide +kernel
private theorem p701_q4  : checkPaleyTail10  701 2 10 40 = true := by decide +kernel

theorem paley_sarkozy_701_exact :
    (IsSqDiffFree 701 paleyW701 ∧ paleyW701.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 701 A → A.length ≤ 10) :=
  exact_sarkozy_of_check10_split4 (c1 := 9) (c2 := 21) (c3 := 40)
    (by omega) (by omega) p701_pre p701_q1 p701_q2 p701_q3 p701_q4

end RothFrontier.Paley701Shannon
