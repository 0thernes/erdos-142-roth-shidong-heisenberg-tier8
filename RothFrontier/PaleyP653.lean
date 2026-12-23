/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 653 (omega(P_653) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW653 : List Nat := [0, 2, 5, 32, 35, 224, 263, 319, 427, 466, 650]

theorem paley_sarkozy_653_exact :
    (IsSqDiffFree 653 paleyW653 ∧ paleyW653.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 653 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 653) (g := 2) (m := 11) (W := paleyW653) (by decide +kernel)

end RothFrontier.Paley701Shannon
