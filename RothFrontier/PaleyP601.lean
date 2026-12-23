/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 601 (omega(P_601) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW601 : List Nat := [0, 7, 594, 538, 573, 436, 380, 221, 165, 264, 109]

theorem paley_sarkozy_601_exact :
    (IsSqDiffFree 601 paleyW601 ∧ paleyW601.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 601 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 601) (g := 7) (m := 11) (W := paleyW601) (by decide +kernel)

end RothFrontier.Paley701Shannon
