/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 673 (omega(P_673) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW673 : List Nat := [0, 5, 656, 585, 452, 492, 372, 311, 125, 65, 45]

theorem paley_sarkozy_673_exact :
    (IsSqDiffFree 673 paleyW673 ∧ paleyW673.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 673 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 673) (g := 5) (m := 11) (W := paleyW673) (by decide +kernel)

end RothFrontier.Paley701Shannon
