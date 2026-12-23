/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 593 (omega(P_593) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW593 : List Nat := [0, 3, 586, 506, 419, 268, 181, 178, 88, 47, 6]

theorem paley_sarkozy_593_exact :
    (IsSqDiffFree 593 paleyW593 ∧ paleyW593.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 593 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 593) (g := 3) (m := 11) (W := paleyW593) (by decide +kernel)

end RothFrontier.Paley701Shannon
