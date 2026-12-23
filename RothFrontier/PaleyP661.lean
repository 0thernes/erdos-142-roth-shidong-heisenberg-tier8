/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 661 (omega(P_661) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW661 : List Nat := [0, 2, 639, 573, 550, 560, 468, 445, 411, 379, 357]

theorem paley_sarkozy_661_exact :
    (IsSqDiffFree 661 paleyW661 ∧ paleyW661.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 661 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 661) (g := 2) (m := 11) (W := paleyW661) (by decide +kernel)

end RothFrontier.Paley701Shannon
