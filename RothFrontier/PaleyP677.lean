/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 677 (omega(P_677) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW677 : List Nat := [0, 2, 635, 612, 632, 559, 357, 609, 245, 192, 120]

theorem paley_sarkozy_677_exact :
    (IsSqDiffFree 677 paleyW677 ∧ paleyW677.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 677 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 677) (g := 2) (m := 11) (W := paleyW677) (by decide +kernel)

end RothFrontier.Paley701Shannon
