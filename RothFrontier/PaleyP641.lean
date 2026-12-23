/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 641 (omega(P_641) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW641 : List Nat := [0, 3, 6, 27, 30, 33, 217, 270, 337, 404, 431]

theorem paley_sarkozy_641_exact :
    (IsSqDiffFree 641 paleyW641 ∧ paleyW641.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 641 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 641) (g := 3) (m := 11) (W := paleyW641) (by decide +kernel)

end RothFrontier.Paley701Shannon
