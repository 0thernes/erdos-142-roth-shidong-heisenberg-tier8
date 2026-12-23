/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 569 (omega(P_569) = 9).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW569 : List Nat := [0, 3, 6, 27, 30, 54, 521, 545, 548]

theorem paley_sarkozy_569_exact :
    (IsSqDiffFree 569 paleyW569 ∧ paleyW569.length = 9) ∧
    (∀ A : List Nat, IsSqDiffFree 569 A → A.length ≤ 9) :=
  exact_sarkozy_of_check10 (p := 569) (g := 3) (m := 9) (W := paleyW569) (by decide +kernel)

end RothFrontier.Paley701Shannon
