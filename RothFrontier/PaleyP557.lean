/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 557 (omega(P_557) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW557 : List Nat := [0, 2, 5, 13, 58, 147, 204, 224, 349, 370, 512]

theorem paley_sarkozy_557_exact :
    (IsSqDiffFree 557 paleyW557 ∧ paleyW557.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 557 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 557) (g := 2) (m := 11) (W := paleyW557) (by decide +kernel)

end RothFrontier.Paley701Shannon
