/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 613 (omega(P_613) = 12).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW613 : List Nat := [0, 2, 580, 541, 536, 530, 373, 406, 368, 238, 233, 128]

theorem paley_sarkozy_613_exact :
    (IsSqDiffFree 613 paleyW613 ∧ paleyW613.length = 12) ∧
    (∀ A : List Nat, IsSqDiffFree 613 A → A.length ≤ 12) :=
  exact_sarkozy_of_check10 (p := 613) (g := 2) (m := 12) (W := paleyW613) (by decide +kernel)

end RothFrontier.Paley701Shannon
