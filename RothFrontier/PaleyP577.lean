/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 577 (omega(P_577) = 10).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW577 : List Nat := [0, 5, 15, 20, 78, 175, 188, 348, 409, 422]

theorem paley_sarkozy_577_exact :
    (IsSqDiffFree 577 paleyW577 ∧ paleyW577.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 577 A → A.length ≤ 10) :=
  exact_sarkozy_of_check10 (p := 577) (g := 5) (m := 10) (W := paleyW577) (by decide +kernel)

end RothFrontier.Paley701Shannon
