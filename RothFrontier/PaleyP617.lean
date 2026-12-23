/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 617 (omega(P_617) = 11).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW617 : List Nat := [0, 3, 6, 23, 29, 184, 323, 412, 433, 439, 594]

theorem paley_sarkozy_617_exact :
    (IsSqDiffFree 617 paleyW617 ∧ paleyW617.length = 11) ∧
    (∀ A : List Nat, IsSqDiffFree 617 A → A.length ≤ 11) :=
  exact_sarkozy_of_check10 (p := 617) (g := 3) (m := 11) (W := paleyW617) (by decide +kernel)

end RothFrontier.Paley701Shannon
