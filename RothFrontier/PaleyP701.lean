/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 7 Isolated Exact Paley-Sarkozy Closure: p = 701 (omega(P_701) = 10).
-/
import RothFrontier.PaleyCore10

namespace RothFrontier.Paley701Shannon

open RothFrontier.PaleyCore10

def paleyW701 : List Nat := [0, 2, 664, 641, 630, 494, 338, 437, 202, 129]

theorem paley_sarkozy_701_exact :
    (IsSqDiffFree 701 paleyW701 ∧ paleyW701.length = 10) ∧
    (∀ A : List Nat, IsSqDiffFree 701 A → A.length ≤ 10) :=
  exact_sarkozy_of_check10 (p := 701) (g := 2) (m := 10) (W := paleyW701) (by decide +kernel)

end RothFrontier.Paley701Shannon
