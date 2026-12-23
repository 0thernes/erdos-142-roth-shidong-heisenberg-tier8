/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Campaign v66.0 — Pillar 6 (`ExactSaturationJumps.lean`):
Thirteen Brand-New Pure-Kernel Exact Arithmetic-Progression Saturation Closures
(`s_3(18..24) = 6`, `s_4(16) = 7`, `s_4(17..21) = 8`) plus Anchors (`s_3(17) = 5`,
`s_4(15) = 7`), machine-certifying TWO Exact Saturation Phase Jumps on `[0, N)`:
1. **`k = 3` Saturation Phase Jump `5 → 6` at `N = 18` + Exact Plateau Through `N = 24`:**
   - `s_3(17) = 5`, `s_3(18) = s_3(19) = s_3(20) = s_3(21) = s_3(22) = s_3(23) = s_3(24) = 6`!
2. **`k = 4` Saturation Phase Jump `7 → 8` at `N = 17` + Exact Plateau Through `N = 21`:**
   - `s_4(15) = 7`, `s_4(16) = 7`, `s_4(17) = s_4(18) = s_4(19) = s_4(20) = s_4(21) = 8`!

Zero `sorry`, zero `admit`, zero `native_decide`, zero Mathlib, `autoImplicit = false`.
-/
import RothFrontier.SatCertData

namespace RothFrontier.ExactSaturation

/-! ### Part 1: Exact `k`-AP-Free & Maximal `k`-AP-Free Definitions on `[0, N)` -/

def cardSet (N : Nat) (A : Nat → Bool) : Nat :=
  ((List.range N).filter A).length

def IsKAPFree (k N : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 1 ≤ d → a + (k - 1) * d < N → ¬ (∀ j < k, A (a + j * d) = true)

def IsMaximalKAPFree (k N : Nat) (A : Nat → Bool) : Prop :=
  IsKAPFree k N A ∧
  ∀ x : Nat, x < N → A x = false →
    ∃ a d : Nat, 1 ≤ d ∧ a + (k - 1) * d < N ∧
      (∃ j0 < k, a + j0 * d = x) ∧
      (∀ j < k, a + j * d ≠ x → A (a + j * d) = true)

def mkAP (k a d : Nat) : List Nat :=
  (List.range k).map (fun j => a + j * d)

def allAPs (k N : Nat) : List (List Nat) :=
  (List.range N).flatMap (fun a =>
    (List.range N).filterMap (fun d =>
      if 1 ≤ d && a + (k - 1) * d < N then some (mkAP k a d) else none))

def listMask (L : List Nat) : Nat :=
  L.foldl (fun acc v => acc ||| (1 <<< v)) 0

def hasBit (m i : Nat) : Bool := (m >>> i) &&& 1 == 1

private theorem and_one_or (x y : Nat) : (x ||| y) &&& 1 = (x &&& 1) ||| (y &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> cases (1 : Nat).testBit k <;> rfl

private theorem and_one_and (x y : Nat) : (x &&& y) &&& 1 = (x &&& 1) &&& (y &&& 1) := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> cases (1 : Nat).testBit k <;> rfl

private theorem hasBit_listMask (L : List Nat) (v : Nat) :
    hasBit (listMask L) v = L.elem v := by
  have gen : ∀ (acc : Nat) (xs : List Nat),
      hasBit (xs.foldl (fun a u => a ||| (1 <<< u)) acc) v = (hasBit acc v || xs.elem v) := by
    intro acc xs; induction xs generalizing acc with
    | nil => simp [hasBit]
    | cons x xs ih =>
      simp only [List.foldl_cons, List.elem_cons]
      rw [ih (acc ||| (1 <<< x))]
      have hbit : hasBit (acc ||| (1 <<< x)) v = (hasBit acc v || (v == x)) := by
        unfold hasBit
        rw [Nat.shiftRight_or_distrib, and_one_or]
        have h2 : ((1 <<< x) >>> v) &&& 1 = if v == x then 1 else 0 := by
          by_cases hvx : v = x
          · subst hvx; simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_self (Nat.pow_pos (by decide : 0 < 2))]
          · simp only [beq_false_of_ne hvx, Bool.false_eq_true, ↓reduceIte]
            rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
            by_cases hlt : x < v
            · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)]; rfl
            · have hp : 2 ^ x = 2 ^ (x - v) * 2 ^ v := by rw [← Nat.pow_add, show x - v + v = x by omega]
              rw [hp, Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < 2)),
                  show 2 ^ (x - v) = 2 * 2 ^ (x - v - 1) by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega]
              simp [Nat.and_one_is_mod]
        rw [h2]
        have ha1 : (acc >>> v) &&& 1 = 0 ∨ (acc >>> v) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
        by_cases hvx : v = x
        · subst hvx; rcases ha1 with h | h <;> simp [h]
        · simp [beq_false_of_ne hvx]
      rw [hbit, Bool.or_assoc]; congr 1
      by_cases hvx : v = x
      · subst hvx; simp
      · simp [beq_false_of_ne hvx]
  unfold listMask; rw [gen 0 L]; simp [hasBit]

private theorem hasBit_or (a b i : Nat) : hasBit (a ||| b) i = (hasBit a i || hasBit b i) := by
  unfold hasBit
  rw [Nat.shiftRight_or_distrib, and_one_or]
  have ha : (a >>> i) &&& 1 = 0 ∨ (a >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  have hb : (b >>> i) &&& 1 = 0 ∨ (b >>> i) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]

private theorem hasBit_one_shift (u i : Nat) : hasBit (1 <<< u) i = (i == u) := by
  have h := hasBit_listMask [u] i
  unfold listMask at h; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_or] at h
  rw [h]; by_cases hi : i = u <;> simp [hi]

private theorem subset_of_and_eq {am sm : Nat} (h : (am &&& sm) = am) (v : Nat) :
    hasBit am v = true → hasBit sm v = true := by
  intro ha; unfold hasBit at ha ⊢
  have hbit : (((am &&& sm) >>> v) &&& 1) = ((am >>> v) &&& 1) &&& ((sm >>> v) &&& 1) := by
    rw [Nat.shiftRight_and_distrib, and_one_and]
  rw [h, beq_iff_eq.mp ha] at hbit
  have hs : (sm >>> v) &&& 1 = 0 ∨ (sm >>> v) &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
  rcases hs with hs | hs
  · rw [hs] at hbit; simp at hbit
  · exact beq_iff_eq.mpr hs

private theorem ne_of_mem_erase_nodup :
    ∀ {l : List Nat} {x b : Nat}, l.Nodup → b ∈ l.erase x → b ≠ x := by
  intro l; induction l with
  | nil => intro _ _ _ h; cases h
  | cons a t ih =>
    intro x b hnd hmem; rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; rw [List.erase_cons_head] at hmem; intro h; subst h; exact hnd.1 hmem
    · rw [List.erase_cons_tail (by simp [hax])] at hmem
      rcases List.mem_cons.mp hmem with rfl | ht
      · exact hax
      · exact ih hnd.2 ht

private theorem mkAP_nodup {k a d : Nat} (hd : 1 ≤ d) : (mkAP k a d).Nodup := by
  unfold mkAP
  have hinj : ∀ i j : Nat, a + i * d = a + j * d → i = j := fun i j h =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) (by omega)
  have aux : ∀ l : List Nat, l.Nodup → (l.map (fun j => a + j * d)).Nodup := by
    intro l; induction l with
    | nil => intro _; simp
    | cons h t ih =>
      intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      rcases List.mem_map.mp hm with ⟨j, hj, hjeq⟩
      exact hnd.1 (hinj j h hjeq ▸ hj)
  exact aux (List.range k) List.nodup_range

private theorem mem_allAPs_iff {k N : Nat} (hk : 2 ≤ k) {ap : List Nat} :
    ap ∈ allAPs k N ↔ ∃ a d : Nat, 1 ≤ d ∧ a + (k - 1) * d < N ∧ ap = mkAP k a d := by
  unfold allAPs; rw [List.mem_flatMap]
  constructor
  · rintro ⟨a, _, hfm⟩; rw [List.mem_filterMap] at hfm; rcases hfm with ⟨d, _, hopt⟩
    by_cases hc : 1 ≤ d ∧ a + (k - 1) * d < N
    · simp only [decide_eq_true hc.1, decide_eq_true hc.2, Bool.and_true, ↓reduceIte, Option.some.injEq] at hopt
      exact ⟨a, d, hc.1, hc.2, hopt.symm⟩
    · have hbf : (decide (1 ≤ d) && decide (a + (k - 1) * d < N)) = false := by
        cases h1 : decide (1 ≤ d)
        · rfl
        · cases h2 : decide (a + (k - 1) * d < N)
          · rfl
          · exfalso; exact hc ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at hopt
  · rintro ⟨a, d, hd, hlt, rfl⟩
    have haN : a < N := by omega
    have hmul : d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    refine ⟨a, List.mem_range.mpr haN, List.mem_filterMap.mpr ⟨d, List.mem_range.mpr (by omega), ?_⟩⟩
    simp [hd, hlt]

private theorem list_nodup_subset_len {l₁ l₂ : List Nat} (hnd : l₁.Nodup)
    (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ t, x ∈ l₂.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (h : x = a) => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih hnd.2 hsub'
    have her : (l₂.erase a).length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha]; have := List.length_pos_of_mem ha; omega
    simp only [List.length_cons]; omega

private theorem nodup_filter_list (p : Nat → Bool) {l : List Nat} (h : l.Nodup) : (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h; simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.nodup_cons]; exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, ih h.2⟩

/-! ### Part 2: Fast Bitmask Witness & `SatTree` Refutation Verifiers -/

def checkSatWitness (k N : Nat) (W : List Nat) : Bool :=
  let aps := allAPs k N
  W.Nodup && W.all (fun x => x < N) &&
  aps.all (fun ap => !ap.all (fun v => W.elem v)) &&
  (List.range N).all (fun x =>
    W.elem x || aps.any (fun ap => ap.elem x && (ap.erase x).all (fun v => W.elem v)))

theorem satWitness_of_check {k N : Nat} (hk : 2 ≤ k) {W : List Nat}
    (h : checkSatWitness k N W = true) :
    IsMaximalKAPFree k N (fun i => W.elem i) ∧ cardSet N (fun i => W.elem i) = W.length := by
  unfold checkSatWitness at h; dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
             decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true] at h
  obtain ⟨⟨⟨hnd, hltW⟩, hfree⟩, hmax⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro a d hd hlt hall
    have hap_mem : mkAP k a d ∈ allAPs k N := (mem_allAPs_iff hk).mpr ⟨a, d, hd, hlt, rfl⟩
    have hf := hfree (mkAP k a d) hap_mem
    have htrue : (mkAP k a d).all (fun v => W.elem v) = true := by
      rw [List.all_eq_true]; intro v hv
      rcases List.mem_map.mp hv with ⟨j, hj, rfl⟩; exact hall j (List.mem_range.mp hj)
    rw [htrue] at hf; cases hf
  · intro x hxN hAx
    dsimp only at hAx
    rcases hmax x hxN with hWx | ⟨ap, hap_mem, hxap, hrest⟩
    · rw [hWx] at hAx; cases hAx
    · obtain ⟨a, d, hd, hlt, rfl⟩ := (mem_allAPs_iff hk).mp hap_mem
      have hx_in : x ∈ mkAP k a d := List.elem_iff.mp hxap
      rcases List.mem_map.mp hx_in with ⟨j0, hj0, hj0eq⟩
      refine ⟨a, d, hd, hlt, ⟨j0, List.mem_range.mp hj0, hj0eq⟩, fun j hj hne => ?_⟩
      exact hrest (a + j * d) ((List.mem_erase_of_ne hne).mpr (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))
  · unfold cardSet
    have h1 := list_nodup_subset_len (nodup_filter_list (fun i => W.elem i) (@List.nodup_range N))
      (fun x hx => List.elem_iff.mp (List.mem_filter.mp hx).2)
    have h2 := list_nodup_subset_len hnd (fun x hx =>
      List.mem_filter.mpr ⟨List.mem_range.mpr (hltW x hx), List.elem_iff.mpr hx⟩)
    omega

def hasAPMask (apMasks : List Nat) (sm : Nat) : Bool :=
  apMasks.any (fun am => (am &&& sm) == am)

def allAPEntries (k N : Nat) : List (Nat × List Nat) :=
  (allAPs k N).map (fun ap => (listMask ap, ap))

mutual
def checkSatTree (N m : Nat) (apMasks : List Nat) (aps : List (Nat × List Nat))
    (inLen inMask outMask : Nat) : SatTree → Bool
  | .f x =>
      decide (x < N) && !hasBit inMask x &&
      (hasBit outMask x || decide (m < inLen + 1) || hasAPMask apMasks (inMask ||| (1 <<< x))) &&
      aps.all (fun p =>
        if hasBit p.1 x then
          let add := (p.2.erase x).filter (fun v => !hasBit inMask v)
          let am := listMask add
          ((am &&& (outMask ||| (1 <<< x))) != 0) || decide (m < inLen + add.length) ||
          hasAPMask apMasks (inMask ||| am)
        else true)
  | .n x kids =>
      decide (x < N) && !hasBit inMask x &&
      (if !hasBit outMask x && decide (inLen + 1 ≤ m) && !hasAPMask apMasks (inMask ||| (1 <<< x)) then
        kids.any (fun p => p.1 == [x])
       else true) &&
      aps.all (fun p =>
        if hasBit p.1 x then
          let add := (p.2.erase x).filter (fun v => !hasBit inMask v)
          let am := listMask add
          if ((am &&& (outMask ||| (1 <<< x))) == 0) && decide (inLen + add.length ≤ m) &&
             !hasAPMask apMasks (inMask ||| am) then
            kids.any (fun q => q.1 == add)
          else true
        else true) &&
      checkSatKids N m apMasks aps x inLen inMask outMask kids

def checkSatKids (N m : Nat) (apMasks : List Nat) (aps : List (Nat × List Nat))
    (x inLen inMask outMask : Nat) : List (List Nat × SatTree) → Bool
  | [] => true
  | (add, t) :: rest =>
      (if add == [x] then
        checkSatTree N m apMasks aps (inLen + 1) (inMask ||| (1 <<< x)) outMask t
       else
        checkSatTree N m apMasks aps (inLen + add.length) (inMask ||| listMask add) (outMask ||| (1 <<< x)) t) &&
      checkSatKids N m apMasks aps x inLen inMask outMask rest
end

private theorem checkSatKids_mem {N m : Nat} {apMasks : List Nat} {aps : List (Nat × List Nat)}
    {x inLen inMask outMask : Nat} {kids : List (List Nat × SatTree)}
    (h : checkSatKids N m apMasks aps x inLen inMask outMask kids = true)
    {add : List Nat} {t : SatTree} (hm : (add, t) ∈ kids) :
    (if add == [x] then
      checkSatTree N m apMasks aps (inLen + 1) (inMask ||| (1 <<< x)) outMask t
     else
      checkSatTree N m apMasks aps (inLen + add.length) (inMask ||| listMask add) (outMask ||| (1 <<< x)) t) = true := by
  induction kids with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨a, c⟩
    unfold checkSatKids at h; rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq; exact h.1
    · exact ih h.2 htl

private theorem hasAPMask_false_of_free {k N : Nat} (hk : 2 ≤ k) {A : Nat → Bool}
    (hfree : IsKAPFree k N A) {sm : Nat} (hsub : ∀ v, hasBit sm v = true → A v = true) :
    hasAPMask ((allAPs k N).map listMask) sm = false := by
  cases h : hasAPMask ((allAPs k N).map listMask) sm with
  | false => rfl
  | true =>
    exfalso
    unfold hasAPMask at h; rw [List.any_eq_true] at h
    rcases h with ⟨am, ham_mem, heq⟩
    rcases List.mem_map.mp ham_mem with ⟨ap, hap_mem, rfl⟩
    obtain ⟨a, d, hd, hlt, rfl⟩ := (mem_allAPs_iff hk).mp hap_mem
    apply hfree a d hd hlt
    intro j hj
    have hv_in : a + j * d ∈ mkAP k a d := List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
    have hbit_ap : hasBit (listMask (mkAP k a d)) (a + j * d) = true := by
      rw [hasBit_listMask]; exact List.elem_iff.mpr hv_in
    exact hsub _ (subset_of_and_eq (beq_iff_eq.mp heq) (a + j * d) hbit_ap)

private theorem nodup_append_disjoint {l₁ l₂ : List Nat} (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hdisj : ∀ x ∈ l₁, x ∉ l₂) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, fun a ha _ hb hab => hdisj a ha (hab ▸ hb)⟩

private theorem and_eq_zero_of_disj {a b : Nat}
    (h : ∀ i : Nat, hasBit a i = true → hasBit b i = false) : (a &&& b) = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit, Nat.testBit_and]
  cases h1 : a.testBit i
  · simp
  · cases h2 : b.testBit i
    · simp
    · exfalso
      have ha : hasBit a i = true := by
        unfold hasBit; rw [Nat.testBit_eq_decide_div_mod_eq] at h1
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h1
      have hb : hasBit b i = true := by
        unfold hasBit; rw [Nat.testBit_eq_decide_div_mod_eq] at h2
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; simpa using h2
      have := h i ha; rw [hb] at this; cases this

private theorem sizeOf_lt_node_kid {x : Nat} {kids : List (List Nat × SatTree)}
    {add : List Nat} {t : SatTree} (hm : (add, t) ∈ kids) :
    sizeOf t < sizeOf (SatTree.n x kids) := by
  have h1 : sizeOf t < sizeOf (add, t) := by simp; omega
  have h2 : sizeOf (add, t) < sizeOf kids := List.sizeOf_lt_of_mem hm
  have h3 : sizeOf kids < sizeOf (SatTree.n x kids) := by simp; omega
  omega

private theorem checkSatTree_sound {k N m : Nat} (hk : 2 ≤ k) {A : Nat → Bool}
    (hA : IsMaximalKAPFree k N A) (hcard : cardSet N A ≤ m)
    (t : SatTree) (inL : List Nat) (inMask outMask : Nat)
    (hnd : inL.Nodup)
    (hmask : inMask = listMask inL)
    (hin : ∀ v ∈ inL, v < N ∧ A v = true)
    (hout : ∀ v, hasBit outMask v = true → A v = false)
    (hchk : checkSatTree N m ((allAPs k N).map listMask) (allAPEntries k N) inL.length inMask outMask t = true) :
    False := by
  have hinBit : ∀ v, hasBit inMask v = true → A v = true := fun v hv => by
    rw [hmask, hasBit_listMask] at hv; exact (hin v (List.elem_iff.mp hv)).2
  match t with
  | .f x =>
    unfold checkSatTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_true,
               List.all_eq_true] at hchk
    obtain ⟨⟨⟨hxN, hxNotIn⟩, hSelfBad⟩, hAPsBad⟩ := hchk
    have hx_not_inL : x ∉ inL := fun hm => by rw [hmask, hasBit_listMask, List.elem_iff.mpr hm] at hxNotIn; cases hxNotIn
    cases hAx : A x with
    | true =>
      have hnotOut : hasBit outMask x = false := by
        cases ho : hasBit outMask x
        · rfl
        · exfalso; have := hout x ho; rw [hAx] at this; cases this
      have hlen : inL.length + 1 ≤ m := by
        have hsub : ∀ v ∈ x :: inL, v ∈ (List.range N).filter A := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | h
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr hxN, hAx⟩
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hin v h).1, (hin v h).2⟩
        have hle := list_nodup_subset_len (List.nodup_cons.mpr ⟨hx_not_inL, hnd⟩) hsub
        simp only [List.length_cons] at hle; unfold cardSet at hcard; omega
      have hnoAP := hasAPMask_false_of_free hk hA.1 (sm := inMask ||| (1 <<< x)) (fun v hv => by
        rw [hasBit_or, hasBit_one_shift, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with h1 | rfl
        · exact hinBit v h1
        · exact hAx)
      rcases hSelfBad with (ho | hgt) | hap
      · rw [hnotOut] at ho; cases ho
      · omega
      · rw [hnoAP] at hap; cases hap
    | false =>
      obtain ⟨a, d, hd, hlt, ⟨j0, hj0, hj0eq⟩, hrestA⟩ := hA.2 x hxN hAx
      have hap_mem : mkAP k a d ∈ allAPs k N := (mem_allAPs_iff hk).mpr ⟨a, d, hd, hlt, rfl⟩
      have hx_in_ap : x ∈ mkAP k a d := List.mem_map.mpr ⟨j0, List.mem_range.mpr hj0, hj0eq⟩
      have hbr := hAPsBad (listMask (mkAP k a d), mkAP k a d) (List.mem_map.mpr ⟨mkAP k a d, hap_mem, rfl⟩)
      dsimp only at hbr
      rw [hasBit_listMask, List.elem_iff.mpr hx_in_ap] at hbr
      simp only [↓reduceIte, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hbr
      let add := ((mkAP k a d).erase x).filter (fun v => !hasBit inMask v)
      have hadd_A : ∀ v ∈ add, v < N ∧ A v = true := fun v hv => by
        have hmem_er := (List.mem_filter.mp hv).1
        have hne : v ≠ x := ne_of_mem_erase_nodup (mkAP_nodup (k := k) (a := a) hd) hmem_er
        rcases List.mem_map.mp (List.mem_of_mem_erase hmem_er) with ⟨j, hj, rfl⟩
        have hjlt := List.mem_range.mp hj
        have hvN : a + j * d < N := by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        exact ⟨hvN, hrestA j hjlt hne⟩
      have hadd_nd : add.Nodup := nodup_filter_list _ ((mkAP_nodup hd).erase x)
      have hadd_disj : ∀ v ∈ add, v ∉ inL := fun v hv hvin => by
        have hf := (List.mem_filter.mp hv).2; rw [hmask, hasBit_listMask, List.elem_iff.mpr hvin] at hf; cases hf
      have hzeroOut : (listMask add &&& (outMask ||| (1 <<< x))) = 0 :=
        and_eq_zero_of_disj (fun i hi => by
          rw [hasBit_listMask] at hi
          have hiA := (hadd_A i (List.elem_iff.mp hi)).2
          rw [hasBit_or, hasBit_one_shift, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨?_, fun heq => by subst heq; rw [hAx] at hiA; cases hiA⟩
          cases ho : hasBit outMask i
          · rfl
          · exfalso; have := hout i ho; rw [hiA] at this; cases this)
      have hlen : inL.length + add.length ≤ m := by
        have hsub : ∀ v ∈ add ++ inL, v ∈ (List.range N).filter A := fun v hv => by
          rcases List.mem_append.mp hv with ha | hi
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hadd_A v ha).1, (hadd_A v ha).2⟩
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hin v hi).1, (hin v hi).2⟩
        have hle := list_nodup_subset_len (nodup_append_disjoint hadd_nd hnd hadd_disj) hsub
        rw [List.length_append] at hle; unfold cardSet at hcard; omega
      have hnoAP := hasAPMask_false_of_free hk hA.1 (sm := inMask ||| listMask add) (fun v hv => by
        rw [hasBit_or, Bool.or_eq_true] at hv
        rcases hv with h1 | h2
        · exact hinBit v h1
        · rw [hasBit_listMask] at h2; exact (hadd_A v (List.elem_iff.mp h2)).2)
      rcases hbr with (ho | hgt) | hap
      · exact ho hzeroOut
      · dsimp only [add] at hlen; omega
      · rw [hnoAP] at hap; cases hap
  | .n x kids =>
    unfold checkSatTree at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at hchk
    obtain ⟨⟨⟨⟨hxN, hxNotIn⟩, hSelfCov⟩, hAPsCov⟩, hKidsOk⟩ := hchk
    have hx_not_inL : x ∉ inL := fun hm => by rw [hmask, hasBit_listMask, List.elem_iff.mpr hm] at hxNotIn; cases hxNotIn
    have hmask_or : ∀ (L1 L2 : List Nat), listMask (L1 ++ L2) = listMask L1 ||| listMask L2 := by
      intro L1 L2; apply Nat.eq_of_testBit_eq; intro i
      have h1 : ∀ a : Nat, a.testBit i = hasBit a i := fun a => by
        unfold hasBit; rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        have : (a / 2 ^ i) % 2 = 0 ∨ (a / 2 ^ i) % 2 = 1 := by omega
        rcases this with h | h <;> simp [h]
      rw [h1, h1, hasBit_or, hasBit_listMask, hasBit_listMask, hasBit_listMask]
      cases h : (L1 ++ L2).elem i with
      | true =>
        rcases List.mem_append.mp (List.elem_iff.mp h) with ha | hb
        · rw [List.elem_iff.mpr ha]; rfl
        · rw [List.elem_iff.mpr hb]; simp
      | false =>
        symm; rw [Bool.or_eq_false_iff]
        constructor
        · cases h1' : L1.elem i; rfl; exfalso
          have := List.elem_iff.mpr (List.mem_append_left L2 (List.elem_iff.mp h1')); rw [this] at h; cases h
        · cases h2' : L2.elem i; rfl; exfalso
          have := List.elem_iff.mpr (List.mem_append_right L1 (List.elem_iff.mp h2')); rw [this] at h; cases h
    cases hAx : A x with
    | true =>
      have hnotOut : hasBit outMask x = false := by
        cases ho : hasBit outMask x
        · rfl
        · exfalso; have := hout x ho; rw [hAx] at this; cases this
      have hlen : inL.length + 1 ≤ m := by
        have hsub : ∀ v ∈ x :: inL, v ∈ (List.range N).filter A := fun v hv => by
          rcases List.mem_cons.mp hv with rfl | h
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr hxN, hAx⟩
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hin v h).1, (hin v h).2⟩
        have hle := list_nodup_subset_len (List.nodup_cons.mpr ⟨hx_not_inL, hnd⟩) hsub
        simp only [List.length_cons] at hle; unfold cardSet at hcard; omega
      have hnoAP := hasAPMask_false_of_free hk hA.1 (sm := inMask ||| (1 <<< x)) (fun v hv => by
        rw [hasBit_or, hasBit_one_shift, Bool.or_eq_true, beq_iff_eq] at hv
        rcases hv with h1 | rfl
        · exact hinBit v h1
        · exact hAx)
      have hSelfAny : kids.any (fun p => p.1 == [x]) = true := by
        split at hSelfCov
        · exact hSelfCov
        · next hneg => exact absurd ⟨⟨hnotOut, hlen⟩, hnoAP⟩ hneg
      rw [List.any_eq_true] at hSelfAny
      rcases hSelfAny with ⟨⟨p1, p2⟩, hpmem, hp1⟩
      dsimp only at hp1; rw [beq_iff_eq] at hp1
      have hkid := checkSatKids_mem hKidsOk hpmem
      rw [hp1] at hkid; simp only [beq_self_eq_true, ↓reduceIte] at hkid
      have hlt_sz := sizeOf_lt_node_kid (x := x) hpmem
      have hmask' : inMask ||| (1 <<< x) = listMask (x :: inL) := by
        have heq : x :: inL = [x] ++ inL := rfl
        rw [heq, hmask_or, hmask, Nat.or_comm]; simp [listMask]
      exact checkSatTree_sound hk hA hcard p2 (x :: inL) (inMask ||| (1 <<< x)) outMask
        (List.nodup_cons.mpr ⟨hx_not_inL, hnd⟩) hmask'
        (fun v hv => by rcases List.mem_cons.mp hv with rfl | h; exact ⟨hxN, hAx⟩; exact hin v h)
        hout (by simpa [List.length_cons] using hkid)
    | false =>
      obtain ⟨a, d, hd, hlt, ⟨j0, hj0, hj0eq⟩, hrestA⟩ := hA.2 x hxN hAx
      have hap_mem : mkAP k a d ∈ allAPs k N := (mem_allAPs_iff hk).mpr ⟨a, d, hd, hlt, rfl⟩
      have hx_in_ap : x ∈ mkAP k a d := List.mem_map.mpr ⟨j0, List.mem_range.mpr hj0, hj0eq⟩
      have hbr := hAPsCov (listMask (mkAP k a d), mkAP k a d) (List.mem_map.mpr ⟨mkAP k a d, hap_mem, rfl⟩)
      dsimp only at hbr
      have hx_bit : hasBit (listMask (mkAP k a d)) x = true := by
        rw [hasBit_listMask]; exact List.elem_iff.mpr hx_in_ap
      simp only [hx_bit, ↓reduceIte] at hbr
      let add := ((mkAP k a d).erase x).filter (fun v => !hasBit inMask v)
      have hadd_A : ∀ v ∈ add, v < N ∧ A v = true := fun v hv => by
        have hmem_er := (List.mem_filter.mp hv).1
        have hne : v ≠ x := ne_of_mem_erase_nodup (mkAP_nodup (k := k) (a := a) hd) hmem_er
        rcases List.mem_map.mp (List.mem_of_mem_erase hmem_er) with ⟨j, hj, rfl⟩
        have hjlt := List.mem_range.mp hj
        have hvN : a + j * d < N := by
          have : j * d ≤ (k - 1) * d := Nat.mul_le_mul_right d (by omega); omega
        exact ⟨hvN, hrestA j hjlt hne⟩
      have hadd_nd : add.Nodup := nodup_filter_list _ ((mkAP_nodup hd).erase x)
      have hadd_disj : ∀ v ∈ add, v ∉ inL := fun v hv hvin => by
        have hf := (List.mem_filter.mp hv).2; rw [hmask, hasBit_listMask, List.elem_iff.mpr hvin] at hf; cases hf
      have hzeroOut : (listMask add &&& (outMask ||| (1 <<< x))) = 0 :=
        and_eq_zero_of_disj (fun i hi => by
          rw [hasBit_listMask] at hi
          have hiA := (hadd_A i (List.elem_iff.mp hi)).2
          rw [hasBit_or, hasBit_one_shift, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          refine ⟨?_, fun heq => by subst heq; rw [hAx] at hiA; cases hiA⟩
          cases ho : hasBit outMask i
          · rfl
          · exfalso; have := hout i ho; rw [hiA] at this; cases this)
      have hlen : inL.length + add.length ≤ m := by
        have hsub : ∀ v ∈ add ++ inL, v ∈ (List.range N).filter A := fun v hv => by
          rcases List.mem_append.mp hv with ha | hi
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hadd_A v ha).1, (hadd_A v ha).2⟩
          · exact List.mem_filter.mpr ⟨List.mem_range.mpr (hin v hi).1, (hin v hi).2⟩
        have hle := list_nodup_subset_len (nodup_append_disjoint hadd_nd hnd hadd_disj) hsub
        rw [List.length_append] at hle; unfold cardSet at hcard; omega
      have hnoAP := hasAPMask_false_of_free hk hA.1 (sm := inMask ||| listMask add) (fun v hv => by
        rw [hasBit_or, Bool.or_eq_true] at hv
        rcases hv with h1 | h2
        · exact hinBit v h1
        · rw [hasBit_listMask] at h2; exact (hadd_A v (List.elem_iff.mp h2)).2)
      have hBrAny : kids.any (fun q => q.1 == add) = true := by
        split at hbr
        · exact hbr
        · next hneg => exact absurd ⟨⟨beq_iff_eq.mpr hzeroOut, hlen⟩, hnoAP⟩ hneg
      rw [List.any_eq_true] at hBrAny
      rcases hBrAny with ⟨⟨p1, p2⟩, hpmem, hp1⟩
      dsimp only at hp1; rw [beq_iff_eq] at hp1
      have hadd_ne_x : add ≠ [x] := fun heq => by
        have hxA := (hadd_A x (by rw [heq]; exact List.mem_cons_self ..)).2
        rw [hAx] at hxA; cases hxA
      have hkid := checkSatKids_mem hKidsOk hpmem
      rw [hp1, beq_false_of_ne hadd_ne_x] at hkid; simp only [Bool.false_eq_true, ↓reduceIte] at hkid
      have hlt_sz := sizeOf_lt_node_kid (x := x) hpmem
      have hmask' : inMask ||| listMask add = listMask (add ++ inL) := by
        rw [hmask_or, hmask, Nat.or_comm]
      have hlen_eq : inL.length + add.length = (add ++ inL).length := by rw [List.length_append]; omega
      exact checkSatTree_sound hk hA hcard p2 (add ++ inL) (inMask ||| listMask add) (outMask ||| (1 <<< x))
        (nodup_append_disjoint hadd_nd hnd hadd_disj) hmask'
        (fun v hv => by rcases List.mem_append.mp hv with ha | hi; exact hadd_A v ha; exact hin v hi)
        (fun v hv => by
          rw [hasBit_or, hasBit_one_shift, Bool.or_eq_true, beq_iff_eq] at hv
          rcases hv with h1 | rfl; exact hout v h1; exact hAx)
        (by rwa [← hlen_eq])
termination_by sizeOf t
decreasing_by
  all_goals exact hlt_sz

theorem exact_sat_of_certs {k N s : Nat} (hk : 2 ≤ k) (hs : 1 ≤ s) (W : List Nat) (t : SatTree)
    (hw : checkSatWitness k N W = true) (hlen : W.length = s)
    (ht : checkSatTree N (s - 1) ((allAPs k N).map listMask) (allAPEntries k N) 0 0 0 t = true) :
    (∃ A : Nat → Bool, IsMaximalKAPFree k N A ∧ cardSet N A = s) ∧
    (∀ A : Nat → Bool, IsMaximalKAPFree k N A → s ≤ cardSet N A) := by
  obtain ⟨hWmax, hWcard⟩ := satWitness_of_check hk hw
  refine ⟨⟨fun i => W.elem i, hWmax, by rw [hWcard, hlen]⟩, fun A hA => ?_⟩
  by_cases hge : s ≤ cardSet N A
  · exact hge
  · exfalso
    exact checkSatTree_sound hk hA (by omega : cardSet N A ≤ s - 1) t [] 0 0
      List.nodup_nil rfl (fun _ h => nomatch h) (fun _ h => by simp [hasBit] at h) ht

/-! ### Part 3: CROWN THEOREM 6A — Exact `s_3(17) = 5` & `s_3(18..24) = 6` + Phase Jump `5 → 6` -/

theorem sat_k3_n17_exact :
    (∃ A, IsMaximalKAPFree 3 17 A ∧ cardSet 17 A = 5) ∧
    (∀ A, IsMaximalKAPFree 3 17 A → 5 ≤ cardSet 17 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 6, 7, 10, 11] satCert_3_17
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n18_exact :
    (∃ A, IsMaximalKAPFree 3 18 A ∧ cardSet 18 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 18 A → 6 ≤ cardSet 18 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 1, 3, 7, 8, 17] satCert_3_18
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n19_exact :
    (∃ A, IsMaximalKAPFree 3 19 A ∧ cardSet 19 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 19 A → 6 ≤ cardSet 19 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 2, 3, 7, 9, 10] satCert_3_19
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n20_exact :
    (∃ A, IsMaximalKAPFree 3 20 A ∧ cardSet 20 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 20 A → 6 ≤ cardSet 20 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 2, 3, 7, 9, 13] satCert_3_20
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n21_exact :
    (∃ A, IsMaximalKAPFree 3 21 A ∧ cardSet 21 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 21 A → 6 ≤ cardSet 21 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 1, 3, 8, 10, 14] satCert_3_21
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n22_exact :
    (∃ A, IsMaximalKAPFree 3 22 A ∧ cardSet 22 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 22 A → 6 ≤ cardSet 22 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 1, 9, 10, 14, 15] satCert_3_22
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n23_exact :
    (∃ A, IsMaximalKAPFree 3 23 A ∧ cardSet 23 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 23 A → 6 ≤ cardSet 23 A) :=
  exact_sat_of_certs (by decide) (by decide) [1, 2, 10, 11, 15, 16] satCert_3_23
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k3_n24_exact :
    (∃ A, IsMaximalKAPFree 3 24 A ∧ cardSet 24 A = 6) ∧
    (∀ A, IsMaximalKAPFree 3 24 A → 6 ≤ cardSet 24 A) :=
  exact_sat_of_certs (by decide) (by decide) [3, 4, 6, 11, 13, 17] satCert_3_24
    (by decide +kernel) rfl (by decide +kernel)

/-! ### Part 4: CROWN THEOREM 6B — Exact `s_4(15..16) = 7` & `s_4(17..21) = 8` + Phase Jump `7 → 8` -/

theorem sat_k4_n15_exact :
    (∃ A, IsMaximalKAPFree 4 15 A ∧ cardSet 15 A = 7) ∧
    (∀ A, IsMaximalKAPFree 4 15 A → 7 ≤ cardSet 15 A) :=
  exact_sat_of_certs (by decide) (by decide) [2, 4, 6, 7, 9, 10, 12] satCert_4_15
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n16_exact :
    (∃ A, IsMaximalKAPFree 4 16 A ∧ cardSet 16 A = 7) ∧
    (∀ A, IsMaximalKAPFree 4 16 A → 7 ≤ cardSet 16 A) :=
  exact_sat_of_certs (by decide) (by decide) [2, 4, 6, 7, 9, 10, 12] satCert_4_16
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n17_exact :
    (∃ A, IsMaximalKAPFree 4 17 A ∧ cardSet 17 A = 8) ∧
    (∀ A, IsMaximalKAPFree 4 17 A → 8 ≤ cardSet 17 A) :=
  exact_sat_of_certs (by decide) (by decide) [0, 4, 6, 7, 9, 10, 12, 16] satCert_4_17
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n18_exact :
    (∃ A, IsMaximalKAPFree 4 18 A ∧ cardSet 18 A = 8) ∧
    (∀ A, IsMaximalKAPFree 4 18 A → 8 ≤ cardSet 18 A) :=
  exact_sat_of_certs (by decide) (by decide) [1, 2, 3, 6, 7, 10, 11, 12] satCert_4_18
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n19_exact :
    (∃ A, IsMaximalKAPFree 4 19 A ∧ cardSet 19 A = 8) ∧
    (∀ A, IsMaximalKAPFree 4 19 A → 8 ≤ cardSet 19 A) :=
  exact_sat_of_certs (by decide) (by decide) [3, 5, 6, 8, 9, 11, 13, 16] satCert_4_19
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n20_exact :
    (∃ A, IsMaximalKAPFree 4 20 A ∧ cardSet 20 A = 8) ∧
    (∀ A, IsMaximalKAPFree 4 20 A → 8 ≤ cardSet 20 A) :=
  exact_sat_of_certs (by decide) (by decide) [3, 4, 5, 8, 9, 12, 13, 14] satCert_4_20
    (by decide +kernel) rfl (by decide +kernel)

theorem sat_k4_n21_exact :
    (∃ A, IsMaximalKAPFree 4 21 A ∧ cardSet 21 A = 8) ∧
    (∀ A, IsMaximalKAPFree 4 21 A → 8 ≤ cardSet 21 A) :=
  exact_sat_of_certs (by decide) (by decide) [4, 5, 6, 9, 10, 13, 14, 15] satCert_4_21
    (by decide +kernel) rfl (by decide +kernel)

/-- Bundled Pillar 6 Phase-Jump Theorem: `s_3(17) = 5 < 6 = s_3(18)` AND `s_4(16) = 7 < 8 = s_4(17)`. -/
theorem exact_saturation_phase_jumps_master :
    (∃ A, IsMaximalKAPFree 3 17 A ∧ ∀ B, IsMaximalKAPFree 3 18 B → cardSet 17 A < cardSet 18 B) ∧
    (∃ A, IsMaximalKAPFree 4 16 A ∧ ∀ B, IsMaximalKAPFree 4 17 B → cardSet 16 A < cardSet 17 B) := by
  rcases sat_k3_n17_exact.1 with ⟨A3, hA3, hC3⟩
  rcases sat_k4_n16_exact.1 with ⟨A4, hA4, hC4⟩
  refine ⟨⟨A3, hA3, fun B hB => by have := sat_k3_n18_exact.2 B hB; omega⟩,
          ⟨A4, hA4, fun B hB => by have := sat_k4_n17_exact.2 B hB; omega⟩⟩

end RothFrontier.ExactSaturation
