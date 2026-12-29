-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeepGates

/-! Undo the remaining left turns. Their last source fixes the suffix
coordinate. Every site to the right of the kept interval returns to its
original position and width in that coordinate. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

namespace Reach

theorem clear_old (h : Reach T D hn N p O S Z) :
    Ordered (nextRoots T hn) N p O := by
  induction h with
  | base init => exact init.toOrdered
  | turn _ _ _ _ _ ih => exact ih

theorem clear_left (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (pos : 0 < c) (bound : c ≤ Z.w.length)
    (left : ∀ i ∈ S, ∃ a, ClearGate (nextRoots T hn) Z.w a c ∧ (Z.s i).stop ≤ a) :
    ∃ s, 0 < s ∧ s ≤ O.w.length ∧ O.w.length-s = Z.w.length-c ∧
      (∀ i ∈ S, (O.s i).stop < s) ∧
      SamePrefix (invRev Z.w) (invRev O.w) (Z.w.length-c+1) ∧
      (S = ∅ → O = Z ∧ s = c) := by
  by_cases ne : S.Nonempty
  · let i := S.max' ne
    have hi : i ∈ S := S.max'_mem ne
    have oi := h.on _ hi
    obtain ⟨a,gate,early⟩ := left _ hi
    obtain ⟨Y,past,ed⟩ := h.pop rules hi
    obtain ⟨same,cut⟩ := (ed.side.mirror rules.selected).clear_gate rules.selected gate.mirror
      (show Z.w.length-a ≤ Z.w.length-(Z.s i).stop by omega)
    change Z.w.length-c < Y.w.length-(Y.s i).stop at cut
    obtain ⟨fix,copy⟩ := past.suffix11 oi (fun z hz => lt_of_le_of_ne
      (S.le_max' z (Finset.mem_of_mem_erase hz)) (Finset.mem_erase.mp hz).1)
    let s := O.w.length-(Z.w.length-c)
    have si : (O.s i).stop < s := by unfold s;omega
    have bd : s ≤ O.w.length := Nat.sub_le _ _
    have old := h.clear_old
    refine ⟨s,by omega,bd,by unfold s;omega,?_,?_,?_⟩
    · intro j hj
      rcases (show j ≤ i from S.le_max' j hj).eq_or_lt with rfl|lt
      · exact si
      exact ((old.bar j (h.on j hj)).order (old.bar i oi)
        (old.lt j i (h.on j hj) oi lt)).trans si
    · intro u hu
      have l : u < Y.w.length-(Y.s i).stop+10*p i := by omega
      have r : u < O.w.length-(O.s i).stop+10*p i := by omega
      rw [same _ hu,← List.getElem?_take_of_lt l,←copy,List.getElem?_take_of_lt r]
    · intro nil
      exact False.elim (ne.ne_empty nil)
  · have nil := Finset.not_nonempty_iff_eq_empty.mp ne
    subst S
    have eq : O = Z := by
      generalize e : (∅ : Finset ℕ) = s at h
      cases h with
      | base _ => rfl
      | @turn t _ _ i _ _ _ _ _ =>
        have : i ∈ (∅ : Finset ℕ) := e.symm ▸ Finset.mem_insert_self i t
        simp at this
    subst Z
    exact ⟨c,pos,bound,rfl,by simp,fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem clear_site (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (old : Ordered (nextRoots T hn) N p O) (hi : On N i) (later : ∀ r ∈ S, r < i)
    (same : SamePrefix (invRev Z.w) (invRev O.w) (Z.w.length-c+1))
    (bd : Z.w.length-c < O.w.length) (after : c ≤ (Z.s i).start) :
    ((O.s i).reflect O.w.length) = ((Z.s i).reflect Z.w.length) := by
  have bar := h.valid.bar _ hi
  have copy : Bar (nextRoots T hn) (invRev O.w) (p i) ((Z.s i).reflect Z.w.length) := by
    exact transport_bar (bar.mirror rules.selected) same (by rw [Span.end_refl bar.bound];omega)
      (by rw [FreeGroup.invRev_length];omega)
  exact (((old.bar _ hi).mirror rules.selected).inject copy (h.suffix11 hi later).1).1

private theorem revtake (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

theorem clear_drop (A B : Wd m) (hc : 0 < c) (hs : 0 < s)
    (bc : c ≤ A.length) (bs : s ≤ B.length) (eq : B.length-s = A.length-c)
    (copy : SamePrefix (invRev A) (invRev B) (A.length-c+1)) :
    A.drop (c-1) = B.drop (s-1) := by
  have e : (invRev A).take (A.length-(c-1)) = (invRev B).take (B.length-(s-1)) := by
    rw [show B.length-(s-1)=A.length-(c-1) by omega]
    apply List.ext_getElem?
    intro i
    by_cases small : i < A.length-(c-1)
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,copy i (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  rw [revtake,revtake] at e
  simpa only [FreeGroup.invRev_invRev] using congrArg invRev e

end Reach
end Burnside253.Paths.Track
