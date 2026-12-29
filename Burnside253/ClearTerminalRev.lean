import Burnside253.ClearTerminal
import Burnside253.ClearMark
-- SPDX-License-Identifier: GPL-3.0-only

/-! Reversal of a cyclic mark in the actual phase of the inverse word. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q : Wd m}

theorem NewFree.rev_prim (hw : NewFree T W) : Primitive (invRev W) :=
  S41.primitive_invRev hw.1

private theorem back_word (ph : i < W.length) (eq : W.rotate i = P++Q) :
    (invRev W).rotate (back i W.length P.length) = invRev P ++ invRev Q := by
  have rev : (invRev W).rotate (W.length-i) = invRev (W.rotate i) := by
    rw [List.rotate_eq_drop_append_take ph.le,FreeGroup.invRev_append]
    have split : invRev W = invRev (W.drop i) ++ invRev (W.take i) := by
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have size : W.length-i = (invRev (W.drop i)).length := by
      rw [FreeGroup.invRev_length,List.length_drop]
    rw [split,size,List.rotate_append_length_eq]
  have turn : (invRev W).rotate (W.length-i+Q.length) = invRev P ++ invRev Q := by
    rw [←List.rotate_rotate,rev,eq,FreeGroup.invRev_append,
      ←FreeGroup.invRev_length (L₁:=Q),List.rotate_append_length_eq]
  have len := congrArg List.length eq
  rw [List.length_rotate,List.length_append] at len
  by_cases early : i+P.length ≤ W.length
  · have d : delta i W.length P.length = 1 := ite_eq_left early
    rw [show W.length-i+Q.length = (invRev W).length+back i W.length P.length by
      rw [FreeGroup.invRev_length,back,d];omega,←List.rotate_rotate,List.rotate_length] at turn
    exact turn
  have d : delta i W.length P.length = 0 := ite_eq_right early
  rwa [show W.length-i+Q.length = back i W.length P.length by rw [back,d];omega] at turn

theorem CyclicMark.rev (h : CyclicMark T one W a P Q i) :
    CyclicMark T one (invRev W) (invRev a) (invRev P) (invRev Q)
      (back i W.length P.length) := by
  have len := congrArg List.length h.word
  rw [List.length_rotate,List.length_append] at len
  have start := h.start
  have pos := h.root.prim.length_pos
  refine ⟨h.root.inverse le_rfl,?_,back_word h.phase h.word,fracPower_invRev h.power,?_,?_,?_,?_⟩
  · rw [FreeGroup.invRev_length]
    exact (back_spec h.phase (by omega) (by omega)).1
  · rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]
  · rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
    exact h.stop
  · intro x R eq fr
    have cut := congrArg invRev eq
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_cons,S71d.invRev_singleton] at cut
    have p := fracPower_invRev fr
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
      S71d.invRev_singleton,List.singleton_append] at p
    exact h.left _ _ cut p
  intro R x eq fr
  have cut := congrArg invRev eq
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,S71d.invRev_singleton,
    List.singleton_append] at cut
  have p := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_cons,FreeGroup.invRev_invRev,
    S71d.invRev_singleton] at p
  exact h.right _ _ cut p

end Burnside253.Paths.Hub

