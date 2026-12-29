import Burnside253.ClearFront
import Burnside253.ClearTerminalRev
-- SPDX-License-Identifier: GPL-3.0-only

/-! Both terminal inequalities for actual readings, with no
assumption about the state of the product or the active list. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z F G : Wd m}

theorem CyclicMark.leftOK (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G) :
    ∀ y, (nextRoots T one).family.current y → ∀ b, b ≤ F.length+10*W.length →
      Reads Z y F.length b → endOK i W.length P.length a.length (b-F.length) := by
  intro y cy b up rd inside
  have ord := rd.order
  constructor
  · by_contra! bad
    obtain ⟨z,cz,_,rev⟩ := Track.reverse_read cy rd
    have revword : invRev Z = invRev G++ten (invRev W)++invRev F := by
      simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
    have size : Z.length = F.length+10*W.length+G.length := by
      rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have len := h.length_eq
    have pos := ((nextRoots T one).primitive _ h.root).length_pos
    have wide := h.start
    have spec := (back_spec (w:=P.length) h.phase (by omega) (by omega)).2.1
    apply h.rev.front (S41.primitive_invRev hw) revword
      (t:=8+delta i W.length P.length) rfl _ cz
    · simp only [FreeGroup.invRev_length]
      exact rev.restrict (by omega) (by omega) (by omega)
    · simp only [FreeGroup.invRev_length]
      omega
  · by_contra! bad
    apply h.front hw eq (t:=0) (s:=F.length+i) (by simp) (by omega) cy
    exact rd.restrict (by omega) (by omega) (by omega)

theorem CyclicMark.rightOK (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G) :
    ∀ y, (nextRoots T one).family.current y → ∀ b, F.length ≤ b →
      Reads Z y b (F.length+10*W.length) →
        endOK (back i W.length P.length) W.length P.length a.length (F.length+10*W.length-b) := by
  intro y cy b lo rd
  obtain ⟨z,cz,_,rev⟩ := Track.reverse_read cy rd
  have revword : invRev Z = invRev G++ten (invRev W)++invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have size : Z.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have test := h.rev.leftOK (S41.primitive_invRev hw) revword z cz (Z.length-b)
  simp only [FreeGroup.invRev_length] at test
  rw [show Z.length-(F.length+10*W.length) = G.length by omega] at rev
  have test' := test (by omega) rev
  rwa [show Z.length-b-G.length = F.length+10*W.length-b by omega] at test'

end Burnside253.Paths.Hub

