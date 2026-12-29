-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube
import Burnside253.Anchor

/-! The suffix to the right of the last tracked bar. A separator in
the output protects the suffix in the input. Use the new triangle side
of a forward turn, so there is no width condition for an inverse turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {P Q b A B : Wd m} {I J : Span}

namespace Square.Side

/-- The separator is in the output. It cannot fit inside the new
triangle side, hence its first letter lies in the common prefix. -/
theorem output_prefix (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k)
    (e : B = P++ten b++Q) (hb : Selection.Root T k b)
    (endp : (P++ten b).length ≤ J.start) :
    A.take P.length = P ∧ P.length < I.start := by
  obtain ⟨L,W,R,a,S,X,G,Y,w,f,_,rfl,rfl,st,st',_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_,lo,_⟩ := w.left_change_plus sel f
  have safe : P.length < l := by
    obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
    rw [← e] at h
    rw [List.length_append,st'] at endp
    by_contra! cut
    have cur : (nextRoots T w.pos).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
    have impossible := ch.newSide.bound cur h cut (endp.trans lo)
    rw [ten,length_flatten_replicate] at impossible
    exact (lt_irrefl _) impossible
  refine ⟨?_,by rw [st];exact safe.trans_le ch.oldCut⟩
  apply List.ext_getElem?
  intro j
  by_cases hj : j < P.length
  · rw [List.getElem?_take_of_lt hj,ch.same _ (hj.trans safe),e,List.append_assoc,
      List.getElem?_append_left hj]
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by omega)]

end Square.Side

namespace Track
variable {N i : ℕ} {p : ℕ → ℕ} {hn : 1 ≤ n} {O Z : Config m}
    {s : Finset ℕ}

/-- When all performed turns are to the left, the suffix and the
last ten periods of the bar agree in reversed coordinates. -/
theorem Reach.suffix11 (h : Reach T D hn N p O s Z) (hi : On N i)
    (before : ∀ j ∈ s, j < i) :
    O.w.length - (O.s i).stop = Z.w.length - (Z.s i).stop ∧
      (invRev O.w).take (O.w.length - (O.s i).stop + 10*p i) =
      (invRev Z.w).take (Z.w.length - (Z.s i).stop + 10*p i) := by
  induction h with
  | base _ => exact ⟨rfl,rfl⟩
  | @turn t C E j past _ fresh _ step ih =>
    have lt := before j (Finset.mem_insert_self _ _)
    obtain ⟨same,keep⟩ := ih (fun q hq => before q (Finset.mem_insert_of_mem hq))
    have edge := step.right i hi lt
    have copy := Front.take11 edge (past.valid.rightRoom hi fresh lt)
    exact ⟨same.trans (Front.same edge),keep.trans copy⟩

/-- Transport a known final segment back past turns on the left. -/
theorem Reach.recover_tail (h : Reach T D hn N p O s Z) (hi : On N i)
    (before : ∀ j ∈ s, j < i)
    (copy : (invRev Z.w).take (invRev Q).length = invRev Q)
    (room : (invRev Q).length < Z.w.length - (Z.s i).stop) :
    ∃ V, O.w = V++Q ∧ (O.s i).stop < V.length := by
  obtain ⟨pos,keep⟩ := h.suffix11 hi before
  have eq := congrArg (List.take (invRev Q).length) keep
  simp only [List.take_take,pos,Nat.min_eq_left
    (show (invRev Q).length ≤ Z.w.length - (Z.s i).stop + 10*p i by omega),copy] at eq
  obtain ⟨W,e⟩ := (show invRev Q <+: invRev O.w from
    ⟨(invRev O.w).drop (invRev Q).length,by
      have split := List.take_append_drop (invRev Q).length (invRev O.w)
      rw [eq] at split
      exact split⟩)
  have out : O.w = invRev W ++ Q := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using
      congrArg invRev e.symm
  refine ⟨_,out,?_⟩
  rw [FreeGroup.invRev_length] at room
  rw [out,List.length_append] at pos
  omega

/-- Put the rightmost possible switch last. Only the new side of
this switch is needed, regardless of the width of its image. -/
theorem Reach.view_right (h : Reach T D hn N p O s Z)
    (rules : Rules T D hn N p) (hi : On N i) (last : ∀ j ∈ s, j ≤ i)
    (e : Z.w = P++ten b++Q) (hb : Selection.Root T k b)
    (bound : (Z.s i).stop ≤ P.length) :
    ∃ V, O.w = V++Q ∧ (O.s i).stop < V.length := by
  have eq : invRev Z.w = invRev Q ++ ten (invRev b) ++ invRev P := by
    simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have room : (invRev Q++ten (invRev b)).length ≤ Z.w.length - (Z.s i).stop := by
    simp only [e,List.length_append,FreeGroup.invRev_length,ten,length_flatten_replicate]
    omega
  by_cases bit : i ∈ s
  · obtain ⟨C,prev,step⟩ := h.pop rules bit
    obtain ⟨copy,lt⟩ := (step.side.mirror rules.selected).output_prefix rules.selected
      eq (hb.inverse le_rfl) room
    refine prev.recover_tail hi ?_ copy lt
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (last j mem) ne
  · refine h.recover_tail hi ?_ ?_ ?_
    · intro j hj
      exact lt_of_le_of_ne (last j hj) (by rintro rfl;contradiction)
    · rw [eq,List.append_assoc,List.take_left]
    · rw [List.length_append,ten_size] at room
      have := hb.prim.length_pos
      omega

namespace Cube
variable (g : Cube T D hn N p O) {x : Descending.State}

theorem view_right (last : On N N) (e : (g.v x).w = P++ten b++Q)
    (hb : Selection.Root T k b) (bound : ((g.v x).s N).stop ≤ P.length) :
    ∃ V, O.w = V++Q ∧ (O.s N).stop < V.length :=
  (g.reach x).view_right g.rules last (fun _ mem => (mem_active.mp mem).1.2) e hb bound

end Cube
end Track
end Burnside253.Paths
