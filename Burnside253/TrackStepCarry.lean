-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerBars

/-! Actual images of all bars on either side of one turn.
Only the adjacent bar is required to have 32 periods. Its unchanged
part protects every bar beyond it, including both blockers. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k p q r d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J J' M : Span} {hn : 1 ≤ n}

private theorem common_take {α : Type} {w v : List α} {l t : ℕ}
    (h : SamePrefix w v l) (le : t ≤ l) : w.take t = v.take t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < t
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
    exact h j (hj.trans_le le)
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

/-- The part of the left bar outside the loss budget is literally unchanged. -/
theorem prefix_near (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (ord : I.start < J.start)
    (big : 32*p ≤ I.width) :
    A.take (I.stop-21*p) = B.take (I.stop-21*p) := by
  have early := old.order (ed.bars sel hn).1 ord
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at ord
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  have bound := (change.old_cost read cx ord early (Nat.add_le_add_left big _)).2
  exact common_take change.same (by omega)

/-- A 32-period bar separates the current bar from the turn. -/
theorem prefix_far (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (middle : Bar (nextRoots T hn) A r M)
    (lt : I.start < M.start) (ord : M.start < J.start) (big : 31*r ≤ M.width) :
    Bar (nextRoots T hn) B p I ∧ Front p 0 A B I I ∧ I.start < J'.start := by
  have joint := old.contacts (j:=21) middle (ed.bars sel hn).1 lt ord (by omega)
  have first := old.order middle lt
  have early := middle.order (ed.bars sel hn).1 ord
  have after := (ed.bars sel hn).2
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,central,hc,_,length⟩ := ready.left_change_plus sel corr
  obtain ⟨large,u,cu,rfl,f⟩ := old
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  rw [st] at ord
  change M.stop < J.start + J.width at early
  rw [st,wd] at early
  have cut := change.oldCut
  have bound : I.stop < l := by
    by_contra! bad
    have side := change.oldSide.bound cx
      (read.restrict (a:=max M.start l) (b:=min M.stop L.length)
        (by omega) (max_le (le_min read.order (by omega)) (le_min (by omega) (by omega))) (by omega)) (by omega) (by omega)
    unfold Span.contact at joint
    rw [st] at joint
    unfold Span.stop at *
    omega
  have newer := change.newCut
  have cp := change.newRead.order
  have copy := f.copy change.same bound (by have := change.newRead.bound;omega)
  have cl : Closed (nextRoots T hn) (X++G++Y) I.start I.stop := by
    intro v b d cv rd le ge
    have := change.oldCut
    have := change.old.bound
    have := change.old.order
    have rev : SamePrefix (X++G++Y) (L++U++R) l := fun i hi => (change.same i hi).symm
    have pre := (rd.restrict (a:=b) (b:=min d l) le_rfl
      (by have := f.order;omega) (by omega)).copy rev (by omega) (by omega)
    have := large.2 cv pre le (by omega)
    omega
  have size := large.1
  have bar : Bar (nextRoots T hn) (X++G++Y) u.p I := ⟨⟨size,cl⟩,u,cu,rfl,copy⟩
  refine ⟨bar,⟨rfl,le_rfl,le_rfl,common_take change.same (by omega),
    common_take change.same (by unfold Span.stop at *;omega)⟩,?_⟩
  have final : I.stop < J'.stop := by unfold Span.stop at *;omega
  rcases lt_trichotomy I.start J'.start with a|a|a
  · exact a
  · rw [(bar.inject after a).1] at final;omega
  · have := after.order bar a;omega

/-- Either the adjacent bar itself is long, or a long intermediate
bar allows a zero budget. Even in the second case the equality
alternative of `Neighbors` holds. -/
theorem passLeft (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (budget : (d = 21*p ∧ 32*p ≤ I.width) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        I.start < M.start ∧ M.start < J.start ∧ 31*r ≤ M.width)) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p d A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  rcases budget with ⟨rfl,big⟩|⟨rfl,r,M,middle,first,second,big⟩
  · obtain ⟨K,bar,same,ord,loss,gain,near⟩ := ed.carry sel old lt big
    have fl := prefix_near ed sel old lt big
    refine ⟨K,bar,⟨same,loss.le,gain.le,fl,?_⟩,ord,near⟩
    rw [←same]
    have le : I.start+10*p ≤ I.stop-21*p := by unfold Span.stop;omega
    simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take (I.start+10*p)) fl
  · obtain ⟨bar,front,ord⟩ := prefix_far ed sel old middle first second big
    exact ⟨I,bar,front,ord,.inl rfl⟩

private theorem mirror_lt (left : Bar (nextRoots T hn) A p I)
    (right : Bar (nextRoots T hn) A q J) (lt : I.start < J.start) :
    (J.reflect A.length).start < (I.reflect A.length).start := by
  have := left.order right lt
  have := right.bound
  simp only [Span.reflect]; omega

/-- Apply the same argument to the reflected word, including reflection
of the intermediate bar when present. -/
theorem passRight (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : J.start < I.start)
    (budget : (d = 21*p ∧ 32*p ≤ I.width) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        J.start < M.start ∧ M.start < I.start ∧ 31*r ≤ M.width)) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Back p d A B I K ∧ J'.start < K.start ∧
      Neighbors T D hn p q I.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have prev := passLeft (d:=d) (ed.mirror sel) sel (old.mirror sel) (mirror_lt before old lt)
  obtain ⟨M,bar,front,ord,near⟩ := prev (by
    rcases budget with h|⟨e,r,P,mid,one,two,big⟩
    · exact .inl h
    · exact .inr ⟨e,r,_,mid.mirror sel,mirror_lt mid old two,mirror_lt before mid one,big⟩)
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have e := bar.order (after.mirror sel) ord
  have bound := bar.bound
  rw [FreeGroup.invRev_length] at bound
  refine ⟨M.reflect B.length,back,?_,?_,near⟩
  · unfold Back
    rw [Span.refl_twice bound]
    exact front
  · rw [Span.end_refl after.bound] at e
    simp only [Span.reflect]; omega

end Burnside253.Paths.Track
