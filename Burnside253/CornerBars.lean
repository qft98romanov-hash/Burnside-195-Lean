-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerOverlap
import Burnside253.Track

/-! Bounds in terms of actual neighbouring intersections. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Bar.contact (old : Bar F A p I) (next : Bar F A q J)
    (lt : I.start < J.start) : I.contact J < 11*p ∧ I.contact J < 11*q := by
  have early := old.order next lt
  obtain ⟨_,x,cx,rfl,rx⟩ := old
  obtain ⟨_,y,cy,rfl,ry⟩ := next
  have := rx.ordered_overlap ry cx cy lt early
  have := x.pos
  have := y.pos
  unfold Span.contact
  omega

/-- For widths at least (j+10)p the joint budget for the two contacts
is strictly below 21p plus the excess over (j+10)p. -/
theorem Bar.contacts (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start)
    (wide : j*p+10*p ≤ J.width) :
    j*p + I.contact J + J.contact K < J.width+11*p := by
  have lu := (left.contact middle lt).2
  have rv := (middle.contact right gt).1
  by_cases lo : J.start ≤ I.stop
  swap
  · have : I.contact J = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  by_cases ro : K.start ≤ J.stop
  swap
  · have : J.contact K = 0 := Nat.sub_eq_zero_of_le (by omega)
    omega
  have lstop := left.order middle lt
  have rstop := middle.order right gt
  obtain ⟨_,y,cy,rfl,ry⟩ := left
  obtain ⟨_,x,cx,rfl,rx⟩ := middle
  obtain ⟨_,z,cz,rfl,rz⟩ := right
  have h : Match x y J.start (I.contact J) :=
    rx.common ry.toReads le_rfl lt.le lstop.le le_rfl
  have g : Match x z K.start (J.contact K) :=
    rx.common rz.toReads gt.le le_rfl le_rfl rstop.le
  have w : J.start+j*x.p+10*x.p ≤ K.start+J.contact K := by
    rw [Span.contact,Nat.add_sub_of_le ro,Span.stop]
    omega
  have bound := two_ends cx cy cz (ry.distinct rx lt lstop lo).symm
    (rx.distinct rz gt rstop ro) h g w
  unfold Span.contact Span.stop at ro bound ⊢
  omega

/-- Two charges of 10p plus the corresponding final contacts, added
to an initial width at most (j−31)p, cannot reach (j+10)p. -/
theorem Bar.both_room (left : Bar F A q I) (middle : Bar F A p J) (right : Bar F A r K)
    (lt : I.start < J.start) (gt : J.start < K.start)
    (upper : J.width + 11*p ≤ j*p + I.contact J + J.contact K) :
    J.width < j*p+10*p :=
  Nat.lt_of_not_ge fun wide => upper.not_gt (left.contacts middle right lt gt wide)

/-- On turning the right bar, only its actual new intersection with
the left bar can be charged in addition to the short triangle side. -/
theorem Side.gain_left_paid (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width ∨ 20*p+I.contact J ≤ I.width) :
    I'.width < I.width + 10*p + I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at big
  rw [st] at lt big
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_paid
    change read cx lt early (by unfold Span.stop at big ⊢;omega)
  obtain ⟨wide,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.stop at stop this
    omega
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  unfold Span.stop at stop short ⊢
  omega

theorem Side.gain_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) :
    I'.width < I.width + 10*p + I'.contact J' :=
  ed.gain_left_paid sel old now lt same (.inl big)

/-- The same estimate for a turn of the left neighbour. -/
theorem Side.gain_right_paid (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width ∨ 20*p+J.contact I ≤ I.width) :
    I'.width < I.width + 10*p + J'.contact I' := by
  have lt' : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := (ed.bars sel hn).1.order old lt
    have := old.bound
    unfold Span.reflect
    simp only
    omega
  have len : (I.reflect A.length).contact (J.reflect A.length) = J.contact I := by
    have := (ed.bars sel hn).1.bound
    have := old.bound
    simp only [Span.reflect, Span.contact, Span.stop] at *
    omega
  have e := (ed.mirror sel).gain_left_paid sel (old.mirror sel) (now.mirror sel) lt' same
    (by rw [len, Span.width_reflect];exact big)
  have := (ed.bars sel hn).2.bound
  have := now.bound
  rw [Span.width_reflect,Span.width_reflect,Span.contact,Span.end_refl now.bound] at e
  simp only [Span.reflect] at e
  unfold Span.contact
  unfold Span.stop at *
  omega

theorem Side.gain_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width) :
    I'.width < I.width + 10*p + J'.contact I' :=
  ed.gain_right_paid sel old now lt same (.inl big)

end Burnside253.Paths.Square
