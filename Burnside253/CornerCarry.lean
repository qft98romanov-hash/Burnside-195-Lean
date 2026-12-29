-- SPDX-License-Identifier: GPL-3.0-only
-- Strengthening of TrackStepCarry via the measured contacts.
import Burnside253.CornerStep

namespace Burnside253.Paths.Track.Corner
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

/-- Keep a clean interval of ten periods before the old cut.
The ordinary numerical bound gives it on a turned site. On an
unturned site the certificate at the two clean endpoints supplies it. -/
private theorem kept {S : Roots (Fin m × Bool)} {x y z : Line (Fin m × Bool)}
    {a b l c d : ℕ} (h : LeftChange S.family A B y z a b l c d)
    (g : Run A x I.start I.stop) (hx : S.family.current x)
    (before : I.start < a) (after : I.stop < b)
    (room : 21*x.p+(I.stop-a) ≤ I.width ∨ Marked S A x.p I 30) :
    20*x.p+(I.stop-a) ≤ I.width ∧
      ∃ u, I.start ≤ u ∧ u+10*x.p < min I.stop l ∧ x.clean u := by
  have pos := x.pos
  have sum : I.stop = I.start+I.width := rfl
  have cut := h.oldCut
  rcases room with room|mark
  · refine ⟨by omega,?_⟩
    obtain ⟨u,s,v,clean⟩ := x.exists_clean_at I.start
    refine ⟨u,s,?_,clean⟩
    by_cases early : I.stop < l
    · omega
    have side := h.oldSide.bound hx
      (g.restrict (a:=max I.start l) (b:=min I.stop a) (by omega) (by omega) (by omega))
      (by omega) (by omega)
    omega
  obtain ⟨v,_,pv,rv,u,lo,hi,clean⟩ := mark
  have eq := eq_of_one (g.common rv.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl le_rfl (by omega) (by omega)) pv.symm (by omega)
  subst v
  have base : u+20*x.p < a := by
    by_cases inter : a ≤ I.stop
    · have mt := g.common h.old.toReads (l:=a) (r:=I.stop) before.le le_rfl le_rfl after.le
      have ck := (x.clean_mul u 30).mpr clean
      have := mt.clean_right hx h.oldCurrent (g.distinct h.old before after inter) (by omega) ck
      omega
    omega
  refine ⟨by omega,u,lo,?_,clean⟩
  by_cases early : I.stop < l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a:=max I.start l) (b:=min I.stop a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem adjacent (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (room : 21*p+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) A p I 30) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p (21*p) A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  have early := old.order (ed.bars sel hn).1 lt
  have touch := (old.contact (ed.bars sel hn).1 lt).1
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  unfold Span.contact at room touch
  rw [st] at lt room touch
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨paid,u,lo,hi,clean⟩ := kept change read cx lt early room
  have exactRoom : I.start+20*x.p+(I.stop-L.length) ≤ I.stop := by
    unfold Span.stop at *;omega
  obtain ⟨f,carried,stay,loss,gain,boundF,part⟩ := change.precise_carry read cx exactRoom
  let K : Span := ⟨I.start,f-I.start⟩
  have stop : K.stop = f := by simp only [K,Span.stop];omega
  have bar : Bar (nextRoots T hn) (X++G++Y) x.p K := by
    refine Bar.of_clean cx rfl ?_ lo ?_ clean
    · rw [stop];exact carried
    · rw [stop];omega
  have order : K.start < J'.start := by
    rw [st']
    by_contra! bad
    have := bar.protected change.newCurrent run.toReads bad (by omega)
    omega
  have bound := (change.precise_cut read cx exactRoom).2
  have keep := common_take change.same (by omega : I.stop-21*x.p ≤ l)
  unfold Span.stop at loss gain touch
  refine ⟨K,bar,⟨rfl,by dsimp only [K];omega,by dsimp only [K];omega,keep,?_⟩,order,?_⟩
  · exact common_take change.same (by omega)
  refine .inr ⟨L,U,R,a,S,X,G,Y,x,I.start,I.stop,f,ready,corr,rfl,cx,rfl,read,lt,early,
    .inr exactRoom,carried,.inl ⟨?_,?_⟩⟩
  · unfold Span.stop;omega
  · dsimp only [K];omega

theorem prefix_far (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (middle : Bar (nextRoots T hn) A r M)
    (lt : I.start < M.start) (ord : M.start < J.start)
    (room : 21*r+M.contact J ≤ M.width ∨ Marked (nextRoots T hn) A r M 30) :
    Bar (nextRoots T hn) B p I ∧ Front p 0 A B I I := by
  have first := old.order middle lt
  have last := middle.order (ed.bars sel hn).1 ord
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change sel corr
  obtain ⟨large,u,cu,rfl,f⟩ := old
  obtain ⟨_,x,cx,rfl,read⟩ := middle
  unfold Span.contact at room
  change M.stop < J.start+J.width at last
  rw [st,wd] at last
  rw [st] at room ord
  obtain ⟨_,v,lo,hi,clean⟩ := kept change read cx ord last room
  have bound : I.stop < l := by
    by_cases inter : M.start ≤ I.stop
    · have mt := read.common f.toReads (l:=M.start) (r:=I.stop) le_rfl lt.le first.le le_rfl
      have := mt.clean_left cx cu (f.distinct read lt first inter).symm lo clean
      omega
    omega
  have := change.newRead.bound
  have := change.newRead.order
  have := change.newCut
  have copy := f.copy change.same bound (by omega)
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
  exact ⟨⟨⟨size,cl⟩,u,cu,rfl,copy⟩,rfl,le_rfl,le_rfl,common_take change.same (by omega),
    common_take change.same (by unfold Span.stop at *;omega)⟩

/-- Either the adjacent bar itself is long, or a long intermediate
bar allows a zero budget. Even in the second case the equality
alternative of `Neighbors` holds. -/
theorem passLeft (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (budget : (d = 21*p ∧ (21*p+I.contact J ≤ I.width ∨ Marked (nextRoots T hn) A p I 30)) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        I.start < M.start ∧ M.start < J.start ∧ (21*r+M.contact J ≤ M.width ∨ Marked (nextRoots T hn) A r M 30))) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Front p d A B I K ∧ K.start < J'.start ∧
      Neighbors T D hn p q I.width K.width := by
  rcases budget with ⟨rfl,room⟩|⟨rfl,r,M,middle,first,second,room⟩
  · exact adjacent ed sel old lt room
  · obtain ⟨bar,front⟩ := prefix_far ed sel old middle first second room
    obtain ⟨K,_,near,ord,_⟩ := adjacent ed sel middle second room
    have same := near.same
    exact ⟨I,bar,front,first.trans (same ▸ ord),.inl rfl⟩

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
    (budget : (d = 21*p ∧ (21*p+J.contact I ≤ I.width ∨ Marked (nextRoots T hn) A p I 30)) ∨
      (d = 0 ∧ ∃ r M, Bar (nextRoots T hn) A r M ∧
        J.start < M.start ∧ M.start < I.start ∧ (21*r+J.contact M ≤ M.width ∨ Marked (nextRoots T hn) A r M 30))) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ Back p d A B I K ∧ J'.start < K.start ∧
      Neighbors T D hn p q I.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have prev := passLeft (d:=d) (ed.mirror sel) sel (old.mirror sel) (mirror_lt before old lt)
  obtain ⟨M,bar,front,ord,near⟩ := prev (by
    rcases budget with ⟨e,room⟩|⟨e,r,P,mid,one,two,room⟩
    · refine .inl ⟨e,?_⟩
      rw [Span.reflect_contact before.bound old.bound]
      exact room.imp id (fun c => c.mirror (by decide) (old.mirror sel))
    · refine .inr ⟨e,r,_,mid.mirror sel,mirror_lt mid old two,mirror_lt before mid one,?_⟩
      rw [Span.reflect_contact before.bound mid.bound]
      exact room.imp id (fun c => c.mirror (by decide) (mid.mirror sel)))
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

end Burnside253.Paths.Track.Corner
