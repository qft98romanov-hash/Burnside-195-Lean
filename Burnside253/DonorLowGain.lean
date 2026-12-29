-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowFull
import Burnside253.NextOneRange
import Burnside253.CornerBars
import Burnside253.TrackReach

/-! The previous contact is already part of the old width. When
adding a neighbouring change, subtract this contact before
charging the new one. For a repeated single phase, one end
therefore costs less than the step of the phase plus 11 periods. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k p q r j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I I' J J' K : Span}


theorem Side.gain_minus_left (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (same : I.start = I'.start)
    (big : 31*p ≤ I.width) :
    I'.width + I.contact J < I.width + 10*p + I'.contact J' := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,_,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,_,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  obtain ⟨f,run,_,start,keep,_,_,unchanged⟩ := one_end_aux (r:=10) (by decide)
    change read cx lt early (by unfold Span.stop;omega)
  obtain ⟨wide,u,_,pu,sight⟩ := now
  have pos := x.pos
  have same_line := eq_of_one (run.common sight.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl same.ge (by omega) (by unfold Span.stop;omega)) pu.symm (by omega)
  subst u
  have stop := (run.coincide sight (by omega) (by unfold Span.stop;omega)).2
  have cut := change.oldCut
  by_cases short : I.stop < l
  · have := unchanged short
    unfold Span.contact
    unfold Span.stop at stop this short ⊢
    omega
  have mid := change.newCut
  have side := change.newSide.bound cx
    (run.restrict (a:=l) (b:=min f c) (by omega) (by omega) (by omega))
    le_rfl (min_le_right ..)
  unfold Span.contact
  unfold Span.stop at stop short ⊢
  omega

/-- The same estimate for a turn of the left neighbour. -/
theorem Side.gain_minus_right (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (same : A.length-I.stop = B.length-I'.stop)
    (big : 31*p ≤ I.width) :
    I'.width + J.contact I < I.width + 10*p + J'.contact I' := by
  have lt' : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := (ed.bars sel hn).1.order old lt
    have := old.bound
    unfold Span.reflect
    simp only
    omega
  have e := (ed.mirror sel).gain_minus_left sel (old.mirror sel) (now.mirror sel) lt' same big
  have ob := old.bound
  have oj := (ed.bars sel hn).1.bound
  have := (ed.bars sel hn).2.bound
  have := now.bound
  rw [Span.width_reflect,Span.width_reflect,Span.contact,Span.end_refl ob,Span.contact,Span.end_refl now.bound] at e
  simp only [Span.reflect] at e
  unfold Span.contact
  unfold Span.stop at *
  omega

end Burnside253.Paths.Square

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) hn N p O}
    {F G W : Wd m}

private theorem Ordered.gain_contact (ord : Ordered (nextRoots T hn) N p Y)
    (on : On N i) (after : On N j) (lt : i < j) (same : p i = p j) :
    (Y.s i).contact (Y.s j) < p j := by
  have early := ord.lt _ _ on after lt
  have left := ord.bar _ on
  have right := ord.bar _ after
  have late := left.order right early
  obtain ⟨_,x,_,px,rx⟩ := left
  obtain ⟨_,y,_,py,ry⟩ := right
  have pos := y.pos
  by_contra! bad
  unfold Span.contact at bad
  have same' : x = y :=
    eq_of_one (rx.common ry.toReads (l:=(Y.s j).start) (r:=(Y.s i).stop)
      early.le le_rfl le_rfl late.le) (by omega) (by omega)
  exact (rx.distinct ry early late (by omega)) same'


open Cube (patch)

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1) (l : Cube T (withRoots T) hn K v Y)
include ss l

theorem right_gain (lo : t ≤ j) (hi : j < u) (a : Bool) :
    l.w (patch j false false a) j < W.length + 11*v j := by
  obtain ⟨st,_,pr⟩ := ss.move j lo hi
  have on := ((ss.range j) ⟨lo,hi.le⟩).1
  have nxt := ((ss.range (j+1)) ⟨by omega,hi⟩).1
  have b := l.pin_start.bar _ on
  have pos := b.pos
  cases a
  · rw [Cube.base_patch,Cube.w,l.start]
    have := l.pin_start.gain_contact on nxt (by omega) pr.symm
    unfold Span.contact Span.stop at this
    omega
  have step := l.pin_step nxt
  have equal : patch j false false true = patch (j+1) false true false := by
    funext x
    unfold patch
    split_ifs <;> first | rfl | omega
  rw [equal,Cube.w]
  have now := (l.valid (patch (j+1) false true false)).toOrdered
  have small := now.gain_contact on nxt (by omega) pr.symm
  have old := (l.valid zero).low j on
  simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero,l.start] at old
  have key := step.side.gain_minus_left l.rules.selected b (now.bar j on)
    (l.pin_start.lt _ _ on nxt (by omega)) (step.left _ on (by omega)).same (by omega)
  unfold Span.contact Span.stop at key small
  omega

theorem left_gain (lo : t < j) (hi : j ≤ u) (a : Bool) :
    l.w (patch j a false false) j < W.length + 11*v j := by
  obtain ⟨st,wd,pr⟩ := ss.move (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at st wd pr
  have on := ((ss.range j) ⟨lo.le,hi⟩).1
  have prev := ((ss.range (j-1)) ⟨by omega,by omega⟩).1
  have b := l.pin_start.bar _ on
  have pos := b.pos
  cases a
  · rw [Cube.base_patch,Cube.w,l.start]
    have := l.pin_start.gain_contact prev on (by omega) pr.symm
    unfold Span.contact Span.stop at this
    omega
  have step := l.pin_step prev
  have equal : patch j true false false = patch (j-1) false true false := by
    funext x
    unfold patch
    split_ifs <;> first | rfl | omega
  rw [equal,Cube.w]
  have now := (l.valid (patch (j-1) false true false)).toOrdered
  have small := now.gain_contact prev on (by omega) pr.symm
  have old := (l.valid zero).low j on
  simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero,l.start] at old
  have key := step.side.gain_minus_right l.rules.selected b (now.bar j on)
    (l.pin_start.lt _ _ prev on (by omega)) (Front.same (step.right _ on (by omega))) (by omega)
  unfold Span.contact Span.stop at key small
  omega

end StrictShift
end Burnside253.Paths.Track
