-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SharpWitness
import Burnside253.LyndonCarry
import Burnside253.CornerCarry


set_option linter.unusedSectionVars false


/-! For a fixed left endpoint compare the shorter of the two readings
with both versions of the right neighbour. The overlap in either
comparison is strictly shorter than two periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Wd m} {I I' J J' Z : Span}

theorem cross_two (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p)) :
    min I.stop I'.stop < J.start + 2*p ∧ min I.stop I'.stop < J'.start + 2*p := by
  have early := old.order (ed.bars sel hn).1 lt
  have later := now.order (ed.bars sel hn).2 lt'
  obtain ⟨before,x,cx,rfl,rx⟩ := old
  obtain ⟨after,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  let w := min I.stop I'.stop
  have shared : SamePrefix A B w := by
    intro t h
    by_cases low : t < I.start
    · exact full t (by omega)
    rw [rx.at_pos t (by omega) (by unfold w at h;omega),
      ry.at_pos t (by omega) (by unfold w at h;omega)]
  have read := rx.restrict (a:=I.start) (b:=w) le_rfl
    (by unfold w Span.stop;omega) (min_le_left ..)
  have read' := ry.restrict (a:=I'.start) (b:=w) le_rfl
    (by unfold w Span.stop;omega) (min_le_right ..)
  obtain ⟨L,U,R,a,S,X,G,Y,h,corr,_,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨⟨F,H,cF,eF⟩,⟨P,Q,cP,eP⟩⟩ := witness_pair h sel corr
  have cb : X++G++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  change I.stop < J.start+J.width at early
  change I'.stop < J'.start+J'.width at later
  rw [st,wd] at early
  rw [st',wd'] at later
  rw [st] at lt
  rw [st'] at lt'
  rw [st,st']
  constructor
  · by_contra! bad
    exact prefix_collision mix cb cP eP cx (fun t u => (shared t u).symm)
      read lt.le bad (by omega)
  · by_contra! bad
    exact prefix_collision mix h.can cF eF cx shared read' lt'.le bad (by omega)

/-- A strict gain implies a short overlap on the input side with every
thirty-period right guard. -/
theorem cross_before (mix : PairMix T) (ed : Square.Side T D q A B J J')
    (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (now : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start)
    (same : I.start = I'.start) (full : SamePrefix A B (I.start+p))
    (gain : I.width < I'.width)
    (guard : Bar (nextRoots T hn) A r Z) (next : I.start < Z.start)
    (marked : Marked (nextRoots T hn) A r Z 30) : I.contact Z < 2*p := by
  rcases lt_or_ge Z.start J.start with before|after
  · have copy := (Corner.prefix_far ed sel old guard next before (.inr marked)).1
    have eq := (copy.inject now same).1
    rw [eq] at gain
    omega
  have := (cross_two mix ed sel old now lt lt' same full).1
  have := old.pos
  unfold Span.contact Span.stop at *
  omega

end Burnside253.Paths.Track
