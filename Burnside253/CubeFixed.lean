-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AxisPrefix
import Burnside253.CubeFirst

/-! A nonempty set of turns cannot return the initial word.
At the first changed label a ten-period prefix prevents either end
of the new reading from escaping the initial span. Two different
starts would then give more than a period of common letters. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D : RankData m} {hn : 1 ≤ n} {W V : Wd m} {I J : Span}

/-- In the turned word the actual new run can start before the retained
part. Its right endpoint still passes the old start by a full period. -/
theorem Square.Side.overlap_prefix (ed : Square.Side T D d W V I J)
    (sel : D.Rel = Selection.nextRel T k)
    (pre : W.take (I.start+10*d) = V.take (I.start+10*d)) :
    J.start < I.start+10*d ∧ I.start+d < J.stop := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,f,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨u,v,l,c,e,pu,ch,_,lo,_,up⟩ := h.left_change_plus sel f
  have pv : v.p = a.length := ch.lengthEq.symm.trans pu
  rw [st] at pre
  have same : SamePrefix (L++U++R) (X++G++Y) (L.length+10*a.length) := by
    intro i hi
    rw [← List.getElem?_take_of_lt hi,pre,List.getElem?_take_of_lt hi]
  have early : X.length < L.length + 10*a.length := by
    by_contra! bad
    apply ch.newSide u ch.oldCurrent L.length L.length ch.oldCut (by omega)
    intro j hj
    have large := h.large
    exact (same _ (by omega)).symm.trans (ch.old.at_pos _ (by omega) (by omega))
  have late : L.length < c + 10*a.length := by
    by_contra! bad
    apply ch.oldSide v ch.newCurrent c c ch.newCut (by omega)
    intro j hj
    have := ch.residual
    exact (same _ (by omega)).trans (ch.newRead.at_pos _ (by omega) (by omega))
  have := ch.residual
  rw [Span.stop,st,st',wd']
  omega

/-- Two readings of equal period in one word have the same start if
the overlap reaches one period. -/
theorem Square.Bar.start_of_intersection {F : Roots (Fin m × Bool)}
    (a : Bar F W d I) (b : Bar F W d J)
    (u : J.start+d ≤ I.stop) (v : I.start+d ≤ J.stop) :
    I.start = J.start := by
  rcases lt_trichotomy I.start J.start with lt|eq|gt
  · have le := a.order b lt
    obtain ⟨_,x,hx,px,h⟩ := a
    obtain ⟨_,y,hy,py,g⟩ := b
    have := (h.ordered_overlap g hx hy lt le).2.2.2 (px.trans py.symm)
    omega
  · exact eq
  · have le := b.order a gt
    obtain ⟨_,x,hx,px,h⟩ := a
    obtain ⟨_,y,hy,py,g⟩ := b
    have := (g.ordered_overlap h hy hx gt le).2.2.2 (py.trans px.symm)
    omega


namespace Track.Cube
variable {p : ℕ → ℕ} {O : Config m} (g : Cube T D hn N p O)

theorem first_change (x : State) (hi : On N i) (bit : x i = true)
    (before : ∀ j, On N j → j < i → x j = false) : (g.v x).w ≠ O.w := by
  intro eq
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side
  have key : (g.v y).w.take (((g.v y).s i).start+10*p i) =
      (g.v x).w.take (((g.v y).s i).start+10*p i) := by
    rw [eq,st]
    have h := congrArg (List.take ((O.s i).start+10*p i)) pre
    simpa only [List.take_take,Nat.min_eq_left
      (by omega : (O.s i).start+10*p i ≤ (O.s i).start+27*p i)] using h
  obtain ⟨early,late⟩ := side.overlap_prefix g.rules.selected key
  unfold y at st
  rw [st] at early late
  have old := (g.valid zero).bar i hi
  rw [g.start] at old
  have now := (g.valid x).bar i hi
  rw [eq] at now
  have large := (g.valid zero).low i hi
  rw [g.start,active_zero] at large
  simp [debt] at large
  have same := old.start_of_intersection now (by unfold Span.stop;omega) late.le
  have ph := g.vertex_phase hi x
  rw [bit] at ph
  have identical : (g.v x).phase p i = O.phase p i := by
    rw [Config.phase,Config.phase,eq,same]
  have rt := g.phase_root hi
  exact Hub.rotate_ne_invRev rt.prim rt.red 0
    ((g.coord x i) % ((O.phase p i).length:ℤ)).toNat
    ((List.rotate_zero _).trans (identical.symm.trans ph))

theorem fixed_zero (x : State) (eq : (g.v x).w = O.w) :
    ∀ i, On N i → x i = false := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases bit : x i
    · rfl
    · exact (g.first_change x hi bit (fun j hj lt => ih j lt hj) eq).elim

end Track.Cube
end Burnside253.Paths

