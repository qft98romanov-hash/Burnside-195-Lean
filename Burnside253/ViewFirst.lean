-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChartSeven

/-! Any bar preceding the image of the first turn meets the old common
prefix, except possibly for a tail of fewer than 21 periods. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {x : State} {F W : Wd m} {I : Span}

private theorem turn_loss {A B : Wd m} {u : ℕ} {J J' : Span}
    (ed : Square.Side T D u A B J J') (sel : D.Rel = Selection.nextRel T k)
    (miss : ¬ReachesLeft B W F) (pre : A.take J.start = W.take J.start)
    (bar : Bar (nextRoots T hn) B d I) (lt : I.start < J'.start) :
    I.stop < max I.start F.length + 21*d := by
  have early := bar.order (ed.bars sel hn).2 lt
  obtain ⟨L,U,R,a,S,P,G,Q,ready,corr,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,run,hc,_,_⟩ := ready.left_change_plus sel corr
  obtain ⟨_,w,cw,rfl,read⟩ := bar
  change I.stop < J'.start + J'.width at early
  rw [st',wd'] at early
  rw [st'] at lt
  rw [st] at pre
  have cut := change.oldCut
  have small : l ≤ F.length := by
    by_contra! late
    have eq : (L++U++R).take l = (P++G++Q).take l := by
      apply List.ext_getElem?
      intro j
      by_cases hj : j < l
      · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
        exact change.same _ hj
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
    have through : (L++U++R).take l = W.take l := by
      simpa only [List.take_take,Nat.min_eq_left cut] using congrArg (List.take l) pre
    apply miss
    refine ⟨(L++U++R).take l, by rw [eq]; exact List.take_prefix ..,
      by rw [through]; exact List.take_prefix ..,?_⟩
    rw [List.length_take,List.length_append,List.length_append]
    omega
  have order := read.order
  have hp := w.pos
  have ov := (read.ordered_overlap run cw change.newCurrent lt early).1
  have cut' := change.newCut
  by_cases done : I.stop ≤ l
  · omega
  have bnd := change.newSide.bound cw
    (read.restrict (a := max I.start l) (b := min I.stop c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

/-- The estimate only uses the initial word up to the start of the first
turned bar. Thus a sufficiently long initial prefix can replace it. -/
theorem FirstTurn.loss (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w W F)
    (initial : O.w.take (O.s i).start = W.take (O.s i).start)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (lt : I.start < ((g.v x).s i).start) :
    I.stop < max I.start F.length + 21*d := by
  obtain ⟨hi,bit,before⟩ := first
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
  apply turn_loss side g.rules.selected miss _ bar lt
  change (g.v y).w.take ((g.v y).s i).start = W.take ((g.v y).s i).start
  rw [st,← initial]
  simpa only [List.take_take,Nat.min_eq_left (Nat.le_add_right _ _)] using
    congrArg (List.take (O.s i).start) pre

theorem FirstTurn.covered21 (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w O.w F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 21*d ≤ I.width) (after : F.length ≤ I.start) :
    ((g.v x).s i).start ≤ I.start := by
  by_contra! lt
  have bnd := first.loss g miss rfl bar lt
  unfold Span.stop at bnd
  omega

theorem FirstTurn.covered (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w O.w F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 52*d ≤ I.width) (after : F.length < I.start) :
    ((g.v x).s i).start ≤ I.start :=
  first.covered21 g miss bar (by omega) after.le

/-- Version directly applicable to the missed prefix from TailChart.failure_iff. -/
theorem TailChart.covered {P L U V : Wd m} (t : TailChart T P L U V)
    (ix : Index (nextRoots T hn) N p O) (ex : O.w = T.can k P)
    (first : FirstTurn N x i) (g : Cube T D hn N p O)
    (miss : ¬ReachesLeft (g.v x).w L F)
    (bar : Bar (nextRoots T hn) (g.v x).w d I)
    (long : 21*d ≤ I.width) (after : F.length ≤ I.start) :
    ((g.v x).s i).start ≤ I.start := by
  have old : O.w.take (O.s i).start = L.take (O.s i).start := by
    have := (t.reach ix ex first.1).1
    rw [ex,t.target,List.take_append_of_le_length (by omega)]
  by_contra! lt
  have bnd := first.loss g miss old bar lt
  unfold Span.stop at bnd
  omega

end Burnside253.Paths.Hub


