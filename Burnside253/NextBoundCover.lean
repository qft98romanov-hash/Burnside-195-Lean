-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewFirst
import Burnside253.CubeFirst
import Burnside253.HubPriorityGoal
import Burnside253.NextShort

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Track
open Square (Span Bar)
open Descending (State)
variable {m n k N i j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A : Descending.Chain} {X : Wd m} {one : 1 ≤ n} {p : ℕ → ℕ} {O : Config m}
    {L U F : Wd m} {I : Span} {x : State}

/-- A fixed comparison word supplies the opposite column for every active
source strictly before the last visible mark, even at the lower exponent. -/
theorem covered_left_fixed [Burnside253.Paths.Hub.Stable T] {g : Cube T (Burnside253.Step.withRoots T) one N p O}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    [Forward ix U.length] (hn : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T) (left : U <+: X)
    (pre : U <+: O.w)
    (miss : ¬ ReachesLeft (g.v x).w U F) (hi : On N i)
    (room : (O.s i).start+31*p i ≤ U.length)
    (long : Square.Rich (nextRoots T one) (g.v x).w (p i) ((g.v x).s i))
    (after : F.length ≤ ((g.v x).s i).start) :
    ∃ j, FirstTurn N x j ∧ j ≤ i ∧ (j = i ∨ g.Carried x j) ∧
      ∀ {d I}, Bar (nextRoots T one) (g.v x).w d I →
        21*d ≤ I.width → F.length ≤ I.start → ((g.v x).s j).start ≤ I.start := by
  obtain ⟨Z,ez⟩ := pre
  have base := g.valid zero
  rw [g.start] at base
  have yes : ∃ j, On N j ∧ j ≤ i ∧ x j = true := by
    by_contra! none
    have past : ∀ t ∈ active N x, i < t := by
      intro t h
      obtain ⟨on,bit⟩ := mem_active.mp h
      exact lt_of_not_ge fun le => (none t on le) bit
    obtain ⟨st,_,copy⟩ := g.first32 hi x past
    have per := (base.bar i hi).pos
    have len : (O.s i).start+27*p i ≤ U.length := by omega
    rw [← ez,List.take_append_of_le_length len] at copy
    apply miss
    refine ⟨_,List.take_prefix ((O.s i).start+27*p i) (g.v x).w,?_,?_⟩
    · rw [copy];exact List.take_prefix _ _
    rw [copy,List.length_take]
    omega
  obtain ⟨t,ht,le,bit⟩ := yes
  obtain ⟨j,first⟩ := first_turn (x:=x) ⟨t,ht,bit⟩
  have ji : j ≤ i := by
    by_contra! late
    rw [first.2.2 t ht (le.trans_lt late)] at bit
    contradiction
  have start := (base.lt j i first.1 hi)
  have early : (O.s j).start ≤ U.length := by
    rcases ji.eq_or_lt with rfl|lt
    · omega
    exact (start lt).le.trans (by omega)
  refine ⟨j,first,ji,?_,?_⟩
  · rcases ji.eq_or_lt with rfl|lt
    · exact .inl rfl
    apply Or.inr
    exact h.long_before ix hn fixed ⟨Z,ez⟩ left first.1 hi lt (by omega) first.2.1
  · intro d I h w r
    by_contra! lt
    have loss := first.loss g miss (by rw [← ez,List.take_append_of_le_length early]) h lt
    unfold Span.stop at loss
    omega

end Burnside253.Paths.Hub
