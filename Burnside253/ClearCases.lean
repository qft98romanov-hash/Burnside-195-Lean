-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearLimits

/-! Which cuts can hold all the transferred readings? -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}

namespace OuterPair
variable (e : OuterPair Y N x i j a b) (ord : Ordered (nextRoots T one) N p Y)
include e ord

theorem front (endp : c < (Y.s i).start) : Corridor Y (active N x) (i-1) a c := by
  have src := (mem_active.mp e.left).1
  have pos := src.1
  refine ⟨fun k act le => e.before _ act (by omega),?_⟩
  intro k act gt
  rcases (show i ≤ k by omega).eq_or_lt with rfl|lt
  · exact endp
  exact endp.trans (ord.lt _ _ src (mem_active.mp act).1 lt)

theorem back (st : (Y.s j).start < c) : Corridor Y (active N x) j c b := by
  refine ⟨?_,fun k act lt => e.after _ act lt⟩
  intro k act le
  rcases le.eq_or_lt with rfl|lt
  · exact st
  exact (ord.lt _ _ (mem_active.mp act).1 (mem_active.mp e.right).1 lt).trans st

theorem middle (lo : (Y.s i).start < c) (hi : r < (Y.s j).start) :
    Corridor Y (active N x) i c r := by
  constructor
  · intro k act le
    rcases le.eq_or_lt with rfl|lt
    · exact lo
    exact (ord.lt _ _ (mem_active.mp act).1 (mem_active.mp e.left).1 lt).trans lo
  intro k act gt
  rcases (show j ≤ k from le_of_not_gt (e.empty k act gt)).eq_or_lt with rfl|lt
  · exact hi
  exact hi.trans (ord.lt _ _ (mem_active.mp e.right).1 (mem_active.mp act).1 lt)

omit ord in
theorem swap (lt : i < j) (hit : Corridor Y (active N x) i c r) :
    Corridor Y (active N x) (j-1) c r := by
  apply hit.move
  intro k act
  by_cases low : k ≤ i
  · omega
  have := le_of_not_gt (e.empty k act (by omega))
  omega

end OuterPair

theorem EightRuns.gap_cases (run : EightRuns T one (g.v x) q s a d B)
    (big : 30*d < B) (mk : ∀ t, t < 8 → Marked (nextRoots T one) (g.v x).w d ⟨a+t*s,B⟩ 30)
    (e : OuterPair (g.v x) N x i j a (a+7*s))
    (l : i ∈ g.shortActive x) (r : j ∈ g.shortActive x) :
    (OpenBefore g x i ∧ AtCut T one (g.v x) (active N x) q s (i-1) (a+0*s) d B 5) ∨
    (OpenAfter g x j ∧ AtCut T one (g.v x) (active N x) q s j (a+2*s) d B 5) ∨
    (OpenAfter g x i ∧ AtCut T one (g.v x) (active N x) q s i (a+1*s) d B 5) ∨
    (i < j ∧ OpenBefore g x i ∧ OpenAfter g x j ∧
      (AtCut T one (g.v x) (active N x) q s (i-1) (a+0*s) d B 2 ∨
       AtCut T one (g.v x) (active N x) q s j (a+5*s) d B 2)) := by
  let Y := g.v x
  have pos := run.space
  have ord := (g.valid x).toOrdered
  have li := (mem_active.mp e.left).1
  have rj := (mem_active.mp e.right).1
  have first (st : a < (Y.s i).start) : OpenBefore g x i := by
    have bar := (run.copies 0 (by decide)).2.2
    simp only [Nat.zero_mul,Nat.add_zero] at bar
    exact g.protected_left (e.front ord st) bar (by simpa using mk 0 (by decide)) e.left
  have last (en : (Y.s j).start < a+7*s) : OpenAfter g x j :=
    g.protected_right (e.back ord en) (run.copies 7 (by decide)).2.2 (mk 7 (by decide)) e.right

  have central (t : ℕ) (bt : t < 8) (lo : (Y.s i).start < a+t*s) (hi : a+t*s < (Y.s j).start) :
      OpenAfter g x i ∧ OpenBefore g x j := by
    have lt : i < j := e.le.lt_of_ne (by rintro rfl;omega)
    have p := e.middle ord lo hi
    exact ⟨g.protected_right p (run.copies t bt).2.2 (mk t bt) e.left,
      g.protected_left (e.swap lt p) (run.copies t bt).2.2 (mk t bt) e.right⟩
  by_cases far : a+5*s < (Y.s i).start
  · left
    refine ⟨first (by omega),run.portion big mk 0 5 (by decide) ?_⟩
    rw [Nat.zero_mul,Nat.add_zero]
    exact e.front ord far
  right
  by_cases endp : (Y.s j).start < a+2*s
  · exact .inl ⟨last (by omega),run.portion big mk 2 5 (by decide) (e.back ord endp)⟩
  right
  by_cases st : a < (Y.s i).start
  · have lft := first st
    have en : (Y.s j).start < a+7*s := by
      by_contra! no
      exact not_both l lft (central 6 (by decide) (by omega) (by omega)).1
    have rgt := last en
    have lt : i < j := e.le.lt_of_ne (by rintro rfl;exact not_both l lft rgt)
    refine .inr ⟨lt,lft,rgt,?_⟩
    by_cases m : a+2*s < (Y.s i).start
    · left
      apply run.portion big mk 0 2 (by decide)
      rw [Nat.zero_mul,Nat.add_zero]
      exact e.front ord m
    have last3 : (Y.s j).start < a+5*s := by
      by_contra! no
      exact not_both l lft (central 3 (by decide) (by omega) (by omega)).1
    exact .inr (run.portion big mk 5 2 (by decide) (e.back ord last3))

  obtain ⟨lo,hi⟩ := central 1 (by decide) (by omega) (by omega)
  have en : a+7*s ≤ (Y.s j).start := le_of_not_gt (fun z => not_both r hi (last z))
  have ctr := e.middle ord (show (Y.s i).start < a+1*s by omega)
    (show a+6*s < (Y.s j).start by omega)
  exact .inl ⟨lo,run.portion big mk 1 5 (by decide) ctr⟩

end Burnside253.Paths.Track

