-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreNearest
import Burnside253.NextBudgetCharge
import Burnside253.NextBudgetRestore

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy
theorem protected_triple (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (core : Essential (nextRoots T hn) Y.w (q t) (Y.s t))
    (hu : On M u) (ht : On M t) (hv : On M v) (l : u < t) (r : t < v)
    (miss : Missing N M (g.v x) Y t) :
    ∃ i, On N i ∧ x i = true ∧ (Y.s u).start ≤ ((g.v x).s i).start ∧
      ((g.v x).s i).start ≤ (Y.s v).start ∧
      (g.w (Function.update x (i-1) false) i = g.w x i ∨
       g.w (Function.update x (i+1) false) i = g.w x i) := by
  obtain ⟨j,gap⟩ := (g.valid x).toOrdered.gap (M:=Y.s t)
    (fun i hi e => miss.2 i ⟨hi,ht,e⟩)
  have site : InCut N M (g.v x) Y j t := ⟨ht,gap⟩
  have mk (b) (hb : On M b) : Marked (nextRoots T hn) (g.v x).w (q b) (Y.s b) 47 := by
    rw [c.word]
    exact rich_iff_mark.mp (iy.rich hb)
  have d := (iy.strict hu ht l).1
  have e := (iy.strict ht hv r).1
  rw [←c.word] at core
  by_contra! bad
  apply Cut49.bracketed_absent g ix mix x gap (mk t ht) _ core
  constructor
  · intro i act before
    obtain ⟨a,ha,ge,bound,good⟩ := c.nearest_left iy site act before
    obtain ⟨on,bit⟩ := mem_active.mp ha
    have low : ((g.v x).s a).start < (Y.s u).start := by
      by_contra! no
      exact (bad a on bit no ((gap.left _ on bound).trans e).le).2 good
    refine ⟨_,_,Cut49.of49 (mk u hu),?_,d,mk u hu⟩
    rcases ge.eq_or_lt with rfl|lt
    · exact low
    exact ((g.valid x).lt _ _ (mem_active.mp act).1 on lt).trans low
  intro i act after
  obtain ⟨a,ha,le,bound,good⟩ := c.nearest_right iy site act after
  obtain ⟨on,bit⟩ := mem_active.mp ha
  have high : (Y.s v).start < ((g.v x).s a).start := by
    by_contra! no
    exact (bad a on bit (d.trans (gap.right _ on bound)).le no).1 good
  refine ⟨_,_,Cut49.of49 (mk v hv),e,?_,mk v hv⟩
  rcases le.eq_or_lt with rfl|lt
  · exact high
  exact high.trans ((g.valid x).lt _ _ on (mem_active.mp act).1 lt)
end Contact

#print axioms Contact.protected_triple
end Burnside253.Paths.Track

