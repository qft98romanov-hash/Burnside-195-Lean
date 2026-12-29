-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreTriple
import Burnside253.NextBudgetCharge
import Burnside253.NextBudgetRestore

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

namespace Cube
open scoped Classical in
noncomputable def fee (g : Cube T D hn N p O) (x : State) (M : ℕ) (Y : Config m)
    (t : ℕ) : Finset ℕ :=
  (g.unseen x M Y).filter fun i => On M (t-1) ∧ On M t ∧ On M (t+1) ∧
    (((Y.s (t-1)).start < ((g.v x).s i).start ∧ ((g.v x).s i).start < (Y.s t).start ∧
      g.w (Function.update x (i+1) false) i = g.w x i) ∨
    ((Y.s t).start < ((g.v x).s i).start ∧ ((g.v x).s i).start < (Y.s (t+1)).start ∧
      g.w (Function.update x (i-1) false) i = g.w x i))

theorem fee_protected (pay : i ∈ g.fee x M Y t) :
    g.w (Function.update x (i-1) false) i = g.w x i ∨
    g.w (Function.update x (i+1) false) i = g.w x i := by
  rcases (Finset.mem_filter.mp pay).2.2.2.2 with h|h
  · exact .inr h.2.2
  exact .inl h.2.2

end Cube

namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem fee_unique (pay : i ∈ g.fee x M Y t) (pay' : i ∈ g.fee x M Y u) : t = u := by
  obtain ⟨mem,a,b,d,left⟩ := Finset.mem_filter.mp pay
  obtain ⟨_,a',b',d',right⟩ := Finset.mem_filter.mp pay'
  obtain ⟨⟨on,bit⟩,small⟩ := Cube.mem_shortActive.mp (c.unseen_short iy mem)
  rcases left with ⟨ll,lh,e⟩|⟨ll,lh,e⟩ <;> rcases right with ⟨rl,rh,e'⟩|⟨rl,rh,e'⟩
  · have h : ¬ t ≤ u-1 := fun h => (rl.trans lh).not_ge ((iy.le_start b a').mp h)
    have w : ¬ u ≤ t-1 := fun h => (ll.trans rh).not_ge ((iy.le_start b' a).mp h)
    omega
  · exact (small.not_ge (g.two_protected on bit e' e)).elim
  · exact (small.not_ge (g.two_protected on bit e e')).elim
  have h : ¬ t+1 ≤ u := fun h => (rl.trans lh).not_ge ((iy.le_start d b').mp h)
  have w : ¬ u+1 ≤ t := fun h => (ll.trans rh).not_ge ((iy.le_start d' b).mp h)
  omega

theorem free_bounds (site : InCut N M (g.v x) Y j t)
    (hl : On M (t-1)) (hr : On M (t+1)) (free : (g.fee x M Y t).card = 0) :
    (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start ≤ (Y.s (t-1)).start) ∧
    (∀ i ∈ active N x, j < i → (Y.s (t+1)).start ≤ ((g.v x).s i).start) := by
  have none := Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp free)
  have ht := site.1
  constructor
  · intro i act before
    obtain ⟨a,ha,ge,bound,good⟩ := c.nearest_left iy site act before
    have on := (mem_active.mp ha).1
    have hi := site.2.left _ on bound
    have low : ((g.v x).s a).start ≤ (Y.s (t-1)).start := by
      by_contra! lt
      apply none a
      apply Finset.mem_filter.mpr
      refine ⟨Cube.mem_unseen.mpr ⟨mem_active.mp ha,?_⟩,hl,ht,hr,.inl ⟨lt,hi,good⟩⟩
      intro b h
      have z : ¬ b ≤ t-1 := fun le => lt.not_ge (h.2.2.le.trans ((iy.le_start h.2.1 hl).mp le))
      exact hi.not_ge (((iy.le_start ht h.2.1).mp (by omega)).trans h.2.2.symm.le)
    rcases ge.eq_or_lt with rfl|lt
    · exact low
    exact ((g.valid x).lt _ _ (mem_active.mp act).1 on lt).le.trans low
  intro i act after
  obtain ⟨a,ha,le,bound,good⟩ := c.nearest_right iy site act after
  have on := (mem_active.mp ha).1
  have lo := site.2.right _ on bound
  have high : (Y.s (t+1)).start ≤ ((g.v x).s a).start := by
    by_contra! lt
    apply none a
    apply Finset.mem_filter.mpr
    refine ⟨Cube.mem_unseen.mpr ⟨mem_active.mp ha,?_⟩,hl,ht,hr,.inr ⟨lo,lt,good⟩⟩
    intro b h
    have z : ¬ b ≤ t := fun le => lo.not_ge (h.2.2.le.trans ((iy.le_start h.2.1 ht).mp le))
    exact lt.not_ge (((iy.le_start hr h.2.1).mp (by omega)).trans h.2.2.symm.le)
  rcases le.eq_or_lt with rfl|lt
  · exact high
  exact high.trans ((g.valid x).lt _ _ on (mem_active.mp act).1 lt).le
end Contact
end Burnside253.Paths.Track

