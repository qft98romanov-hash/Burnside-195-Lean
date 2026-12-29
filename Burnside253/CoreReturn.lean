-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreFee
import Burnside253.NextBudgetCharge
import Burnside253.NextBudgetRestore

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain entry live silent)
open Square (Bar Span Rich)
variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x a b : State}

set_option maxHeartbeats 700000
namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem free_turn (mix : PairMix T) (ix : Index (nextRoots T hn) N p O)
    (site : InCut N M (g.v x) Y j t)
    (core : Essential (nextRoots T hn) Y.w (q t) (Y.s t))
    (hl : On M (t-1)) (hr : On M (t+1)) (free : (g.fee x M Y t).card = 0) :
    ∃ l r : Bool, (l = true ∨ r = true) ∧
      (l = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t-1) ∧ x i = true) ∧
      (r = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t+1) ∧ x i = true) ∧
      f.w (Cube.patch t l false r) t < 51*q t := by
  obtain ⟨low,high⟩ := c.free_bounds iy site hl hr free
  have ht := site.1
  have pos := ht.1
  have d := (iy.strict hl ht (by omega)).1
  have e := (iy.strict ht hr (by omega)).1
  let use := fun i => ((g.v x).s i).start = (Y.s (t-1)).start ∨
    ((g.v x).s i).start = (Y.s (t+1)).start
  obtain ⟨a,b,bits,crit,rest⟩ := c.retract_active iy use
  have left : b (t-1) = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t-1) ∧ x i = true := by
    rw [crit]
    exact ⟨fun ⟨i,h,_,bit⟩ => ⟨i,h,bit⟩,fun ⟨i,h,bit⟩ => ⟨i,h,.inl h.2.2,bit⟩⟩
  have right : b (t+1) = true ↔ ∃ i, MatchSites N M (g.v x) Y i (t+1) ∧ x i = true := by
    rw [crit]
    exact ⟨fun ⟨i,h,_,bit⟩ => ⟨i,h,bit⟩,fun ⟨i,h,bit⟩ => ⟨i,h,.inr h.2.2,bit⟩⟩
  refine ⟨_,_,?_,left,right,?_⟩
  · obtain ⟨i,on,bit,L,R,_⟩ := c.protected_triple iy mix ix core hl ht hr (by omega)
      (by omega) site.missing
    rcases le_or_gt i j with h|h
    · exact .inl (left.mpr ⟨i,⟨on,hl,le_antisymm (low _ (mem_active.mpr ⟨on,bit⟩) h) L⟩,bit⟩)
    exact .inr (right.mpr ⟨i,⟨on,hr,le_antisymm R (high _ (mem_active.mpr ⟨on,bit⟩) h)⟩,bit⟩)
  have off (u : ℕ) (l : u ≠ t-1) (r : u ≠ t+1) : b u = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨i,m,h,_⟩ := (crit _).mp hit
    rcases h with h|h
    · exact l (m.right_unique ⟨m.1,hl,h⟩ f.pin_start)
    exact r (m.right_unique ⟨m.1,hr,h⟩ f.pin_start)
  have keep (i : ℕ) (act : i ∈ active N (renameBits x a)) :
      i ∈ active N x ∧ ¬use i := by
    have on := (mem_active.mp act).1
    have outside : ¬use i := by
      intro use'
      have absent := (Cube.mem_unseen.mp ((rest _ use').mp act)).2
      rcases use' with h|h
      · exact absent _ ⟨on,hl,h⟩
      exact absent _ ⟨on,hr,h⟩
    have no : a i = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨u,m⟩ := bits.2.1 i on hit
      obtain ⟨i',m',yes,_⟩ := (crit u).mp ((bits.1 i u m).symm.trans hit)
      exact outside (m.left_unique m' (g.valid x).toOrdered ▸ yes)
    have eq := (mem_active.mp act).2
    rw [renameBits,no] at eq
    exact ⟨mem_active.mpr ⟨on,by cases h : x i <;> simp [h,Descending.swap] at eq ⊢⟩,outside⟩
  let z := renameBits x a
  have word := (c.after_iff bits).1
  have mark (u : ℕ) (on : On M u) (adj : u=t-1 ∨ u=t+1) :
      Marked (nextRoots T hn) (g.v z).w (q u) ((f.v b).s u) 47 := by
    unfold z
    rw [word]
    apply rich_iff_mark.mp
    apply f.rich_unmoved iy on
    · simp [off (u-1) (by have := on.1;omega) (by omega)]
    simp [off (u+1) (by omega) (by omega)]
  have gap := (c.gap_iff bits ht j).mp site.2
  have small : f.w b t < 51*q t := by
    by_contra! big
    have full : Marked (nextRoots T hn) (g.v z).w (q t) ((f.v b).s t) 50 := by
      unfold z;rw [word]
      exact Marked.of_long ((f.valid b).bar t ht) big
    apply Cut49.bracketed_absent g ix mix z gap (full.weaken (d:=3)) _ (.inl full)
    constructor
    · intro i act before
      obtain ⟨old,outside⟩ := keep i act
      have lt := (low i old before).lt_of_ne (fun eq => outside (.inl eq))
      have mk := mark _ hl (.inl rfl)
      exact ⟨_,_,Cut49.of49 mk,(c.start_iff bits (mem_active.mp old).1 hl).mp lt,
        (f.valid b).lt _ _ hl ht (by omega),mk⟩
    intro i act after
    obtain ⟨old,outside⟩ := keep i act
    have lt := (high i old after).lt_of_ne (fun eq => outside (.inr eq.symm))
    have mk := mark _ hr (.inr rfl)
    exact ⟨_,_,Cut49.of49 mk,(f.valid b).lt _ _ ht hr (by omega),
      (c.reverse_start_iff bits (mem_active.mp old).1 hr).mp lt,mk⟩
  rw [f.reduce ht b,off t (by omega) (by omega)] at small
  exact small

end Contact
#print axioms Contact.free_turn
end Burnside253.Paths.Track

