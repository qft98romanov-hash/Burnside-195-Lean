-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearCases

/-! Excluding the internal turns from the two geometric cut bounds.
This part needs the short-source bound, with arbitrary input state. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


theorem Cube.inner_empty (g : Cube T D one N p O)
    (hw : Primitive W) (eq : (g.v x).w = F++ten W++G)
    (count : (innerTurns N (g.v x) x F.length W.length).card ≤ 2)
    (small : innerTurns N (g.v x) x F.length W.length ⊆ g.shortActive x)
    (miss : ∀ i ∈ innerTurns N (g.v x) x F.length W.length, ¬g.mark x i 47)
    (ix : Index (nextRoots T one) N p O)
    (lb : 195 ≤ n) (cost : Cube.ShortCost g U M) (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (bound : CutLimits T one O (g.v x) (active N x) U M F.length W.length) :
    innerTurns N (g.v x) x F.length W.length = ∅ := by
  by_contra ne
  have someTurn := Finset.nonempty_iff_ne_empty.mpr ne
  obtain ⟨r,hit,wide⟩ := g.inner_wide hw eq count someTurn
  have inside := (mem_innerTurns.mp hit).1
  have ord := (g.valid x).toOrdered
  obtain ⟨a,run,mk⟩ := eight_broad hw eq inside wide
  obtain ⟨i,j,pair,l,w⟩ := run.outer ord count someTurn
  have pos := (mem_active.mp pair.left).1.1
  have big {t} (inr : t ∈ innerTurns N (g.v x) x F.length W.length)
      (side : OpenBefore g x t ∨ OpenAfter g x t) :=
    g.strong_source lb cost fitL fitR word (small inr) (miss _ inr) side

  rcases run.gap_cases wide.1 mk pair (small l) (small w) with
    ⟨op,src⟩|⟨op,src⟩|⟨op,src⟩|⟨lt,op,oq,side⟩
  · exact bound.six_left src pair.left (by omega) (big l (.inl op)).meets.2
  · exact bound.six_right src pair.right le_rfl (big w (.inr op)).meets.1
  · exact bound.six_right src pair.left le_rfl (big l (.inr op)).meets.1
  obtain ⟨a,b⟩ := strong_pair ix g.pin_start word seam
    (mem_active.mp pair.left).1 (mem_active.mp pair.right).1 lt (big l (.inl op)) (big w (.inr oq))
  rcases side with src|src
  · exact bound.three_left src pair.left (by omega) a
  exact bound.three_right src pair.right le_rfl b

end Burnside253.Paths.Track

