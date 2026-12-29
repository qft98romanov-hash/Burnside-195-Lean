-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubComputed
import Burnside253.RichGap
import Burnside253.Register49
import Burnside253.Gap231Index
import Burnside253.ExtraDouble

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain State entry live site flat)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {O Y : Config m} {p q : ℕ → ℕ} {A : Chain} {D : RankData m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
    {x : State}

/-- Every such occurrence is retained by any admissible registration.
The antecedent excludes a clean 87-period reading in the same row. -/
def Cube.Carried (g : Cube T D hn N p O) (x : State) (i : ℕ) : Prop :=
  (∀ l r, ¬g.mark (Cube.patch i l (x i) r) i 87) → g.mark x i 50 ∨
    (g.mark x i 47 ∧ ∃ l r, 72*p i < g.w (Cube.patch i l (x i) r) i)

theorem Cube.carried_of_long (g : Cube T D hn N p O) (hi : On N i)
    (long : 51*p i ≤ ((g.v x).s i).width) : g.Carried x i :=
  fun _ => .inl (Marked.of_long ((g.valid x).bar _ hi) long)

theorem Cube.carried_tag (g : Cube T D hn N p O) {l r : Bool}
    (mark : g.mark (Cube.patch i l (x i) r) i 87) : g.Carried x i :=
  fun no => False.elim (no l r mark)

theorem Records.untagged_carried (h : Records g A) (hi : On N i) {x : State}
    (lost : ¬g.Carried x i) (l r : Bool) : (entry A i).tag l (x i) r = false := by
  rw [Bool.eq_false_iff,Ne,h.tags _ (h.isOn.mpr hi)]
  exact fun mark => lost (g.carried_tag mark)

theorem Contact.hit_rich [Stable T] (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
    (hi : On N i) (long : g.Carried x i) :
    ∃ j, MatchSites N M (g.v x) Y i j := by
  by_contra! no
  have noTag (l r : Bool) : ¬g.mark (Cube.patch i l (x i) r) i 87 := by
    intro yes
    have known : g.mark x i 47 := by
      let y := Function.update x (i+1) r
      have pos := hi.1
      have mark : g.mark (Function.update y (i-1) l) i 87 := by
        rw [g.mark_reduce hi]
        simp only [y,Function.update_self,Function.update_of_ne (show i ≠ i-1 by omega),
          Function.update_of_ne (show i ≠ i+1 by omega),Function.update_of_ne (show i+1 ≠ i-1 by omega)]
        exact yes
      have mid : g.mark y i 67 := g.mark_slide hi y (j:=i-1) (.inr (by omega)) l (by decide) mark
      exact g.mark_slide hi x (j:=i+1) (.inl rfl) r (by decide) mid
    have bound := g.dropped_row Stable.mix hi f iy c.word
      (fun j hj e => no j ⟨hi,hj,e.symm⟩) known (Cube.patch i l (x i) r) (by simp [Cube.patch])
    have big := Marked.width yes
    unfold Cube.w at bound
    omega
  rcases long noTag with full | ⟨mk,l,r,wide⟩
  swap
  · have small := g.dropped_row Stable.mix hi f iy c.word
      (fun j hj e => no j ⟨hi,hj,e.symm⟩) mk (Cube.patch i l (x i) r) (by simp [Cube.patch])
    exact wide.not_ge small.le
  unfold Cube.mark at full
  rw [c.word] at full
  obtain ⟨j,hj,e,_⟩ := iy.essential (rich_iff_mark.mpr (full.weaken (d:=3))) (.inl full)
  exact no j ⟨hi,hj,congrArg Span.start e.symm⟩

#print axioms Contact.hit_rich
end Burnside253.Paths.Track

