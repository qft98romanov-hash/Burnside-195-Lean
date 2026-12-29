-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearCorridor
import Burnside253.NextCost

/-! A short active image can face wide copies on at most one side.
Its original length then forces it to meet the seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


def OpenBefore (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i-1) false) i = g.w x i

def OpenAfter (g : Cube T D one N p O) (x : State) (i : ℕ) : Prop :=
  g.w (Function.update x (i+1) false) i = g.w x i

theorem Cube.protected_left (g : Cube T D one N p O)
    (gap : Corridor (g.v x) (active N x) (i-1) a a)
    (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30)
    (src : i ∈ active N x) : OpenBefore g x i := by
  have pos := (mem_active.mp src).1.1
  have e := g.corridor_back bar gap big (by rwa [Nat.sub_add_cancel pos])
  rw [Nat.sub_add_cancel pos] at e
  have fix := congrArg Span.width e
  exact fix

theorem Cube.protected_right (g : Cube T D one N p O)
    (gap : Corridor (g.v x) (active N x) i a a)
    (bar : Bar (nextRoots T one) (g.v x).w d ⟨a,B⟩) (big : Marked (nextRoots T one) (g.v x).w d ⟨a,B⟩ 30)
    (src : i ∈ active N x) : OpenAfter g x i :=
  congrArg Span.width (g.corridor_front bar gap big src)

theorem not_both (small : i ∈ g.shortActive x)
    (l : OpenBefore g x i) (r : OpenAfter g x i) : False := by
  obtain ⟨⟨hi,bit⟩,lt⟩ := Cube.mem_shortActive.mp small
  exact lt.not_ge (g.two_protected hi bit l r)

structure StrongSource (O : Config m) (U M : Wd m) (p : ℕ → ℕ) (i : ℕ) : Prop where
  meets : Meets U M (O.s i)
  wide : 105*p i ≤ (O.s i).width

theorem Cube.strong_source (g : Cube T D one N p O)
    (lb : 195 ≤ n) (cost : Cube.ShortCost g U M) (fitL : Fits (nextRoots T one).set (n+44) U)
    (fitR : Fits (nextRoots T one).set (n+44) V)
    (word : O.w = U++M++V)
    (small : i ∈ g.shortActive x) (unmark : ¬g.mark x i 47)
    (reach : OpenBefore g x i ∨ OpenAfter g x i) : StrongSource O U M p i := by
  obtain ⟨⟨hi,bit⟩,lt⟩ := mem_shortActive.mp small
  have big := cost.protected_high hi bit reach (fun h => unmark h.1)
  have cut := Cube.isolated_short (by decide) hi bit reach unmark
  have wide := ((g.pin_step hi).side.cost g.rules.selected).1
  unfold Cube.w at cut
  have np := Nat.mul_le_mul_right (p i) lb
  exact ⟨big,by omega⟩

private theorem anchor109 {I : Span}
    (seam : Seam (nextRoots T one) U M V)
    (bar : Bar (nextRoots T one) (U++M++V) r I) (wide : 105*r ≤ I.width) :
    I.start+37*r ≤ U.length ∨ U.length+M.length+37*r ≤ I.stop := by
  obtain ⟨_,_,recognize⟩ := seam.recognize
  by_contra! bad
  have hlen : max I.start U.length + 31*r < min I.stop (U.length+M.length) := by
    unfold Span.stop at *
    have := bar.pos
    omega
  have := (recognize bar hlen).2.2
  omega

theorem strong_pair (ix : Index (nextRoots T one) N p O)
    (ord : Ordered (nextRoots T one) N p O) (word : O.w = U++M++V)
    (seam : Seam (nextRoots T one) U M V)
    (hi : On N i) (hj : On N j) (lt : i < j)
    (l : StrongSource O U M p i) (r : StrongSource O U M p j) :
    (O.s i).start ≤ U.length ∧ U.length+M.length ≤ (O.s j).stop := by
  have first := ord.bar _ hi
  have last := ord.bar _ hj
  have sep := first.contact last (ix.strict hi hj lt).1
  rw [word] at first last
  have lo := anchor109 seam first l.wide
  have up := anchor109 seam last r.wide
  have pre := l.meets.1
  have suf := r.meets.2
  unfold Span.contact at sep
  omega

end Burnside253.Paths.Track

