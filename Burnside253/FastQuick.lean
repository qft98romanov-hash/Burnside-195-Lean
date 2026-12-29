-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastRecover
import Burnside253.SoftRawReturn

/-! A bound on the part of a fixed reading before the left cut.
For the right neighbour it is enough to preserve exactly that prefix.
There is no need to preserve the whole marked interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

theorem quick_full {X Y : Wd m} {r d : ℕ} {J J' K : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (old : Bar (nextRoots T hn) X d K) (size : 11*d ≤ K.width) (bar : Bar (nextRoots T hn) X q I)
    (lt : K.start < I.start) (ord : I.start < J.start)
    (tiny : d < q) (small : r ≤ d)
    (wide : 11*q ≤ I.width)
    (thin : 15*q ≤ I.width ∨ ∀ x, (nextRoots T hn).family.current x → x.p=q →
      Reads X x I.start I.stop → ∀ l r, Reads X x l r → Geometry.Side (nextRoots T hn).family X l r → r ≤ l+4*q) :
    Bar (nextRoots T hn) Y d K := by
  have first := old.smaller_contact bar lt
  have second := bar.smaller_contact (ed.bars rfl hn).1 ord
  unfold Span.contact Span.stop at first second
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at ord second
  have bound : K.stop < l := by
    by_contra! bad
    unfold Span.stop at bad
    let f := max l I.start
    let t := min I.stop U.length
    have lo : l ≤ f := le_max_left _ _
    have hi : t ≤ U.length := min_le_right _ _
    have sub := read.toReads.restrict (a:=f) (b:=t) (le_max_right ..)
      (by unfold f t Span.stop;omega) (min_le_left ..)
    rcases thin with big|cost
    · have := change.oldSide.bound cx sub lo hi
      unfold t f Span.stop at this
      omega
    have arm : Geometry.Side (nextRoots T hn).family (U++V++W) f t :=
      fun a ha b w h₁ h₂ => change.oldSide a ha b w (lo.trans h₁) (h₂.trans hi)
    have := cost x cx rfl read.toReads _ _ sub arm
    unfold t f Span.stop at this
    omega
  obtain ⟨_,u,cu,pu,run⟩ := old
  refine Bar.of_long size cu pu (run.copy change.same bound ?_)
  exact change.newCut.trans (change.newRead.order.trans change.newRead.bound)

end Burnside253.Paths.Track
