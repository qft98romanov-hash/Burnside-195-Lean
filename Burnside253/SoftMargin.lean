-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftFrame
import Burnside253.SoftRawDonor

/-! A left margin is specified by the visible endpoint c in the target
and its position π in the source. The first case has an actual
output side, the second case begins on the window boundary. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}

/-- The actual active site and the single turn before the visible arm.
On a full end b is the actual outer cut, truncated at q. -/
def Registered (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D R : Wd m) (q c π b : ℕ) : Prop :=
  ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (A : Chain) (g : Cube T (withRoots T) one N p O),
    let Y := g.v (Incoming.solve A n)
    O.w=D ∧ Y.w=R ∧ ∃ ix : Index (nextRoots T one) N p O, Directed ix ∧ Records g A ∧
    (∀ j, live A j → (entry A j).tie = g.priority listCode j) ∧
    ∃ z ∈ active N (Incoming.solve A n), ∃ f u s v,
      LeftFace T one O Y z f u s v ∧
      ExactFace T (withRoots T) one O Y (g.v (Cube.patch z false true false)) z (p z) f u s v ∧
      (Y.s z).stop ≤ v ∧ u ≤ c ∧ s+(c-u)=π ∧
      (q < c → u=c ∧ s=π ∧ b=max q f)

def FullMargin (mark : CyclicMark T one W a P Q i)
    (F X U O Y : Wd m) (c π : ℕ) : Prop :=
  ∃ f, F.length ≤ f ∧ f ≤ c ∧ Registered T one O Y F.length c π f ∧
    endOK i W.length P.length a.length (f-F.length) ∧
    Geometry.Side (nextRoots T one).family Y f c ∧
    U.length < mark.cellEnd F.length c π 2 ∧
    (mark.pinEnd F.length c π ≤ U.length → ArmReader T one X U) ∧
    (∀ d, U.length = π+(d-c) →
      (mark.sheet F.length).ends d = (mark.sheet F.length).ends f + 4 →
        Donor T one X U c π d (mark.sheet F.length))

structure Margin (mark : CyclicMark T one W a P Q i)
    (F X U O Y : Wd m) (l r s c π : ℕ) : Prop where
  low : F.length ≤ c
  edge : c ≤ l
  shift : π+l = s+c
  slice : GridSlice O Y c π r
  wall : c = F.length ∨ Far T one (invRev O) (O.length-π)
  kind : FullMargin mark F X U O Y c π ∨
    (c = F.length ∧ (π < U.length → ∀ b, Registered T one O Y F.length c π b) ∧ (U.length ≤ π ∨
      PairClear (nextRoots T one) O π U.length (eitherMark (nextRoots T one) O X)))

theorem GridSlice.grow_head (copy : ClearCopy O Y (active N x) j l (r-l) s)
    (no : ∀ u ∈ active N x, j < u) (early : c ≤ l) (le : l ≤ r) :
    GridSlice O.w Y.w c c r := by
  have e := copy.prefix_same no
  have a := copy.first no
  have fit := copy.bound
  have old := copy.oldBound
  refine ⟨by omega,by omega,by omega,?_⟩
  intro t ht
  rw [← List.getElem?_take_of_lt (show c+t < s+(r-l)+1 by omega),←e,
    List.getElem?_take_of_lt (by omega)]

theorem LeftFace.wall (h : LeftFace T one O Y j f c π d)
    (bar : Bar (nextRoots T one) O.w u (O.s j)) :
    Far T one (invRev O.w) (O.w.length-π) := by
  have old := h.old
  have fit := h.oldBound
  have ord := h.order
  refine ⟨_,_,bar.mirror (D:=withRoots T) rfl,?_,?_⟩
  · change _ ≤ O.w.length-(O.s j).stop
    omega
  simp only [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.reflect]
  rw [show O.w.length-(O.w.length-(O.s j).stop)=(O.s j).stop by omega,
    show O.w.length-(O.w.length-π)=π by omega]
  exact h.absorbed

end Burnside253.Paths.Track
