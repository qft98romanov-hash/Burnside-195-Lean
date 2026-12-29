-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftReceive
import Burnside253.SoftRawPair
import Burnside253.SoftProtectResidual

/-! The same selected active site works for both types of receiving end.
Use the mark immediately before the split to separate its single image
from the returning prefix. -/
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
variable {b' : ℕ}

open Cube (patch)

/-- The returned correspondence in the two actual decision charts. -/
def MatchedTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D X : Wd m) (u π : ℕ) : Prop :=
  ∃ (N N' : ℕ) (p p' : ℕ → ℕ) (O O' : Config m) (A B : Chain)
    (g : Cube T (withRoots T) one N p O) (f : Cube T (withRoots T) one N' p' O'),
    O.w=D ∧ O'.w=X ∧ Index (nextRoots T one) N p O ∧ Index (nextRoots T one) N' p' O' ∧
    Records g A ∧ Records f B ∧
    (∀ j, live A j → (entry A j).tie = g.priority listCode j) ∧
    (∀ j, live B j → (entry B j).tie = f.priority listCode j) ∧
    Incoming.ZeroTest B n ∧
    ∃ z ∈ active N (Incoming.solve A n), (O.s z).stop ≤ π ∧ ReturnPair g f z u ∧
      (∀ l s, g.w (patch z l s false) z = f.w (patch z l s false) z) ∧
      g.priority listCode z = f.priority listCode z

theorem Receiving.previous (h : Receiving T one X D H q c π d b)
    (hit : c ≤ H.lo (H.ends d)) (idx : H.ends d < H.size)
    (fc : f ≤ c) (touch : q < c → b=max q f) :
    0 < H.ends d ∧ f ≤ H.lo (H.ends d-1) := by
  have low : H.starts c ≤ H.ends d := le_of_not_gt (fun bad =>
    (H.starts_spec.mp bad).2.not_ge hit)
  suffices alt : 0 < H.ends d ∧ H.starts f < H.ends d by
    refine ⟨alt.1,le_of_not_gt (fun bad => ?_)⟩
    have := H.starts_spec.mpr ⟨show H.ends d-1 < H.size by omega,bad⟩
    omega
  have := H.starts_mono fc
  rcases h with ⟨⟨l,r,_,gap,eq⟩,empty⟩|⟨_,two,_⟩
  · have fb : f ≤ b := by rw [touch (l.trans r)];exact le_max_right ..
    have := H.starts_mono fb
    omega
  unfold Grid.whole at two
  omega

theorem GridSlice.initial_separator (sl : GridSlice D R c π L)
    (mark : CyclicMark T one W a P Q i) (eq : R=F++ten W++G)
    (idx : j < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo j) (high : (mark.sheet F.length).hi j ≤ L) :
    ∃ B E K, Selection.Root T k B ∧ D=E++ten B++K ∧
      E.length=π+((mark.sheet F.length).lo j-c) ∧
      (E++ten B).length ≤ π+((mark.sheet F.length).hi j-c) := by
  obtain ⟨B,hB,_,x,_,_,e⟩ := mark.phase_root
  have pre : ten B <+: P := ⟨x,e.symm⟩
  have part := sl.initial_part (mark.cells eq) pre idx lo high
  let s := π+((mark.sheet F.length).lo j-c)
  have bound : s+(ten B).length ≤ π+((mark.sheet F.length).hi j-c) := by
    have := pre.length_le
    have := (mark.cells eq).width
    unfold s Grid.hi;omega
  have fit := sl.oldBound
  have hh : s ≤ D.length := by omega
  have w := (Transport.join D (Nat.le_add_right s (ten B).length)).symm
  change Transport.part D s (s+(ten B).length) = ten B at part
  rw [part] at w
  exact ⟨B,_,_,hB,w,by rw [List.length_take,min_eq_left hh],
    by rw [List.length_append,List.length_take,min_eq_left hh];exact bound⟩

end Burnside253.Paths.Track
