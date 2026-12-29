import Burnside253.SoftOne
import Burnside253.SoftProtectLoss
-- SPDX-License-Identifier: GPL-3.0-only

/-! The deficit bound is symmetric in the two visible directions.
It applies to all decompositions of the same prepared middle. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z W P Q U M V a x y E b D J K : Wd m}

private theorem inv_side (free : Sec72.Free (nextRoots T one).set 10 K) :
    Sec72.Free (nextRoots T one).set 10 (invRev K) :=
  S72.free_invRev (Rt:=(nextRoots T one).set) (fun _ h => (show Selection.Root T k _ from h).inverse le_rfl) free

theorem OneWindow.other_nonfree (h : OneWindow T one (invRev V) (invRev M) (invRev U)) :
    ¬ Sec72.Free (nextRoots T one).set 10 M :=
  fun f => h.nonfree (inv_side f)

theorem OneWindow.other_periodic (h : OneWindow T one (invRev V) (invRev M) (invRev U))
    (mid : M=D++J++K) (free : Sec72.Free (nextRoots T one).set 10 K)
    (root : Selection.Root T k b) (fr : FracPower b J) :
    J.length < 33*b.length := by
  have len := h.periodic (D:=invRev K) (K:=invRev D)
    (by simp only [mid,FreeGroup.invRev_append,List.append_assoc])
    (inv_side free) (root.inverse le_rfl) (fracPower_invRev fr)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at len

theorem SoftParts.cost_one (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (display : OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) :
    n*a.length < W.length+53*a.length := by
  have pos := rt.prim.length_pos
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,d,J,_,_,e,_,cut,mid,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have bound : J.length < 33*(invRev a).length := by
        rcases display with h|h
        · exact h.periodic mid (soft_side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩)
            (rt.inverse le_rfl) fr
        exact h.other_periodic mid (soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩)
          (rt.inverse le_rfl) fr
      rw [FreeGroup.invRev_length] at bound
      omega
    omega
  omega

/-- Quantitative form of the shoulder lengths.
At n ≥ 234 each is strictly longer than eleven periods. -/
theorem SoftParts.wide_one (parts : SoftParts T P (x++E++y) Q a U M V)
    (lb : 234 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z) (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a) (fu : FracPower a (x++E++y))
    (display : OneWindow T one U M V ∨ OneWindow T one (invRev V) (invRev M) (invRev U)) :
    11*a.length < x.length ∧ 11*a.length < y.length := by
  have size := parts.cost_one rt display
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  constructor <;> omega

/- A single visible arm suffices to exclude readers at either end.
The middle may extend beyond the visible copy in the input. -/

end Burnside253.Paths.Track
