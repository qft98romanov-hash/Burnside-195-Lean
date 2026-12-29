import Burnside253.DonorPhaseShift
import Burnside253.DonorTailOrigin
import Burnside253.SoftMatched
import Burnside253.FastRank
import Burnside253.SoftRawFlat
import Burnside253.SoftOneOff
import Burnside253.SoftProtectReturn
-- SPDX-License-Identifier: GPL-3.0-only

/-! An arm containing any reader is the donor arm for *every*
choice of phase. In particular there are two whole cells before its
inherited cut and a strict split at that cut, on either side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Windows.Terminal (back)
variable {m n k i j s t c π c' π' d e b b' L : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {a W P Q F G X Z U M V R D : Wd m} {H : Grid}
    {mark : CyclicMark T one W a P Q i}
    {u : Square.Label m}


namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b')
include h zero

theorem donor_slice_left (reader : ArmReader T one X U) :
    DonorSlice mark U R F G c π d := by
  obtain ⟨_,_,_,_,inside,_,alt⟩ := zero
  rcases alt with ⟨give,_,_⟩|⟨_,no,_⟩
  · have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
    have le := h.room.space.le
    have ord : c ≤ d := by rw [h.cuts.1];omega
    exact ⟨h.slice.of_prefix (X:=plain U) (List.prefix_refl _) src ord le give.1.2.1.ge,
      h.eq,h.hw,h.low,le.trans h.endp,give.1.2.1,give.1.1,inside.first⟩
  exact (no reader).elim

theorem donor_slice_right (reader : ArmReader T one (invRev Z) (invRev V)) :
    DonorSlice mark.rev (invRev V) (invRev R) (invRev G) (invRev F) c' π' e := by
  obtain ⟨none,_,_,_,_,_,alt⟩ := zero
  rcases alt with ⟨_,no,_⟩|⟨give,no,_⟩
  · exact (no reader).elim
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  have le := h.room.reverse.space.le
  have ord : c' ≤ e := by rw [h.cuts.2];omega
  obtain ⟨a₁,a₂,x₁,x₂,total,_⟩ := h.room.reverse.tight no (h.room.same.symm.trans none)
  have inside := h.room.reverse.inside (t:=0) (by omega) a₂.ge x₁ x₂ (by omega)
  exact ⟨h.reverse.of_prefix (X:=plain (invRev V)) (List.prefix_refl _)
      (prefix_invRev_of_suffix src) ord le give.1.2.1.ge,
    h.inv_eq,S41.primitive_invRev h.hw,by rw [FreeGroup.invRev_length];exact h.high,
    le.trans h.endp',give.1.2.1,give.1.1,inside.first⟩
end Spread
end Burnside253.Paths.Track
