-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushCount
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

theorem StrictShift.blocks_padded (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (many : 2 ≤ r) (size : t+9*r ≤ u+1) (dist : F.length=P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length) :
    ∃ b, t < b ∧ b+8*r-1 < u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+8*r-1)).start+21*v (b+8*r-1)+G.length ≤ Y.w.length := by
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have active : ∃ j, t ≤ j ∧ F.length+21*v j ≤ (Y.s j).stop := by
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    refine ⟨t+r,by omega,?_⟩
    unfold Square.Span.stop
    omega
  let b := Nat.find active
  obtain ⟨lo,ge⟩ : t ≤ b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := by
    apply Nat.find_min'
    have after := (ss.range t ⟨by omega,by omega⟩).2.1
    have edge := (ss.move t le_rfl ss.room).1
    have thick := il.width_lower (on (t+r) (by omega) (by omega))
    unfold Square.Span.stop
    constructor <;> omega
  have lt : t < b := by
    by_contra! zz
    have early := ss.early (t+1) (by omega) (by omega)
    have onb := on b lo (by omega)
    have onnext := on (t+1) (by omega) (by omega)
    have narrow := ((il.bar onb).contact (il.bar onnext)
      (il.strict onb onnext (by omega)).1).1
    unfold Square.Span.contact at narrow
    omega
  let j := b-1
  have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
  have low : t ≤ j := by unfold j;omega
  have small := (not_and.mp edge low)
  have padded : b+8*r-1 < u := by
    by_contra! end'
    have onj := on j low (by unfold j;omega)
    have narrow := ((il.bar ss.first.1).contact (il.bar onj)
      (il.strict ss.first.1 onj (by unfold j;omega)).1).2
    have thick := il.width_lower onj
    unfold Square.Span.contact at narrow
    unfold Square.Span.stop at small
    have bonus := (ss.advance le_rfl (by omega) 9 (by omega)).1
    omega
  refine ⟨b,lt,padded,ge,?_⟩
  have ends := ss.advance_cushion (j:=j) low 8 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 8 (by unfold j;omega)
  have thick := il.width_lower (on j low (by unfold j;omega))
  rw [show b+8*r-1 = j+8*r by unfold j;omega, per,ends]
  unfold Square.Span.stop at small
  omega

#print axioms StrictShift.blocks_padded
end Burnside253.Paths.Track
