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

theorem StrictShift.blocks_anchored (ss : StrictShift Y v K P.length W.length t u r)
    (il : Index (nextRoots T one) K v Y)
    (under : (Y.s t).start+21*v t ≤ F.length)
    (above : F.length+21*v t ≤ (Y.s t).stop+W.length)
    (held : (Y.s t).stop < P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length) :
    ∃ b, t < b ∧ b+8*r-1 < u ∧ F.length+21*v b ≤ (Y.s b).stop ∧
      (Y.s (b+8*r-1)).start+21*v (b+8*r-1)+G.length ≤ Y.w.length := by
  have hr := ss.pos
  have headRoom := ss.room
  have size := (ss.advance le_rfl (by omega) 9 (by omega)).1
  have on (i) (lo : t ≤ i) (hi : i ≤ u) := (ss.range i ⟨lo,hi⟩).1
  have good : t < t+r ∧ F.length+21*v (t+r) ≤ (Y.s (t+r)).stop := by
    obtain ⟨start,width,per⟩ := ss.move t le_rfl ss.room
    unfold Square.Span.stop at above ⊢
    omega
  have active : ∃ j, t < j ∧ F.length+21*v j ≤ (Y.s j).stop := ⟨_,good⟩
  let b := Nat.find active
  obtain ⟨lt,ge⟩ : t < b ∧ F.length+21*v b ≤ (Y.s b).stop := Nat.find_spec active
  have hi : b ≤ t+r := Nat.find_min' active good
  let j := b-1
  have low : t ≤ j := by unfold j;omega
  have small : (Y.s j).start+21*v j ≤ F.length := by
    rcases low.eq_or_lt with eq|lo
    · rwa [←eq]
    have edge := Nat.find_min active (m:=j) (by change j < b;unfold j;omega)
    have cap := not_and.mp edge lo
    have thick := il.width_lower (on j low (by unfold j;omega))
    unfold Square.Span.stop at cap
    omega
  refine ⟨b,lt,by omega,ge,?_⟩
  have ends := ss.advance_cushion (j:=j) low 8 (by unfold j;omega)
  have per := ss.per_advance (j:=j) low 8 (by unfold j;omega)
  rw [show b+8*r-1 = j+8*r by unfold j;omega, per,ends]
  omega
#print axioms StrictShift.blocks_anchored
end Burnside253.Paths.Track
