-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FlipBridge

/-! A long periodic segment and a reversed square at a triangle.
Use six periods of the longer contact for a canonical join,
then two periods of the other contact for the obstruction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L K D₁ D₂ D₃ S R M F G b : Wd m}
local notation "cv" => T.toTower.cls k

theorem reverse_mix [Splice6 T] (mix : Mix T) (hb : Selection.Root T k b)
    (fk : FracPower b K) (fs : FracPower b S) (lk : 2*b.length ≤ K.length)
    (ls : 2*b.length ≤ S.length)
    (large : 6*b.length ≤ K.length ∨ 6*b.length ≤ S.length) (c1 : L++K++D₁++S++R ∈ T.Can k)
    (c2 : L++K++D₃++M ∈ T.Can k) (c3 : F++invRev S++D₂++G ∈ T.Can k)
    (cmp : (K++D₃ <:+ invRev S++D₂) ∨ (invRev S++D₂ <:+ K++D₃))
    (eq : cv D₁ * cv D₂ = cv D₃) : False := by
  rcases cmp with sub|⟨J,hj⟩
  · obtain ⟨J,hj⟩ := sub
    have left : F++J++K++(D₃++G) ∈ T.Can k := by
      rw [List.append_assoc F (invRev S),←hj] at c3
      simpa only [List.append_assoc] using c3
    have right : L++K++(D₁++S++R) ∈ T.Can k := by
      simpa only [List.append_assoc] using c1
    have val := congrArg cv hj
    simp only [T.toTower.cls_append,T.toTower.cls_invRev,←eq] at val
    have rel : cv J * cv K * cv D₁ = (cv S)⁻¹ := by
      apply mul_right_cancel (b:=cv D₂)
      simpa only [mul_assoc] using val
    rcases large with len|len
    swap
    · have inv : invRev G++invRev D₂++S++invRev F ∈ T.Can k := by
        simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
          using T.invRev_mem_can le_rfl c3
      have both := six_join hb fs len c1 inv
      have joined : F++invRev S++invRev D₁++invRev K++invRev L ∈ T.Can k := by
        simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
          using T.invRev_mem_can le_rfl both
      apply reverse_clash mix hb fk lk left joined
      simp only [T.toTower.cls_append,T.toTower.cls_invRev]
      rw [←rel,←mul_assoc,←mul_assoc,mul_inv_cancel_right]
    have both := six_join hb fk len left right
    have joined : F++J++K++D₁++S++R ∈ T.Can k := by
      simpa only [List.append_assoc] using both
    have inv : F++invRev S++(D₂++G) ∈ T.Can k := by
      simpa only [List.append_assoc] using c3
    apply reverse_clash mix hb fs ls joined inv
    simp only [T.toTower.cls_append]
    rw [mul_assoc (cv F) (cv J),mul_assoc (cv F) (cv J*cv K),rel,
      mul_assoc,inv_mul_cancel,mul_one]
  · have inv : L++J++invRev S++(D₂++M) ∈ T.Can k := by
      rw [List.append_assoc L K,←hj] at c2
      simpa only [List.append_assoc] using c2
    apply reverse_clash mix hb fs ls c1 inv
    have val := congrArg cv hj
    simp only [T.toTower.cls_append,T.toTower.cls_invRev,←eq] at val
    simp only [T.toTower.cls_append]
    have rel : cv J * (cv S)⁻¹ = cv K * cv D₁ := by
      apply mul_right_cancel (b:=cv D₂)
      simpa only [mul_assoc] using val
    rw [mul_assoc (cv L) (cv K),←rel,←mul_assoc (cv L),inv_mul_cancel_right]

end Burnside253.Paths.Track
