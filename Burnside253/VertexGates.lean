-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairUnique
import Burnside253.TrackBridge

/-! Matching two ordered cuts in two old canonical words. The distinguished
blocks may overlap. The second gate fixes the intervening text after a
single splice at the first one. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {U V X Y P Q P' Q' A B : Wd m}
local notation "cv" => T.toTower.cls k

theorem Gate.join_cut (a : Gate (T.Can k) A) (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (l : Cut U A P) (l' : Cut V A P') (eq : V = P'++Y) : P++Y ∈ T.Can k := by
  obtain ⟨R,h⟩ := l
  obtain ⟨S,g⟩ := l'
  rw [h] at u
  rw [g] at v
  rw [eq,List.append_assoc] at g
  rw [List.append_cancel_left g,← List.append_assoc]
  exact a _ _ _ _ u v

/-- The two prefix classes both change by left multiplication by z. -/
theorem Gate.interval (a : Gate (T.Can k) A) (b : Gate (T.Can k) B)
    (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (l : Cut U A P) (r : Cut U B Q) (l' : Cut V A P') (r' : Cut V B Q')
    (le : P'.length ≤ Q'.length)
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (e : cv P' = z * cv P) (f : cv Q' = z * cv Q) :
    ∃ H, Q = P++H ∧ Q' = P'++H := by
  obtain ⟨H,h⟩ := List.prefix_of_prefix_length_le l'.prefix r'.prefix le
  obtain ⟨R,er⟩ := r
  obtain ⟨S,es⟩ := r'
  rw [← h] at es f
  have mid : cv (P++H) = cv Q := by
    rw [T.toTower.cls_append,e,mul_assoc] at f
    rw [T.toTower.cls_append]
    exact mul_left_cancel f
  have w : P++H++B++S ∈ T.Can k := by
    rw [List.append_assoc P H,List.append_assoc]
    apply a.join_cut u v l l'
    simpa only [List.append_assoc] using es
  rw [er] at u
  exact ⟨H, b.left_eq (T:=T.toTower) le_rfl u w mid.symm, h.symm⟩

end Burnside253.Pair

