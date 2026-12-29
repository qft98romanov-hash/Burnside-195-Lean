-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairSingle

/-! # Identifying old contexts and joins by their classes
The prefix, suffix and middle clauses of sb:unique. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n i d : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {A B b L U P Q M W Y Z : Wd m} {C : Set (Wd m)}

theorem Gate.extend (h : Gate C B) (Y Z : Wd m) : Gate C (Y++B++Z) := by
  intro L U P Q hl hp
  have left : L++Y++B++(Z++U) ∈ C := by simpa only [List.append_assoc] using hl
  have right : P++Y++B++(Z++Q) ∈ C := by simpa only [List.append_assoc] using hp
  simpa only [List.append_assoc] using h _ _ _ _ left right

theorem gate_power (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (hb : b ∈ Rt T (i+1)) (hd : 10 ≤ d) :
    Gate (T.Can i) (List.replicate d b).flatten := by
  obtain ⟨Z,eq⟩ := S41.pow_prefix_pow b hd
  rw [← eq]
  simpa only [List.nil_append] using (gate_root h11 hi h3 hb).extend [] Z

private theorem same (hi : (i : ℕ∞) ≤ R) (x : M ∈ T.Can i) (y : W ∈ T.Can i)
    (e : T.cls i M = T.cls i W) : M = W := by
  have h := (T.cls_eq_iff hi).mp e
  rwa [T.ih6 i hi M x,T.ih6 i hi W y] at h

theorem Gate.left_eq (g : Gate (T.Can i) B) (hi : (i : ℕ∞) ≤ R)
    (x : L++B++U ∈ T.Can i) (y : P++B++Q ∈ T.Can i)
    (e : T.cls i L = T.cls i P) : L = P := by
  have eq := same hi (g _ _ _ _ x y) y (by simp only [T.cls_append,e])
  exact List.append_cancel_right (List.append_cancel_right eq)

theorem Gate.right_eq (g : Gate (T.Can i) B) (hi : (i : ℕ∞) ≤ R)
    (x : L++B++U ∈ T.Can i) (y : P++B++Q ∈ T.Can i)
    (e : T.cls i U = T.cls i Q) : U = Q := by
  exact List.append_cancel_left (same hi x (g _ _ _ _ x y) (by simp only [T.cls_append,e]))

theorem Gate.middle_eq (f : Gate (T.Can i) A) (g : Gate (T.Can i) B)
    (hi : (i : ℕ∞) ≤ R)
    (x : L++A++M++B++U ∈ T.Can i) (y : P++A++W++B++Q ∈ T.Can i)
    (e : T.cls i M = T.cls i W) : M = W := by
  have x' : L++A++(M++B++U) ∈ T.Can i := by simpa only [List.append_assoc] using x
  have y' : P++A++(W++B++Q) ∈ T.Can i := by simpa only [List.append_assoc] using y
  have xy : L++A++W++B++Q ∈ T.Can i := by
    simpa only [List.append_assoc] using f _ _ _ _ x' y'
  exact List.append_cancel_left (g.left_eq hi x xy (by simp only [T.cls_append,e]))

/-- A compatibility lemma for the Window hypothesis. It uses only
the old output membership and the selected list of roots. -/
theorem Single.forChoice {V : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can} {a : Wd m}
    (hn : 1 ≤ n) (h : Paths.Data V D f)
    (one : Single (setData V D).toTower i a (f M).val) :
    Marked (setData V D).toTower i a (f M).val := by
  apply one.marked (setData V D).ih11 le_rfl (LocalGeometry.selected_ih3 V D hn h.selected)
  rw [show (setData V D).toTower.Can i = V.Can i from setData_Can_of_le V D le_rfl]
  exact (h.output _).1

theorem window253 (h : Checks 253 168 (by decide)) : Infinite (Burnside 2 253) :=
  from_checks (by decide) (by decide) h

theorem window251 (h : Checks 251 167 (by decide)) : Infinite (Burnside 2 251) :=
  from_checks (by decide) (by decide) h

theorem window249 (h : Checks 249 166 (by decide)) : Infinite (Burnside 2 249) :=
  from_checks (by decide) (by decide) h

end Burnside253.Pair

