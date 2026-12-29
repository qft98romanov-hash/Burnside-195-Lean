-- Adapted from Burnside367, Dec 2026. GPL-3.0-only. See CHANGES.md.
import Burnside253.Limit
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}

theorem rotate_infix_sq {α : Type*} (A : List α) (k : ℕ) : A.rotate k <:+: A ++ A := by
  rw [List.rotate_eq_drop_append_take_mod]
  refine ⟨A.take (k % A.length), A.drop (k % A.length), ?_⟩
  have e := List.take_append_drop (k % A.length) A
  calc A.take (k % A.length) ++ (A.drop (k % A.length) ++ A.take (k % A.length)) ++
        A.drop (k % A.length)
      = (A.take (k % A.length) ++ A.drop (k % A.length)) ++
          (A.take (k % A.length) ++ A.drop (k % A.length)) := by simp only [List.append_assoc]
    _ = A ++ A := by rw [e]

theorem conj_rot {N : Subgroup (FreeGroup (Fin m))} (A : Wd m) (j : ℕ) : Conj N A (A.rotate j) := by
  obtain ⟨t, d, hA, hrot⟩ : ∃ t d : Wd m, A = t ++ d ∧ A.rotate j = d ++ t :=
    ⟨A.take (j % A.length), A.drop (j % A.length), (List.take_append_drop _ _).symm,
      List.rotate_eq_drop_append_take_mod⟩
  refine ⟨(FreeGroup.mk t)⁻¹, ?_⟩
  rw [hrot, hA, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
  have e : (FreeGroup.mk t)⁻¹ * (FreeGroup.mk t * FreeGroup.mk d) * (FreeGroup.mk t)⁻¹⁻¹ *
      (FreeGroup.mk d * FreeGroup.mk t)⁻¹ = 1 := by group
  rw [e]
  exact one_mem _


variable (T : Tower m n 10 0 R)

def ShortPeriod (i k : ℕ) : Prop :=
  ∀ X : Wd m, FreeGroup.mk X ^ n ∉ relN T.Rel (i+1) →
    ∃ B : Wd m, B ∈ T.Cycl i ∧ Conj (relN T.Rel (i+1)) X B ∧
      ∀ N, Bounded T (i+1) k (List.replicate N B).flatten

/-- Only full powers taken from actual old canonical words are tested. -/
def NormalLine (i : ℕ) : Prop :=
  ∀ {b A : Wd m} {k : ℕ}, b ∈ Rt T (i+1) → 31 ≤ k → A ∈ T.Can i →
     (List.replicate k b).flatten <:+: A →
     score (Rt T (i+1)) (T.can i (List.replicate k b).flatten) ≤ k - 20

theorem turn_conj {b U V : Wd m} (hb : b ∈ Rt T (i+1))
    (he : U ++ V = (List.replicate n b).flatten) (Z : Wd m) :
    Conj (relN T.Rel (i+1)) (U ++ Z) (FreeGroup.invRev V ++ Z) := by
  refine ⟨1, ?_⟩
  rw [one_mul, inv_one, mul_one, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
      ← FreeGroup.inv_mk, mul_inv_rev, inv_inv, ← mul_assoc,
      mul_inv_cancel_right, FreeGroup.mul_mk, he]
  exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1, le_rfl, hb⟩)

theorem full_turn (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (line : NormalLine T i)
    {Y A b Z : Wd m} {q d k : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : (List.replicate k b).flatten ++ Z = A.rotate q)
    (hbd : score (Rt T (i+1)) (A.rotate q) ≤ score (Rt T (i+1)) (T.can i Y) + 31) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + (k-d-82) ≤ score (Rt T (i+1)) (T.can i Y) := by
  let L := Rt T (i+1)
  let U := (List.replicate k b).flatten
  let V := FreeGroup.invRev (List.replicate d b).flatten
  have hrot := rt_rot T h3
  have e1 : k-20 ≤ score L U :=
    (Earn.block hb (rt_prim T h3 _ hb).length_pos
      (show FracPower b U from ⟨k, List.infix_refl _⟩)
      (k := k-20) (by unfold U; rw [length_flatten_replicate, Nat.sub_add_cancel (by omega)])).le
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub : U ++ Z <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    unfold U
    rw [he]
    exact (rotate_infix_sq A q).trans hsq
  have hV : V <:+: FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) :=
    S41.infix_invRev ((S41.pow_prefix_pow b (by omega : d ≤ k)).isInfix.trans
      ((List.prefix_append U Z).isInfix.trans hsub))
  have hm : FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) ∈ T.Can i := by
    have e := T.can_mem i hi (FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r))
    rw [h7 i hi, T.ih6 i hi _ hA] at e
    exact e

  have e3 : score L (T.can i V) ≤ d-20 := by
    unfold V at hV ⊢
    rw [S41.invRev_pow] at hV ⊢
    exact line (rt_inv T h3 _ hb) hd hm hV
  have e4 := subword_bound T h7 h12 hi h3 (score L) (mono _) (two_sides hrot)
    (fun h => Packing.left hrot h) (fun h => Packing.right hrot h)
    (fun h => Packing.zero hrot le_rfl h) hA ((List.suffix_append U Z).isInfix.trans hsub)
  have e5 := product_bound T hi h3 (score L) (mono _) (cut hrot)
    (fun h => Packing.right hrot h) V Z
  have e6 := Packing.add L U Z
  rw [← he] at hbd ⊢
  refine ⟨V ++ Z, turn_conj T hb (V := (List.replicate d b).flatten)
    (by rw [← flatten_replicate_add, hk]) Z, ?_⟩
  change score L (U ++ Z) ≤ score L (T.can i Y) + 31 at hbd
  change score L (T.can i (V ++ Z)) + (k-d-82) ≤ score L (T.can i Y)
  omega

end Burnside253
