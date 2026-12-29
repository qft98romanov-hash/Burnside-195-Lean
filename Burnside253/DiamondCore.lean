-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Reversal

/-! # Two commuting insertions, including overlapping source readings

The left insertion is based at the beginning of its reading, the
right insertion at the end. Their actions on the old quotient are
multiplication on opposite sides. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W U' R' S' P' V' W' A B M : Wd m}

namespace Diamond

theorem atStart (ha : Selection.Root T k a) (ha' : Selection.Root T k a')
    (whole : U++S = (List.replicate n a).flatten)
    (whole' : U'++S' = (List.replicate n a').flatten)
    (len : 11*a.length ≤ U.length) (keep : U.take (11*a.length) <+: U') :
    U++S = U'++S' := by
  have pre : U.take (11*a.length) <+: (List.replicate n a).flatten :=
    (List.take_prefix _ _).trans ⟨S,whole⟩
  have pre' : U.take (11*a.length) <+: (List.replicate n a').flatten :=
    keep.trans ⟨S',whole'⟩
  rw [whole,whole',coincident ha ha' pre pre' (by rw [List.length_take];omega)]

/-- The phase at the right endpoint is the rotation through V.length.
Its inverse begins with the inverse of any retained suffix of V. -/
theorem atEnd (hn : 1 ≤ n) (hb : Selection.Root T k b) (hb' : Selection.Root T k b')
    (whole : V++W = (List.replicate n b).flatten)
    (whole' : V'++W' = (List.replicate n b').flatten)
    (len : 11*b.length ≤ V.length) (keep : V.drop (V.length-11*b.length) <:+ V') :
    W++V = W'++V' := by
  have phase {v w c : Wd m} (hc : Selection.Root T k c)
      (e : v++w = (List.replicate n c).flatten) :
      FreeGroup.invRev (w++v) =
        (List.replicate n (FreeGroup.invRev (c.rotate v.length))).flatten := by
    rw [← S41.invRev_pow,← L515.pow_rotate hc.prim.length_pos,← e,
      List.rotate_append_length_eq]
  have eq := phase hb whole
  have eq' := phase hb' whole'
  let Z := V.drop (V.length-11*b.length)
  have pre : FreeGroup.invRev Z <+:
      (List.replicate n (FreeGroup.invRev (b.rotate V.length))).flatten := by
    rw [← eq]
    exact prefix_invRev_of_suffix ((List.drop_suffix _ _).trans (List.suffix_append _ _))
  have pre' : FreeGroup.invRev Z <+:
      (List.replicate n (FreeGroup.invRev (b'.rotate V'.length))).flatten := by
    rw [← eq']
    exact prefix_invRev_of_suffix (keep.trans (List.suffix_append _ _))
  have same := coincident ((hb.rotate hn le_rfl V.length).inverse le_rfl)
    ((hb'.rotate hn le_rfl V'.length).inverse le_rfl) pre pre'
    (by unfold Z;rw [FreeGroup.invRev_length,List.length_rotate,FreeGroup.invRev_length,
      List.length_drop];omega)
  rw [same] at eq
  have h := congrArg FreeGroup.invRev (eq.trans eq'.symm)
  simpa only [FreeGroup.invRev_invRev] using h

theorem leftClass (T : TowerFull m n 10 0 (k : ℕ∞))
    (L U R S : Wd m) :
    T.toTower.cls k (T.can k (L++FreeGroup.invRev S++R)) =
      (T.toTower.cls k L * (T.toTower.cls k (U++S))⁻¹ * (T.toTower.cls k L)⁻¹) *
        T.toTower.cls k (L++U++R) := by
  rw [T.toTower.cls_can le_rfl]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem rightClass (T : TowerFull m n 10 0 (k : ℕ∞))
    (P V Q W : Wd m) :
    T.toTower.cls k (T.can k (P++FreeGroup.invRev W++Q)) =
      T.toTower.cls k (P++V++Q) *
        ((T.toTower.cls k Q)⁻¹ * (T.toTower.cls k (W++V))⁻¹ * T.toTower.cls k Q) := by
  rw [T.toTower.cls_can le_rfl]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem commute (same : L++U++R = P++V++Q)
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (left : U++S = U'++S') (right : W++V = W'++V') :
    T.can k (P'++FreeGroup.invRev W'++Q) = T.can k (L++FreeGroup.invRev S'++R') := by
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have e := rightClass T P' V' Q W'
  have f := leftClass T L U' R' S'
  rw [← afterLeft,← right,leftClass T L U R S,same] at e
  rw [← afterRight,← left,rightClass T P V Q W] at f
  rw [T.toTower.cls_can le_rfl] at e f
  exact e.trans ((mul_assoc _ _ _).trans f.symm)

end Diamond
