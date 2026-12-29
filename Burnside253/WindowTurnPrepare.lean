-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnForms

/-! Preparation of a single exceptionally long maximal reading. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}

theorem complement (n : ℕ) (pre : U <+: (List.replicate i a).flatten) :
    ∃ V, TurnCompl n a U V := by
  rcases le_total U.length (List.replicate n a).flatten.length with l|l
  · obtain ⟨S,e⟩ := S44b.prefix_pow_comparable pre (List.prefix_refl _) l
    exact ⟨invRev S,.inl (by rw [FreeGroup.invRev_invRev,e])⟩
  obtain ⟨V,e⟩ := S44b.prefix_pow_comparable (List.prefix_refl _) pre l
  exact ⟨V,.inr e.symm⟩

theorem turn_class (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (hv : TurnCompl n a U V) :
    (setData T D).toTower.cls (k+1) (T.can k (P++V++Q)) =
      (setData T D).toTower.cls (k+1) (P++U++Q) := by
  let Z := (setData T D).toTower
  have old (W : Wd m) : Z.cls (k+1) (T.can k W) = Z.cls (k+1) W :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  have e : Z.cls (k+1) (List.replicate n a).flatten = 1 := by
    apply (Z.cls_eq_one_iff _ _).mpr
    have h : (List.replicate n a).flatten ∈ Z.Rel (k+1) := by
      rw [show Z.Rel (k+1) = Selection.nextRel T k from (setData_rel_succ T D).trans sel]
      exact ⟨a,rt,rfl⟩
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,h⟩)
  rw [T.can_turn_eq le_rfl hv,← S41.invRev_pow,old]
  simp only [Tower.cls_append,Tower.cls_invRev,e,inv_one,mul_one]
  rfl

/-- Full dichotomy. The short middle can only be necessary when less
than 31 periods remain before the defining power. -/
theorem prepare_of_compl (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (hv : TurnCompl n a U V) :
    Strip T D 86 (T.can k (P++V++Q)) ∨
    (n*a.length+2 < U.length+31*a.length ∧ U.length < n*a.length+11*a.length ∧
      Renew D n P Q (T.can k (P++V++Q))) := by
  have hp := rt.prim.length_pos
  have large : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  rcases le_or_gt (U.length+31*a.length) (n*a.length+2) with room|room
  · left
    rcases hv with eq|eq
    · have h : Ready T D P U Q a (invRev V) := ⟨can,rt,occ,eq,by omega,room⟩
      obtain ⟨X,G,Y,turn⟩ := h.exists_corresponding sel
      have res := turn.result
      rw [FreeGroup.invRev_invRev] at res
      rw [res]
      exact (ready sel h turn left right long (by omega)).1
    · rw [eq,List.length_append,length_flatten_replicate] at room
      omega
  rcases lt_or_ge U.length (n*a.length + 11*a.length) with small|big
  · exact (forms hn sel rt can occ pre long left right small.le hv).imp_right
      fun r => ⟨room,small,r⟩
  left
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  obtain ⟨⟨old,fit⟩,_⟩ := erase hn sel rt can occ p (by omega) (by omega) left right
  rw [T.ih6 k le_rfl _ old]
  exact ⟨old,fit.mono (by omega)⟩

theorem prepare (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q) :
    ∃ V X, TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧ X ∈ T.Can k ∧
      (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++U++Q) ∧
      (Strip T D 86 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ Renew D n P Q X)) := by
  obtain ⟨V,hv⟩ := complement n pre
  exact ⟨V,_,hv,rfl,T.toTower.can_mem k le_rfl _,turn_class sel rt hv,
    prepare_of_compl hn sel rt can occ pre long upper left right hv⟩

end Burnside253.Paths.WindowTurn
