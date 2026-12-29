-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.InsideStep

/-! # Finite witnesses for the two rows
Ten consecutive suffix pairs suffice, in either orientation. -/
namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

def Witness (i : ℕ) (a : Wd m) : Prop :=
  ∃ (Y X : Wd m), Conj (relN T.Rel i) a Y ∧ X ∈ T.Can i ∧
    (List.replicate 10 Y).flatten <:+: X

theorem stabilize (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : (i : ℕ∞) ≤ R) {a : Wd m}
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel i) (hw : Witness T i a) :
    ∃ (Y : Wd m) (s : ℕ) (P Q : Wd m), FreeGroup.mk Y ^ n ∉ relN T.Rel i ∧
      ∀ M, s ≤ M → T.can i (List.replicate M a).flatten =
        P ++ (List.replicate (M-s) Y).flatten ++ Q := by
  obtain ⟨Y,X,hc,hX,L,U,rfl⟩ := hw
  have hY : FreeGroup.mk Y ^ n ∉ relN T.Rel i :=
    fun h => hne (conj_pow_mem hc h)
  obtain ⟨ρ,l,hρ,hl,e⟩ := S41.exists_primitive_root _ Y le_rfl (ne_nil_of_pow_not_mem hY)
  have rel : ∀ j, j ≤ i → (List.replicate n ρ).flatten ∉ T.Rel j := by
    intro j hj h
    apply hY
    rw [e]
    exact pow_mem_of_root hj h
  have ten := Nat.le_mul_of_pos_right 10 hl
  rw [e,S41.pow_mul,show 10*l=10+(10*l-10) by omega,flatten_replicate_add] at hX
  have can : L ++ (List.replicate 10 ρ).flatten ++
      ((List.replicate (10*l-10) ρ).flatten ++ U) ∈ T.Can i := by
    simpa only [List.append_assoc] using hX
  have red : FreeGroup.IsReduced (ρ ++ ρ) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi can).infix
      ((S41.pow_prefix_pow ρ (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append _ _ _))
  obtain ⟨j,W,Z,st⟩ := stab T h7 h11 h12 hi hρ red rel can [] []
  have sh : ∀ M, j ≤ M → T.can i (List.replicate M ρ).flatten =
      W ++ (List.replicate (M-j) ρ).flatten ++ Z := by
    intro M hM
    simpa only [Nat.add_sub_of_le hM,List.nil_append,List.append_nil] using st (M-j)
  obtain ⟨W',he⟩ := shape_along_multiples (T.can i) le_rfl sh hl
  rw [← e] at he
  obtain ⟨s,P,Q,out⟩ := shape_of_conj T h7 h11 h12 hi he hY hc
  exact ⟨Y,s,P,Q,hY,out⟩


private theorem stretch {C : ℕ → Wd m} {P Y : Wd m} {Q : ℕ → Wd m}
    (pairs : ∀ j, j < 10 → C j = P ++ Q j ∧ C (j+1) = (P++Y) ++ Q j) :
    (List.replicate 10 Y).flatten <:+: C 10 := by
  have eq : ∀ j, j < 10 → Q j = (List.replicate j Y).flatten ++ Q 0 := by
    intro j h
    induction j with
    | zero => simp
    | succ j ih =>
      have e := (pairs (j+1) h).1.symm.trans (pairs j (by omega)).2
      rw [List.append_assoc] at e
      rw [List.append_cancel_left e, ih (by omega), List.replicate_succ, List.flatten_cons,
        List.append_assoc]
  refine ⟨P,Q 0,?_⟩
  have e := (pairs 9 (by decide)).2
  rw [eq 9 (by decide)] at e
  rw [show 10=9+1 from rfl, e, List.replicate_succ,List.flatten_cons]
  simp only [List.append_assoc]

theorem witness_of_pairs (h7 : T.H7) (hi : (i : ℕ∞) ≤ R) {a P P' : Wd m}
    {Q C : ℕ → Wd m} (can : ∀ j, j ≤ 10 → C j ∈ T.Can i)
    (val : T.cls i (C 1) = T.cls i a * T.cls i (C 0))
    (pairs : ∀ j, j < 10 → C j = P ++ Q j ∧ C (j+1) = P' ++ Q j) :
    Witness T i a := by
  have p := pairs 0 (by decide)
  rw [p.1,p.2,T.cls_append,T.cls_append,← mul_assoc] at val
  have e := mul_right_cancel val
  rcases List.append_eq_append_iff.mp ((pairs 1 (by decide)).1.symm.trans p.2)
    with ⟨Y,u,_⟩|⟨Y,u,_⟩
  · subst P'
    refine ⟨Y,C 10,conj_of_quot (FreeGroup.mk P)⁻¹ ?_,can _ le_rfl,stretch pairs⟩
    rw [map_inv]
    change T.cls i Y = (T.cls i P)⁻¹ * T.cls i a * (T.cls i P)⁻¹⁻¹
    rw [T.cls_append] at e
    rw [inv_inv,mul_assoc,← e,inv_mul_cancel_left]
  · subst P
    let A := fun j => C (10-j)
    let B := fun j => Q (9-j)
    have rev : ∀ j, j < 10 → A j = P' ++ B j ∧ A (j+1) = (P'++Y) ++ B j := by
      intro j hj
      unfold A B
      rw [show 10-j=9-j+1 by omega,show 10-(j+1)=9-j by omega]
      exact (pairs (9-j) (by omega)).symm
    have occ : (List.replicate 10 Y).flatten <:+: C 0 := stretch rev
    refine ⟨FreeGroup.invRev Y,FreeGroup.invRev (C 0),conj_of_quot (FreeGroup.mk P')⁻¹ ?_,
      T.invRev_mem_can h7 hi (can 0 (by decide)),?_⟩
    · rw [map_inv]
      change T.cls i (FreeGroup.invRev Y) = (T.cls i P')⁻¹ * T.cls i a * (T.cls i P')⁻¹⁻¹
      rw [T.cls_append,← mul_assoc] at e
      rw [T.cls_invRev, inv_inv,mul_assoc,eq_mul_inv_of_mul_eq e.symm]
      group
    · obtain ⟨L,U,he⟩ := occ
      refine ⟨FreeGroup.invRev U,FreeGroup.invRev L,?_⟩
      rw [← he,FreeGroup.invRev_append,FreeGroup.invRev_append,invRev_flatten_replicate,
        List.append_assoc]


/-- Only eleven values of the new canonical map (at some starting
index s) and ten consecutive common-suffix pairs are requested. -/
def TenPairs (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ j, j < 10 →
      T.can (i+1) (L ++ (List.replicate (s+j) a).flatten ++ U) = P ++ Q j ∧
      T.can (i+1) (L ++ (List.replicate (s+(j+1)) a).flatten ++ U) = P' ++ Q j

theorem ten_iff_rows (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) : TenPairs T i k ↔ Rows T i k := by
  constructor
  · intro ten a L U ha hne f
    obtain ⟨P,P',Q,s,hs,pairs⟩ := ten a L U ha hne f
    let C := fun j => T.can (i+1) (L ++ (List.replicate (s+j) a).flatten ++ U)
    have e (j : ℕ) : T.cls (i+1) (C j) = T.cls (i+1) a ^ (s+j+20) := by
      unfold C
      rw [← (f (s+j) (by omega)).1,← T.can_succ i hi,T.cls_can hi,T.cls_pow]
    have v : T.cls (i+1) (C 1) = T.cls (i+1) a * T.cls (i+1) (C 0) := by
      rw [e,e,show s+1+20=s+0+20+1 by omega,pow_succ']
    have w := witness_of_pairs T h7 hi (fun j _ => T.can_mem _ hi _) v pairs
    obtain ⟨Y,r,H,V,hY,h⟩ := stabilize T h7 h11 h12 hi hne w
    obtain ⟨t,A,B,out⟩ := context_shape T h7 h11 h12 hi h hY L U
    refine ⟨A,A++Y,fun M => (List.replicate (M-t) Y).flatten ++ B,
      max 10 t, Nat.le_max_left _ _, ?_⟩
    intro M hM
    constructor
    · rw [out _ (by omega),List.append_assoc]
    · rw [out _ (by omega),show M+1-t=(M-t)+1 by omega,List.replicate_succ,
        List.flatten_cons]
      simp only [List.append_assoc]
  · intro rows a L U ha hne f
    obtain ⟨P,P',Q,s,hs,pairs⟩ := rows a L U ha hne f
    exact ⟨P,P',fun j => Q (s+j),s,hs,fun j _ => pairs (s+j) (by omega)⟩

variable {T} {D : RankData m}

theorem ten_iff_period (p : Step.Parameters n k d)
    (U : TowerFull m n 10 0 (i : ℕ∞)) (h : Step.Through12 U D) :
    TenPairs (setData U D).toTower i k ↔ IH13At (setData U D).toTower (i+1) := by
  let V := Step.partialTower (le_trans (by decide) p.lower) U D h
  exact (ten_iff_rows V.toTower V.h7 V.h11 V.h12 le_rfl).trans (iff_period p U D h)

def LocalTen (n k : ℕ) : Prop :=
  ∀ (j : ℕ) (U : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo U (j+1) → ∃ D, Step.Through12 U D ∧
      TenPairs (setData U D).toTower (j+1) k

theorem from_ten (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : LocalTen n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply odd_family (by omega) ho
  intro j U sel
  obtain ⟨D,H,r⟩ := h j U sel
  let V := Step.partialTower (by omega) U D H
  exact ⟨D,H,(ten_iff_rows V.toTower V.h7 V.h11 V.h12 le_rfl).mp r⟩

theorem ten235 (h : LocalTen 235 159) : Infinite (Burnside 2 235) :=
  from_ten (by decide) (by decide) h

theorem ten233 (h : LocalTen 233 158) : Infinite (Burnside 2 233) :=
  from_ten (by decide) (by decide) h

theorem ten231 (h : LocalTen 231 157) : Infinite (Burnside 2 231) :=
  from_ten (by decide) (by decide) h


/-- A single occurrence somewhere in the new language is another way
to formulate the remaining goal. The witnessing word need not be a
canonical form of one of the given powers. -/
def Occurs (T : Tower m n 10 0 R) (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    Witness T (i+1) a

theorem occurrence_iff_period (p : Step.Parameters n k d)
    (U : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m) (H : Step.Through12 U D) :
    Occurs (setData U D).toTower i k ↔ IH13At (setData U D).toTower (i+1) := by
  let V := Step.partialTower (le_trans (by decide) p.lower) U D H
  constructor
  · intro occ
    apply (iff_period p U D H).mp
    intro a L Z ha hne f
    obtain ⟨Y,r,A,B,hY,h⟩ := stabilize V.toTower V.h7 V.h11 V.h12 le_rfl hne
      (occ a L Z ha hne f)
    obtain ⟨t,P,Q,out⟩ := context_shape V.toTower V.h7 V.h11 V.h12 le_rfl h hY L Z
    refine ⟨P,P++Y,fun M => (List.replicate (M-t) Y).flatten ++ Q,
      max 10 t, Nat.le_max_left _ _, ?_⟩
    intro M hM
    constructor
    · exact (out _ (by omega)).trans (List.append_assoc _ _ _)
    · have e := out (M+1) (by omega)
      conv at e => rhs; rw [show M+1-t=(M-t)+1 by omega,List.replicate_succ,List.flatten_cons]
      exact e.trans (by simp only [List.append_assoc])
  · intro h13 a _ _ _ hne _
    obtain ⟨K,M,W,Z,Y,le,shape,hc⟩ := h13 a hne
    refine ⟨Y,_,hc,V.toTower.can_mem (i+1) le_rfl (List.replicate (M+10) a).flatten,
      W ++ (List.replicate (M-K) Y).flatten,Z,?_⟩
    have e := shape (M+10) (by omega)
    conv at e => rhs; rw [show M+10-K=M-K+10 by omega,flatten_replicate_add]
    exact (by simp only [List.append_assoc] at e ⊢; exact e.symm)

end Burnside253.Inside

