-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Certificate

/-! Testing new relators by a single anchored insertion between two
bounded old canonical words. -/
namespace Burnside253.Action
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {Q : Type} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
variable {a W P S A : Wd m}

def Core (Y : Wd m) : Prop :=
  Y ∈ T.Can k ∧ Fits (roots D n) (n+41) Y

include hn sel in
theorem half_bound (ha : Selection.Root T k a)
    (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Core T D (T.can k P) := by
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  obtain ⟨A,hA,inc⟩ := ha.long
  have sub := hin.trans ((S41.pow_prefix_pow a (show n ≤ 10*n by omega)).isInfix.trans inc)
  apply subword_selected T D (by omega) sel hA sub (q := n+1) (by omega)
  let U := (setData T D).toTower
  have hnew : U.Rel (k+1) = Selection.nextRel T k := (setData_rel_succ T D).trans sel
  let L := towerLines U hn (selected_ih3 T D (by omega) sel)
    (RootOverlap.ofSelection U (by omega) hnew)
  have ha' : a ∈ Rt U (k+1) := by
    change (List.replicate n a).flatten ∈ U.Rel (k+1)
    rw [hnew,Selection.root_iff (by omega)]
    exact ha
  intro b hb u hu fu
  by_cases large : 11*min a.length b.length ≤ u.length
  · have ra : L.read a.length u := ⟨a,ha',rfl,n,hu.trans hin⟩
    have rb : L.read b.length u := ⟨b,by rw [rt_eq T D]; exact hb,rfl,fu⟩
    rw [← L.overlap ra rb large]
    have := hu.length_le
    omega
  · have := Nat.mul_le_mul_right b.length (show 22 ≤ n+1 by omega)
    omega

include hn sel in
theorem half_read {C : Chart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (ha : Selection.Root T k a) (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Readable C.ok P := by
  intro V h
  exact ok _ (half_bound T D hn sel ha (h.isInfix.trans hin) (by have := h.length_le; omega))

/- The long part of the relator survives literally, and the new left
context represents the original left context in the old quotient. -/
include hn sel in
theorem anchor (ha : Selection.Root T k a) (e : (List.replicate n a).flatten = P ++ S)
    (long : n*a.length ≤ 2*P.length+a.length) :
    ∃ B V X G Y : Wd m, P = B ++ V ++ X ∧ T.can k P = G ++ V ++ Y ∧
      T.toTower.cls k B = T.toTower.cls k G ∧
      (n-41)*a.length ≤ 2*V.length := by
  let U := (setData T D).toTower
  have h3 := selected_ih3 T D (by omega) sel
  have hnew : U.Rel (k+1) = Selection.nextRel T k := (setData_rel_succ T D).trans sel
  have ar : a ∈ Rt U (k+1) := by
    change (List.replicate n a).flatten ∈ U.Rel (k+1)
    rw [hnew,Selection.root_iff (by omega)]
    exact ha
  have pl := ha.prim.length_pos
  have big := Nat.mul_le_mul_right a.length hn
  have fP : FracPower a P := ⟨n,[],S,e.symm⟩
  have short {Z X : Wd m} (hZ : U.Free k Z) (sub : X <:+: Z) (px : X <:+: P) :
      X.length < 10*a.length :=
    Sec72.Free.bnd (rt_rot _ h3) ar ((tfree_iff _ _ _).mp hZ) X sub (S44.frac_infix fP px)
  obtain ⟨A,hA,inc⟩ := ha.long
  have sub : P <:+: A := (show P <+: (List.replicate n a).flatten from ⟨S,e.symm⟩).isInfix.trans
    ((S41.pow_prefix_pow a (show n ≤ 10*n by omega)).isInfix.trans inc)
  obtain ⟨L,Rr,eA⟩ := sub
  have can : A ∈ U.Can k := by rw [setData_Can_of_le T D le_rfl];exact hA
  have hs := U.sideFree_zero k h3
  obtain ⟨P₀,X,F,t,e₁,e₂⟩ := (setData T D).ih12 k le_rfl A (L++P) can ⟨Rr,eA⟩
  obtain ⟨fd,_,_⟩ := hs X [] F t
  rcases List.append_eq_append_iff.mp e₁ with ⟨M,ep,eu⟩|⟨Z,_,ed⟩
  · have cand : L ++ (M++F) ∈ U.Can k := by
      have h := U.can_mem k le_rfl (L++P)
      rw [e₂,ep,List.append_assoc] at h
      exact h
    obtain ⟨B,G,W,s,e₃,e₄⟩ := U.ih12_suffix (setData T D).ih7 (setData T D).ih12 (i := k)
      le_rfl cand (List.suffix_append _ _)
    obtain ⟨_,fb,_⟩ := hs [] B G s
    have df := U.triAt_cls t
    have bg := U.triAt_cls s
    rw [U.cls_nil,mul_one] at df
    rw [U.cls_nil,one_mul] at bg
    have eq : U.can k P = U.can k (M++F) := by
      apply (U.cls_eq_iff le_rfl).mp
      rw [eu,U.cls_append,U.cls_append,df]
    have xlen := short fd List.infix_rfl (show X <:+: P from ⟨M,[],by rw [eu,List.append_nil]⟩)
    have plen := congrArg List.length eu
    rw [List.length_append] at plen
    rcases List.append_eq_append_iff.mp e₃ with ⟨Z,eb,_⟩|⟨V,em,ew⟩
    · have := short fb ⟨[],Z,eb.symm⟩ (show M <:+: P from ⟨[],X,eu.symm⟩)
      omega
    · have blen := short fb List.infix_rfl (show B <:+: P from
        ⟨[],V++X,by rw [eu,em,List.nil_append,List.append_assoc]⟩)
      have hmv := congrArg List.length em
      rw [List.length_append] at hmv
      refine ⟨B,V,X,G,F,by rw [eu,em],?_,?_,by rw [Nat.sub_mul];omega⟩
      · rw [← setData_can_of_le T D le_rfl,eq,e₄,ew,List.append_assoc]
      · exact (T.toTower.cls_eq_iff le_rfl).mpr (by
          rw [← setData_can_of_le T D le_rfl]; exact (U.cls_eq_iff le_rfl).mp bg)
  · have := short fd (show P <:+: X from ⟨Z,[],by rw [List.append_nil,ed]⟩) List.infix_rfl
    omega

/-- F is unchanged by insertion of the inverse relator at an anchor
of at least (n-41)/2 periods between two words in the core. -/
def Anchored (C : Chart m Q) : Prop :=
  ∀ (G V Y Z b : Wd m), Selection.Root T k b →
    V <+: (List.replicate n b).flatten → (n-41)*b.length ≤ 2*V.length →
    Core T D (G++V++Y) → Core T D Z →
    T.can k (G ++ FreeGroup.invRev (List.replicate n b).flatten ++ V ++ Y) = Z →
    C.F (G++V++Y) = C.F Z

include hn sel in
theorem selected_split {C : Chart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : Anchored T D C)
    (ha : Selection.Root T k a) : C.Split (List.replicate n a).flatten := by
  let W := (List.replicate n a).flatten
  let P := W.take (W.length/2)
  let S := W.drop (W.length/2)
  have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
  have lens : n*a.length ≤ 2*P.length + a.length ∧
      2*P.length ≤ (n+1)*a.length ∧ 2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
    have := ha.prim.length_pos
    simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
      length_flatten_replicate,Nat.add_mul,one_mul]
    omega
  have hp : P <:+: (List.replicate n a).flatten := ⟨[],S,e.symm⟩
  have hs : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
    exact List.infix_append_left
  have hi := ha.inverse le_rfl
  refine ⟨P,S,e,half_read T D hn sel ok ha hp lens.2.1, half_read T D hn sel ok hi hs lens.2.2,?_⟩
  obtain ⟨B,V,X,G,Y,hP,hG,hB,hv⟩ := anchor T D hn sel ha e lens.1
  have hrot : V++X++S++B ∈ Selection.nextRel T k := by
    have w : W ∈ (setData T D).Rel (k+1) := by rw [setData_rel_succ,sel]; exact ⟨a,ha,rfl⟩
    have step := (selected_ih3 T D (by omega) sel).2.1 W w B.length
    have ew : W = B ++ (V++X++S) := by
      unfold W; rw [e,hP]; simp only [List.append_assoc]
    rw [ew,List.rotate_append_length_eq,setData_rel_succ,sel] at step
    exact step
  obtain ⟨b,hb,eb⟩ := hrot
  have eq : b.length = a.length := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    have r := congrArg List.length eb
    have q := congrArg List.length e
    rw [hP] at q
    simp only [List.length_append,length_flatten_replicate] at r q
    omega
  have hV : V <+: (List.replicate n b).flatten :=
    ⟨X++S++B, by rw [← eb];simp only [List.append_assoc]⟩
  have hc := half_bound T D hn sel ha hp lens.2.1
  rw [old P,old (FreeGroup.invRev S),hG]
  rw [hG] at hc
  apply turn G V Y _ b hb hV (by rw [eq]; exact hv) hc (half_bound T D hn sel hi hs lens.2.2)
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have tail : T.toTower.cls k V * T.toTower.cls k Y =
      T.toTower.cls k V * T.toTower.cls k X := by
    have h := T.toTower.cls_can le_rfl P
    rw [hG,hP] at h
    simp only [T.toTower.cls_append,hB,mul_assoc] at h
    exact mul_left_cancel h
  rw [← eb]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev,hB,mul_assoc,tail]
  group

end Burnside253.Action
