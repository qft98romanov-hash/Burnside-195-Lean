-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastBase

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L U R S X G Y B P V Q H : Wd m}

theorem Ready.no_overshoot (h : Ready T D L U R a S) (mix : Mix T) (pos : 2 ≤ n)
    (base : B++V++H = invRev S) (big : 11*a.length ≤ V.length)
    (root : Selection.Root T k b) (fr : FracPower b (P++V++Q))
    (old : X++P++(V++Q++Y) ∈ T.Can k)
    (cls : (setData T D).toTower.cls k L * (setData T D).toTower.cls k B =
          (setData T D).toTower.cls k (X++P)) :
    P.length < B.length + 2*a.length := by
  have r := h.root.inverse le_rfl
  have eq : B++V++(H++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,base,← FreeGroup.invRev_append,h.eq,S41.invRev_pow]
  obtain ⟨N,pref,_,_,_⟩ := align h.pos r root eq (by rw [FreeGroup.invRev_length];omega) fr
  by_contra! bad
  have le : 2 ≤ N := by
    have t := pref.length_le
    rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at t
    by_contra! small
    have := Nat.mul_le_mul_right a.length (show N ≤ 1 by omega)
    have := h.root.prim.length_pos
    omega
  have sub : (List.replicate 2 (invRev a)).flatten ++ B <:+ P := by
    refine List.suffix_of_suffix_length_le ?_ pref ?_
    · obtain ⟨F,hF⟩ := TowerFull.pow_suffix_le (a:=invRev a) le
      exact ⟨F,by rw [← List.append_assoc,hF]⟩
    · rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length];omega
  obtain ⟨C,ec⟩ := sub
  obtain ⟨F,hF⟩ : (List.replicate 2 a).flatten <+: U :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow a pos) ⟨S,h.eq⟩ (by
      rw [length_flatten_replicate];have := h.large;omega)
  obtain ⟨Z,z,t⟩ := r.long
  have tenZ : ten (invRev a) <:+: Z :=
    (S41.pow_prefix_pow _ (by omega : 10 ≤ 10*n)).isInfix.trans t
  have left : joinAt (invRev a) 2 (X++C) (B++V++Q++Y) ∈ T.Can k := by
    rw [← ec] at old
    simpa only [joinAt,List.append_assoc] using old
  have right : joinAt (invRev a) 2 (invRev R++invRev F) (invRev L) ∈ T.Can k := by
    have ok := T.invRev_mem_can le_rfl h.can
    rw [← hF] at ok
    simpa only [FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc,joinAt] using ok
  have nz := mix r.prim r.red r.fresh z tenZ left right
  rw [same_kernel (S:=(setData T D).Rel) (fun j hj => (setData_rel_of_le T D hj).symm)] at nz
  apply nz
  apply (Tower.cls_eq_one_iff (setData T D).toTower _ _).mp
  rw [←ec,←List.append_assoc,←List.append_assoc,Tower.cls_append] at cls
  have eql := mul_right_cancel cls
  rw [joinAt,Tower.cls_append,←eql,Tower.cls_invRev,mul_inv_cancel]

theorem Ready.margins8 (h : Ready T D L U R a S) (mix : Mix T)
    (pos : 2 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    P.length < d₂.length+2*a.length ∧ Q.length < e₁.length+2*a.length := by
  have big := (h.margins sel cut hp hq hm).2.2.2.2.1
  have corr : Corresponds T D L R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  constructor
  · obtain ⟨b,hb,f⟩ := hm.1
    refine h.no_overshoot (X:=X) (Y:=Y) mix pos cut.hv.symm big ((at_root sel h.pos).mp hb) f ?_ ?_
    · simpa only [List.append_assoc] using old
    · have et := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
  · have hr := h.mirror_edge sel
    have occ := reverse_occ h.pos sel hm
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at occ
    obtain ⟨b,hb,f⟩ := occ.1
    have res : (invRev Q).length < (invRev e₁).length+2*((invRev a).rotate S.length).length := by
      refine hr.no_overshoot (X:=invRev Y) (Y:=invRev X) (H:=invRev d₂) mix pos ?_ ?_
        ((at_root sel h.pos).mp hb) f ?_ ?_
      · simp only [cut.hv,FreeGroup.invRev_append,List.append_assoc]
      · simpa only [List.length_rotate,FreeGroup.invRev_length] using big
      · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl old
      · have et := (setData T D).toTower.triAt_cls (i:=k) cut.triE
        rw [← FreeGroup.invRev_append,←hq,cut.hR]
        simp only [Tower.cls_invRev,Tower.cls_append,←et,mul_inv_rev,mul_assoc]
    simpa only [List.length_rotate,FreeGroup.invRev_length] using res

theorem Ready.cost8 (h : Ready T D L U R a S) (mix : Mix T) (pos : 2 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    U.length+G.length+2 ≤ n*a.length+4*a.length := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := g
  obtain ⟨x,y⟩ := h.margins8 mix pos sel cut hp hq hm
  have size := congrArg List.length h.eq
  have e := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size e ⊢
  omega

theorem Square.Side.cost8 {p : ℕ} {A B : Wd m} {I J : Square.Span}
    (h : Square.Side T D p A B I J) (mix : Mix T) (pos : 2 ≤ n)
    (sel : D.Rel = Selection.nextRel T k) :
    I.width+J.width+2 ≤ n*p+4*p := by
  obtain ⟨_,_,_,_,_,_,_,_,t,g,rfl,_,_,_,_,u,w⟩ := h
  rw [u,w]; exact t.cost8 mix pos sel g
end Burnside253.Paths
