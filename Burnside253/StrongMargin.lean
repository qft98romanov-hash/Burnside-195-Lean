-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongCap
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q J I : Wd m}

private theorem single_mark (r : Ready T (withRoots T) F H R a S)
    (ip : I <+: H) (old : X++invRev I++Y ∈ T.Can k)
    (no : ∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k)
    (cls : (setData T (withRoots T)).toTower.cls k F =
      (setData T (withRoots T)).toTower.cls k (X++invRev I)) : False := by
  obtain ⟨J,hJ⟩ := ip
  have left : F++I++(J++R) ∈ T.Can k := by
    have a := r.can
    rw [←hJ] at a
    simpa only [List.append_assoc] using a
  have right : invRev Y++I++invRev X ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using T.invRev_mem_can le_rfl old
  have nz := no left right
  rw [same_kernel (S:=(setData T (withRoots T)).Rel) (fun j hj => (setData_rel_of_le T _ hj).symm)] at nz
  apply nz
  apply (Tower.cls_eq_one_iff (setData T (withRoots T)).toTower _ _).mp
  simp only [Tower.cls_append,cls,Tower.cls_invRev]
  group

set_option maxHeartbeats 1300000 in
theorem OneCap.margins (h : OneCap T a) (mix : Mix T) (lb : 195 ≤ n)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (r : Ready T (withRoots T) F H R a S)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃=X++P) (hq : e₃++R'=Q++Y)
    (hm : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    P.length < d₂.length+a.length := by
  have bound := (r.margins8 mix (by omega) rfl cut hp hq hm).1
  by_contra! bad
  obtain ⟨a₀,h₀,fr₀⟩ := hm.1
  have big := (r.margins rfl cut hp hq hm).2.2.2.2.1
  have eq : d₂++V++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,←cut.hv,← FreeGroup.invRev_append,r.eq,S41.invRev_pow]
  obtain ⟨N,pre,_,_,_⟩ := align r.pos (r.root.inverse le_rfl) ((at_root rfl r.pos).mp h₀)
    eq (by rw [FreeGroup.invRev_length];omega) fr₀
  obtain ⟨Z,hZ⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) pre (by omega : d₂.length ≤ P.length)
  obtain ⟨U,hU⟩ := pre
  rw [←hZ,←List.append_assoc] at hU
  let I := invRev Z
  have i0 : I <+: (List.replicate N a).flatten := by
    have e := congrArg invRev (List.append_cancel_right hU)
    rw [FreeGroup.invRev_append,←S41.invRev_pow,FreeGroup.invRev_invRev] at e
    exact ⟨invRev U,e⟩
  have pd := congrArg List.length hZ
  rw [List.length_append] at pd
  have len : I.length=Z.length := FreeGroup.invRev_length
  have ih : I <+: H := S44b.prefix_pow_comparable i0 ⟨S,r.eq⟩
    (by have a := r.large;omega)
  have ip : I <+: (List.replicate n a).flatten := ih.trans ⟨S,r.eq⟩
  have root : a <+: I := List.prefix_of_prefix_length_le (by
    have := S41.pow_prefix_pow a r.pos
    rwa [S41.pow_one] at this) ip (by omega)
  have corr : Corresponds T (withRoots T) F R S X (P++V++Q) Y :=
    ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩
  have old : X++(P++V++Q)++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  have eqz : invRev I=Z := FreeGroup.invRev_invRev
  have mark : X++invRev I++(d₂++V++Q++Y) ∈ T.Can k := by
    rw [←hZ] at old
    simpa only [eqz,List.append_assoc] using old
  refine single_mark r ih mark (h root) ?_
  have ass : (setData T (withRoots T)).toTower.cls k F *
      (setData T (withRoots T)).toTower.cls k d₂ =
      (setData T (withRoots T)).toTower.cls k (X++P) := by
    have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
    rw [←hp,cut.hL,Tower.cls_append,Tower.cls_append,←et,mul_assoc]
  rw [←hZ,←List.append_assoc,Tower.cls_append] at ass
  rw [eqz]
  exact mul_right_cancel ass
#print axioms OneCap.margins
end Burnside253.Paths.WindowTurn
