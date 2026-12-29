-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridSpans

/-! Record the exact endpoints of the type-two seam. The maximal
extension follows the proof of WindowTurn.residual_seam. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {d₁ d₂ d₃ e₁ e₂ e₃ S : Wd m} {D' : RankData m}
theorem grid_residual (hn : 150 ≤ n) (sel : D'.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D').toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D').toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    Seam (nextRoots T (by omega)) L (d₃++G++e₃) R := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D').toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D').toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  rw [← setData_Can_of_le T D' le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D' pos sel) hm
    ((at_root sel pos).mpr (rt.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  rw [← nextRoots_eq T D' pos sel] at ld re
  refine .inr ⟨d₃,G,e₃,rfl,ld,re,
      z,X.length,X.length+(A++G++B).length,cz,?_,?_,?_,by rwa [per],?_⟩
  · have word : L++(d₃++G++e₃)++R = X++(A++G++B)++Y := by
      rw [← List.append_assoc L (d₃++G),List.append_assoc _ e₃ R,hq,← List.append_assoc L d₃,hp]
      simp only [List.append_assoc]
    rw [word];exact run
  · have := congrArg List.length hp
    simp only [List.length_append] at this
    omega
  · have := congrArg List.length hp
    simp only [List.length_append] at this ⊢
    omega
  · simp only [List.length_append]
    omega



theorem grid_fit (h : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Side A) :
    Fits (nextRoots T one).set 20 A := by
  rw [nextRoots_eq T (withRoots T) one rfl]
  exact side_fit one rfl h

theorem grid_type2 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R) :
    GridSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_,d₃,G,e₃,rfl,
    NoRigid.side ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩,?_,
    NoRigid.side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩,
    fun _ => ⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
    fun _ => ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,?_,?_⟩
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · rcases le_total (11*a.length) G.length with len|len
      · have e : V = invRev (invRev V) := FreeGroup.invRev_invRev.symm
        rw [e] at cut
        exact grid_residual hn sel rt can occ long eq cut len
      have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      have mid : Fits (nextRoots T pos).set 22 G := by
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) G from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      exact .of_three ld mid re
    have mid := (remainder pos sel rt pre small eq).infix sub
    rw [← nextRoots_eq T (withRoots T) pos sel] at mid
    exact .of_three ld mid re
  · have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
    rcases hv with eq|eq
    · have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      intro Z
      exact NoRigid.periodic (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
        ⟨n,sub.trans pref.isInfix⟩
    intro Z
    exact NoRigid.periodic (show a ∈ (nextRoots T pos).set from rt)
      ⟨i,sub.trans ((show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix)⟩
  swap
  · intro far
    rcases hv with eq|eq
    swap
    · rw [eq,List.length_append,length_flatten_replicate] at far
      omega
    have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er
    exact ⟨⟨d₁,cut.hL,grid_fit ⟨_,_,_,cut.triD,.inl rfl⟩⟩,
      ⟨e₂,cut.hR,grid_fit ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩⟩,
      ld,re,Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left),
      by omega⟩
  intro narrow
  rcases hv with eq|eq
  · have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    have l := grid_fit (one:=pos) (A:=d₂) ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have r := grid_fit (one:=pos) (A:=e₁) ⟨_,_,_,cut.triE,.inl rfl⟩
    rw [cut.hv] at fr
    have dl := l _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr (List.infix_append_left.trans List.infix_append_left))
    have er := r _ (rt.inverse le_rfl) _ (List.infix_refl _)
      (Sec72.fracPower_infix fr List.infix_append_right)
    have mid := narrow _ (rt.inverse le_rfl) G
      (List.infix_append_right.trans List.infix_append_left)
      (Sec72.fracPower_infix fr (List.infix_append_right.trans List.infix_append_left))
    have len := congrArg List.length eq
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,cut.hv,
      List.length_append,List.length_append] at len
    rw [FreeGroup.invRev_length] at dl er mid
    omega
  rw [eq,List.length_append,length_flatten_replicate]
  omega

end Burnside253.Paths.Track

