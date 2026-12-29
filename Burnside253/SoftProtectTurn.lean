-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectDetail

/-! A shape with literal first-return data and all three 10-free pieces
when the second multiplication absorbs the remainder. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect
variable {d₁ d₂ d₃ e₁ e₂ e₃ H B' : Wd m}
theorem tail_exact {D : RankData m} {K Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (Z <:+ Q ∨ ∃ Y, Z = Y++Q ∧ Y <:+ U ∧ Sec72.Free (roots D n) 10 Y ∧ Fits (roots D n) 20 Y) ∨
    (∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Z = P++R++Q) := by
  obtain ⟨s,hs,_,hz⟩ := tail
  rcases le_total Z.length Q.length with l|l
  · exact .inl (.inl (List.suffix_of_suffix_length_le hz (List.suffix_append _ _) l))
  obtain ⟨Y,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Q) hz l
  have sy : Y <:+ U := by
    obtain ⟨J,ej⟩ := hz
    rw [← List.append_assoc] at ej
    exact (show Y <:+ s from ⟨J,List.append_cancel_right ej⟩).trans hs
  by_cases bad : Sec72.Free (roots D n) 10 Y
  · refine .inl (.inr ⟨Y,rfl,sy,bad,?_⟩)
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩


theorem exact_type2 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (ordinary : U++invRev V=(List.replicate n a).flatten)
    {v₀ Y : Wd m} (p1 : (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y) :
    ExactSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_,.inr (.inl ⟨V,d₁,d₂,d₃,G,e₁,e₂,e₃,hv,cut,rfl,?_⟩),
    .inr (.inl ⟨_,_,_,_,_,_,_,_,_,_,rfl,ordinary,cut,p1⟩)⟩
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
  have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
  rcases hv with eq|eq
  · have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fr : FracPower (invRev a) V := ⟨n,pref.isInfix⟩
    refine .inl ⟨Sec72.fracPower_infix fr sub,?_⟩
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
    omega
  refine .inr ⟨⟨i,sub.trans ((show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix)⟩,?_⟩
  rw [eq,List.length_append,length_flatten_replicate]
  omega



theorem exact_tail {Y : Wd m} (pos : 1 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++(H++B)++Y) (tail : TurnTail n 10 a U Q Y)
    (cost : n*a.length < U.length + 20*a.length)
    (loss : SoftLoss T P U Q a L H B Y)
    (info : ∀ J, H≠[] → J≠[] → Y=J++Q → Type3Info T P U Q a L H J) :
    ExactSpans T pos P U Q a (T.can k (P++V++Q)) := by
  obtain ⟨left,fit⟩ : L <+: P ∧ Fits (nextRoots T pos).set 40 (H++B) := by
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,lp,cut,_⟩ := loss
    have f := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have g := grid_fit (one:=pos) (A:=B) ⟨_,_,_,te,.inr (.inr rfl)⟩
    exact ⟨⟨e++D₁,by rw [lp,List.append_assoc]⟩,
      (f.infix (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix).append g⟩
  have fs : Sec72.Free (nextRoots T pos).set 10 H ∧ Sec72.Free (nextRoots T pos).set 10 B := by
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,_,cut,_⟩ := loss
    refine ⟨?_,soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩⟩
    intro c hc sub
    exact soft_side (A:=D₃) (one:=pos) ⟨_,_,_,td,.inr (.inr rfl)⟩ _ hc
      (sub.trans (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix)
  rcases tail_exact pos rfl rt can occ pre large hv res tail with (s|⟨W,e,sw,free,f⟩)|⟨W,e,h⟩
  · obtain ⟨D,e⟩ := s
    exact ⟨L,H++B,Y,res,left,⟨D,e⟩,.of_fit (fit.mono (by decide)),
      .inr (.inr ⟨H,B,[],D,by simp,List.nil_suffix,e.symm,.inl rfl,cost,by simpa using loss⟩),
      .inr (.inr ⟨H,B,[],by simp,List.nil_suffix,fs.1,fs.2,soft_nil,by simp⟩)⟩
  · rw [← nextRoots_eq T (withRoots T) pos rfl] at f free
    exact ⟨L,H++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
      .of_fit ((fit.append f).mono (by decide)),
      .inr (.inr ⟨H,B,W,[],rfl,sw,by simp,.inr rfl,cost,by rw [←e];exact loss⟩),
      .inr (.inr ⟨H,B,W,rfl,sw,fs.1,fs.2,free,fun h1 h2 => ⟨rfl,info _ h1 h2 e⟩⟩)⟩
  · have f := remainder (D:=withRoots T) pos rfl rt pre small e
    rw [← nextRoots_eq T (withRoots T) pos rfl] at f
    have fw : FracPower a W := ⟨i,(show W <:+ U from ⟨_,e.symm⟩).isInfix.trans pre.isInfix⟩
    exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,.of_fit (f.mono (by decide)),
      .inl ⟨rfl,rfl,e,fw⟩,.inl ⟨rfl,rfl,fw⟩⟩

theorem detail_turn (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    ExactSpans T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · have large : 10*a.length ≤ U.length := by
      have := Nat.mul_le_mul_right a.length hn;omega
    rcases exact_cut hn rt can occ pre large hv with
      ⟨L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,cut,ordinary,v₀,Y₀,p1⟩ | ⟨L,H,B,Y,res,tail,price,loss,info⟩
    · exact exact_type2 hn rt can occ pre long small hv cut ordinary p1
    exact exact_tail pos rt can occ pre large hv small res tail price loss info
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
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have seam : Seam (nextRoots T pos) P V Q :=
    .inr ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,seam,
    .inl ⟨rfl,rfl,eq,⟨i,p.isInfix⟩⟩,.inl ⟨rfl,rfl,⟨i,p.isInfix⟩⟩⟩

end Protect
end Burnside253.Paths.Track


