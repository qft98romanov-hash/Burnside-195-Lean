-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectTurn
import Burnside253.NextSeam201
import Burnside253.FastAlign

namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z U M V : Wd m}

theorem DetailedShape.splitCenter (h : DetailedShape T one X Z U M V) :
    SplitCenter (nextRoots T one) M := by
  have free : ∀ A, Sec72.Free (nextRoots T one).set 10 A → Fits (nextRoots T one).set 20 A := by
    intro A f b hb W sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate hb f W sub fr
    omega
  have nil : Fits (nextRoots T one).set 20 [] := by
    intro b hb W sub fr
    have := sub.length_le
    simp only [List.length_nil] at this
    omega
  rcases h with f|⟨P,x,E,y,Q,a,i,_,_,_,rt,_,_,_,_,detail⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inl (free _ f)⟩
  rcases detail with ⟨_,_,fr⟩|⟨v,d₁,d₂,d₃,G,e₁,e₂,e₃,v₀,Y,eq,comp,cut,_⟩|
      ⟨H,E,Y,eq,_,f₁,f₂,f₃,_⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inr ⟨a,rt,fr⟩⟩
  · have ld := side_fit (T:=T) (D:=withRoots T) one rfl ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have re := side_fit (T:=T) (D:=withRoots T) one rfl ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    rw [← nextRoots_eq T (withRoots T) one rfl] at ld re
    refine ⟨d₃,G,e₃,eq,ld,re,.inr ⟨invRev a,rt.inverse le_rfl,?_⟩⟩
    exact ⟨n,d₂,e₁++invRev (x++E++y),by
      rw [← S41.invRev_pow,← comp];conv_rhs => rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,cut.hv,List.append_assoc _ e₁]⟩
  · exact ⟨H,E,Y,eq,free _ f₁,free _ f₃,.inl (free _ f₂)⟩

end Burnside253.Paths.Track.Protect

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R A G B b : Wd m}

theorem OneGuard.clear (fa : Fits (nextRoots T one).set 20 A)
    (fb : Fits (nextRoots T one).set 20 B)
    (hb : b ∈ (nextRoots T one).set) (fr : FracPower b G)
    (len : G.length ≤ 11*b.length)
    (guard : OneGuard (nextRoots T one) (L++A) G b.length) :
    ClearCross (nextRoots T one) L (A++G++B) R := by
  intro x s t a cx rx l r clean lo hi
  obtain ⟨g,h⟩ := center_ten fa fb cx rx l r lo hi
  obtain ⟨z,rd⟩ := (frac_iff hb.prim (L++A) G (B++R)).mp fr
  let y := lineOf b hb.prim z
  have cy : (nextRoots T one).family.current y := ⟨b,hb,z,rfl⟩
  have ry : Reads (L++(A++G++B)++R) y (L.length+A.length) (L.length+A.length+G.length) := by
    simpa only [List.length_append,List.append_assoc] using rd
  have agr := rx.common ry (l:=a+40*x.p) (r:=a+50*x.p)
    (by omega) (by omega) (by omega) (by omega)
  have xy : x=y := by
    by_contra ne
    exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 40).mpr clean)
  subst x
  have per : y.p = b.length := rfl
  let U := L++A
  let J := U.take s
  let X := U.drop s
  have e : J++X = U := List.take_append_drop _ _
  have sx : J.length=s := by
    rw [show J=U.take s from rfl,List.length_take,show U=L++A from rfl,List.length_append]
    omega
  have size := congrArg List.length e
  simp only [U,List.length_append] at size
  have fr' : FracPower b (X++G) := by
    refine (frac_iff hb.prim J _ (B++R)).mpr ⟨z,?_⟩
    rw [← List.append_assoc J X G,e,List.length_append,← Nat.add_assoc,← List.length_append,e]
    have run : Run (U++G++(B++R)) y s t := by
      simpa only [U,List.append_assoc] using rx
    simp only [U,List.length_append] at run ⊢
    refine ⟨by omega,?_,?_⟩
    · have := run.bound
      simp only [List.length_append] at this ⊢
      omega
    · intro i lo hi
      exact run.at_pos i (by omega) (by omega)
  have := guard (by omega) b hb rfl X ⟨J,e⟩ fr'
  omega

end Burnside253.Paths.WindowTurn

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect
variable {d₁ d₂ d₃ e₁ e₂ e₃ H B' : Wd m}
theorem clear_turn (mix : Mix T) (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    ClearSpans (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · have large : 10*a.length ≤ U.length := by
      have := Nat.mul_le_mul_right a.length hn;omega
    rcases exact_cut hn rt can occ pre large hv with
      ⟨L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,cut,ordinary,v₀,Y₀,p1⟩ | ⟨L,H,B,Y,res,tail,price,loss,info⟩

    · have res := cut.hres
      change (setData T (withRoots T)).can k _ = _ at res
      rw [setData_can_of_le T (withRoots T) le_rfl] at res
      refine ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
        ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,?_⟩
      have ld := grid_fit (one:=pos) (A:=d₃) ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
      have re := grid_fit (one:=pos) (A:=e₃) ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
      have sub : G <:+: V := ⟨d₂,e₁,cut.hv.symm⟩
      have pref : V <+: (List.replicate n (invRev a)).flatten :=
        ⟨invRev U,by rw [← S41.invRev_pow,← ordinary,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
      have vv : V = invRev (invRev V) := FreeGroup.invRev_invRev.symm
      rw [vv] at cut
      rcases le_total (11*a.length) G.length with len|len
      · exact (residual_wide (b:=76) (.inr ⟨mix,le_rfl⟩) hn sel rt can occ long ordinary cut len).clear
      have gd := (guard_one pos rt can occ ordinary large cut).1
      rw [← FreeGroup.invRev_length (L₁:=a)] at gd
      exact gd.clear ld re (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
        ⟨n,sub.trans pref.isInfix⟩ (by rw [FreeGroup.invRev_length];omega)
    obtain ⟨D₁,D₂,D₃,E₁,E₂,e,t,td,te,lp,cut,_⟩ := loss
    have f := grid_fit (one:=pos) (A:=D₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
    have g := grid_fit (one:=pos) (A:=B) ⟨_,_,_,te,.inr (.inr rfl)⟩
    have left : L <+: P := ⟨e++D₁,by rw [lp,List.append_assoc]⟩
    have fit := (f.infix (show H <+: D₃ from ⟨_,cut.symm⟩).isInfix).append g
    rcases tail_exact pos rfl rt can occ pre large hv res tail with (s|⟨W,e,_,_,fw⟩)|⟨W,e,h⟩
    · exact ⟨L,H++B,Y,res,left,s,ClearCross.of_fit (fit.mono (by decide))⟩
    · rw [← nextRoots_eq T (withRoots T) pos rfl] at fw
      exact ⟨L,H++B++W,Q,by rw [res,e];simp only [List.append_assoc],left,List.suffix_refl _,
        ClearCross.of_fit (fit.append fw)⟩
    · have f := remainder (D:=withRoots T) pos rfl rt pre small e
      rw [← nextRoots_eq T (withRoots T) pos rfl] at f
      exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,ClearCross.of_fit (f.mono (by decide))⟩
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

  have seam : WideSeamAt 76 (nextRoots T pos) P V Q :=
    ⟨[],V,[],by simp,grid_empty,grid_empty,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,seam.clear⟩

end Protect
end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L E R U M V X Z : Wd m}

theorem Origin.clear201 (h : Origin T L E R U M V) (mix : Mix T)
    (lb : 150 ≤ n) (left : L <+: X) (right : R <:+ Z) (free : FreeMod n T.Rel 10 k E) :
    CheapInput T one X Z (U++M++V) := by
  right
  rcases h with ⟨rfl,rfl,rfl⟩|⟨P,x,D,y,Q,a,W,l,r,_,_,_,_,_,can,rt,occ,over,upper,turn,eq,_⟩
  · have f : Sec72.Free (nextRoots T one).set 10 M :=
      fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
    refine ⟨U,M,V,rfl,left,right,ClearCross.of_fit ?_⟩
    intro b hb H sub fr
    have := Sec72.Free.bnd (nextRoots T one).rotate hb f H sub fr
    omega
  obtain ⟨i,pre⟩ := turn_phase (by omega) rfl rt occ turn
  have large : n*a.length ≤ (x++D++y).length+72*a.length := by
    rw [Nat.sub_mul] at over
    omega
  obtain ⟨A,G,B,word,p,q,seam⟩ := Track.Protect.clear_turn mix lb rt can occ pre large upper turn
  exact ⟨A,G,B,eq.symm.trans word,p.trans ((List.prefix_append _ _).trans (l.trans left)),
    q.trans ((List.suffix_append _ _).trans (r.trans right)),seam⟩

end Burnside253.Paths.Hub
