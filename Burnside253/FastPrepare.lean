-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnPrepare

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}
theorem surviving38 (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Strip T D 69 (T.can k (P++invRev S++Q)) := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  have result : Corresponds T D P Q S X (A++G++B) Y :=
    ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [result.result,show n+69=n+27+20+22 by omega]
  have fl := left.infix (show L <:+: P from ⟨[],d₁,by simp [cut.hL]⟩)
  have fr := right.infix (show R <:+: Q from ⟨e₂,[],by simp [cut.hR]⟩)
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  apply fit_occ pos sel ((fl.append ld).infix ⟨[],A,by rw [List.nil_append,hp]⟩)
    ((re.append fr).infix ⟨B,[],by rw [List.append_nil,hq]⟩ |>.mono (by omega))
    hm (rt.inverse le_rfl) fg
  · rw [FreeGroup.invRev_length,List.length_append,List.length_append];omega
  rw [FreeGroup.invRev_length,List.length_append,List.length_append]
  have := Nat.mul_le_mul_right a.length (show 186 ≤ n+27+20+22 by omega)
  omega


end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
theorem fast_of_compl (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q)
    (hv : TurnCompl n a U V) :
    Strip T D 69 (T.can k (P++V++Q)) ∨
    (n*a.length+2 < U.length+31*a.length ∧ U.length < n*a.length+11*a.length ∧
      True) := by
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
  · exact .inr ⟨room,small,trivial⟩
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

theorem fast_prepare (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (left : Fits (roots D n) (n+27) P) (right : Fits (roots D n) (n+27) Q) :
    ∃ V X, TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧ X ∈ T.Can k ∧
      (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++U++Q) ∧
      (Strip T D 69 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ True)) := by
  obtain ⟨V,hv⟩ := complement n pre
  exact ⟨V,_,hv,rfl,T.toTower.can_mem k le_rfl _,turn_class sel rt hv,
    fast_of_compl hn sel rt can occ pre long upper left right hv⟩

end Burnside253.Paths.WindowTurn
