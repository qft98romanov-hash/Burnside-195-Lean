-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridTail

/-! For n ≥ 207 a residual fragment longer than 28 periods already
suffices to exclude the rigid case. The corresponding cutoff of 48
periods ensures that the shorter inherited side still has 11 copies. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridParts207 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (A ≠ [] → ∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
    (C ≠ [] → ∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
    (GridNarrow T M → n*a.length ≤ W.length + 51*a.length) ∧
    (W.length + 48*a.length < n*a.length →
      (∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
      (∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      FracPower (invRev a) B ∧ 28*a.length < B.length)

def GridSpans207 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a X : Wd m) : Prop :=
  ∃ U M V, X = U++M++V ∧ U <+: P ∧ V <:+ Q ∧ Seam (nextRoots T one) U M V ∧
    GridParts207 T one P W Q a U M V

variable {d₁ d₂ d₃ e₁ e₂ e₃ S : Wd m} {D' : RankData m}
theorem grid_type207 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L d₁ d₂ d₃ G e₁ e₂ e₃ R) :
    GridSpans207 T (by omega) P U Q a (T.can k (P++V++Q)) := by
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
      exact SeamAt.of_three ld mid re
    have mid := (remainder pos sel rt pre small eq).infix sub
    rw [← nextRoots_eq T (withRoots T) pos sel] at mid
    exact SeamAt.of_three ld mid re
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

theorem grid_turn207 (hn : 150 ≤ n)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    GridSpans207 T (by omega) P U Q a (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have hp := rt.prim.length_pos
  by_cases cost : n*a.length ≤ U.length + 48*a.length
  · obtain ⟨X,B,Y,res,left,right,seam,H,J,K,s,d,e,f,l,r,b,_⟩ :=
      grid_turn hn rt can occ pre long upper hv
    exact ⟨X,B,Y,res,left,right,seam,H,J,K,s,d,e,f,l,r,b,fun bad => False.elim (by omega)⟩
  have high := Nat.mul_le_mul_right a.length hn
  have small : U.length ≤ n*a.length + 11*a.length := by omega
  have bad := lt_of_not_ge cost
  have eq : U++invRev V = (List.replicate n a).flatten := by
      rcases hv with eq|eq
      · exact eq
      rw [eq,List.length_append,length_flatten_replicate] at bad;omega
  have ready : Ready T (withRoots T) P U Q a (invRev V) :=
      ⟨can,rt,occ,eq,by omega,by omega⟩
  obtain ⟨X,B,Z,_,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,_,_,cut,_⟩ := ready.exists_corresponding sel
  rw [FreeGroup.invRev_invRev] at cut
  exact grid_type207 hn rt can occ pre long small hv cut

end Burnside253.Paths.Track
