-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Turn
import Burnside253.Last
import Burnside253.WordCosts
import BurnsideOdd.Cost

import Burnside253.Thin251Split

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem align_one {d : ℕ} (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate d a).flatten)
    (big : a.length ≤ V.length) (len : a.length = b.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  have dp : 0 < d := by
    have z := congrArg List.length base
    have pos := ha.prim.length_pos
    rw [List.length_append,List.length_append,length_flatten_replicate] at z
    by_contra! no
    rw [show d = 0 by omega,zero_mul] at z;omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (d+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    have e₁ : a.rotate L.length <+: V := by
      have su : a.rotate L.length <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
        rw [show d+N = (d+N-1)+1 by omega,List.replicate_succ,List.flatten_cons]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le su pa (by rw [List.length_rotate];omega)
    have e₂ : c.rotate P.length <+: V := by
      have su : c.rotate P.length <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
        rw [show d+N = (d+N-1)+1 by omega,List.replicate_succ,List.flatten_cons]
        exact List.prefix_append _ _
      exact List.prefix_of_prefix_length_le su pc (by simp [c];omega)
    exact (List.prefix_of_prefix_length_le e₁ e₂ (by simp [c,len])).eq_of_length (by simp [c,len])
  have len := congrArg List.length same
  simp only [c,List.length_rotate] at len
  rw [same,← eq'] at eq
  have small := pre.length_le
  simp only [List.length_append,length_flatten_replicate,List.length_rotate,← len] at small
  have fq : Q <+: R++(List.replicate N a).flatten := by
    have sub : Q <+: R++(List.replicate N a).flatten++L := by
      simp only [List.append_assoc] at eq
      exact ⟨S++P,by rw [List.append_assoc]; exact (List.append_cancel_left eq).symm⟩
    apply List.prefix_of_prefix_length_le sub (List.prefix_append _ L)
    rw [List.length_append,length_flatten_replicate]; omega
  have fp : P <:+ (List.replicate (d+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (d+N) a).flatten :=
    fq.trans ⟨(List.replicate d a).flatten,by rw [Nat.add_comm d N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨d+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(d+N)+d+(d+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (d+N) d,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e


namespace WindowTurn
open FreeGroup (invRev)
open Burnside253.Step (withRoots)

def OneGuard (F : Roots (Fin m × Bool)) (L W : Wd m) (q : ℕ) : Prop :=
  q < W.length → ∀ b ∈ F.set, b.length = q →
    ∀ X : Wd m, X <:+ L → FracPower b (X++W) → X.length < 10*q

theorem guard_one {L' d₁ d₂ d₃ e₁ e₂ e₃ R' U S : Wd m}
    (hn : 1 ≤ n) (rt : Selection.Root T k a) (can : L++U++R ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (eq : U++S = (List.replicate n a).flatten)
    (l : 10*a.length ≤ U.length)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 L R (invRev S)
        L' d₁ d₂ d₃ V e₁ e₂ e₃ R') :
    OneGuard (nextRoots T hn) (L'++d₃) V a.length ∧
    OneGuard (nextRoots T hn) (invRev R'++invRev e₃) (invRev V) a.length := by
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have ax := selected_axioms hn sel
  have ha := (at_root sel hn).mpr rt
  have hc : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have old : L++U++R ∈ ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Can := by
    change L++U++R ∈ (setData T (withRoots T)).Can k
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have size := congrArg List.length base
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size
  constructor
  · intro long b hb per X sub fr
    have ff : FracPower b (X++V++[]) := by rwa [List.append_nil]
    obtain ⟨N,pref,_⟩ := align_one hn (rt.inverse le_rfl) hb base
      (by rw [FreeGroup.invRev_length];omega) (by rw [FreeGroup.invRev_length,per]) ff
    rw [← TowerGlue.winv_linv a] at pref
    exact ax.cost_left ha old occ hc l (by change U.length < n*a.length; omega) cut sub pref
  · intro long b hb per X sub fr
    rw [FreeGroup.invRev_length] at long
    have ff : FracPower (invRev b) ([]++V++invRev X) := by
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.nil_append] using
        fracPower_invRev fr
    obtain ⟨N,_,suff,_⟩ := align_one hn (rt.inverse le_rfl)
      ((show Selection.Root T k b from hb).inverse le_rfl) base
      (by rw [FreeGroup.invRev_length];omega)
      (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length,per]) ff
    rw [← TowerGlue.winv_linv a,← TowerGlue.winv_linv U] at suff
    have sub' : invRev X <+: e₃++R' := by
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using prefix_invRev_of_suffix sub
    have bnd := ax.cost_right ha old occ hc l (by change U.length < n*a.length; omega) cut sub' suff
    rwa [FreeGroup.invRev_length] at bnd



end WindowTurn
end Burnside253.Paths
