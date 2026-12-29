import Burnside253.JoinBase49
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastPrepare
import Burnside253.FastQuick

/-! Reflection of a short complementary turn. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {P Q a U V : Wd m}

def Ends211 (T : TowerFull m n 10 0 (k : ℕ∞)) (P U Q a : Wd m) : Prop :=
  ∃ A B x y, A ∈ Decided.fixedWords T ∧ B ∈ Decided.fixedWords T ∧
    P++x <+: A ∧ y++Q <:+ B ∧ x <+: U ∧ y <:+ U ∧
    24*a.length ≤ x.length ∧ 24*a.length ≤ y.length

theorem mirror211 [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (_pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (room : n*a.length+2 < U.length+31*a.length)
    (eq : U++invRev V = (List.replicate n a).flatten) :
    ∃ (i' : ℕ) (b : Wd m),
      Ends211 T (invRev Q) (invRev U) (invRev P) b ∧
      Selection.Root T k b ∧ invRev Q++invRev U++invRev P ∈ T.Can k ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc
        (invRev Q) (invRev U) (invRev P) ∧
      invRev U <+: (List.replicate i' b).flatten ∧
      n*b.length ≤ (invRev U).length+72*b.length ∧
      n*b.length+2 < (invRev U).length+31*b.length ∧
      invRev U++invRev (invRev V) = (List.replicate n b).flatten ∧
      T.can k (invRev Q++invRev V++invRev P) = invRev (T.can k (P++V++Q)) := by
  let b := (invRev a).rotate V.length
  have pos : 1 ≤ n := by omega
  have hit : Selection.Root T k b := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : b.length=a.length := by simp [b]
  have rev : invRev U++V=(List.replicate n b).flatten := by
    rw [show b=(invRev a).rotate V.length by rfl,
       ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←eq,
       FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.rotate_append_length_eq]
  refine ⟨n,b,?_,hit,?_,reverse_occ pos rfl occ,⟨V,rev⟩,?_,?_,?_,?_⟩
  · obtain ⟨A,B,x,y,ha,hb,px,yq,xu,yu,bx,by'⟩ := ends
    refine ⟨invRev B,invRev A,invRev y,invRev x,fixed_rev227 (by omega) hb,
      fixed_rev227 (by omega) ha,?_,?_,prefix_invRev_of_suffix yu,
      S71d.invRev_suffix_of_prefix xu,?_,?_⟩
    · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
    · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
    · rwa [FreeGroup.invRev_length,per]
    · rwa [FreeGroup.invRev_length,per]
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_invRev]
  · rw [←T.ih7 k le_rfl]
    simp only [FreeGroup.invRev_append,List.append_assoc]

theorem mirror209 [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (room : n*a.length+2 < U.length+31*a.length)
    (hv : TurnCompl n a U V) :
    ∃ (i' : ℕ) (b : Wd m),
      Ends211 T (invRev Q) (invRev U) (invRev P) b ∧
      Selection.Root T k b ∧ invRev Q++invRev U++invRev P ∈ T.Can k ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc
        (invRev Q) (invRev U) (invRev P) ∧
      invRev U <+: (List.replicate i' b).flatten ∧
      n*b.length ≤ (invRev U).length+72*b.length ∧
      n*b.length+2 < (invRev U).length+31*b.length ∧
      b.length = a.length ∧ TurnCompl n b (invRev U) (invRev V) ∧
      T.can k (invRev Q++invRev V++invRev P) = invRev (T.can k (P++V++Q)) := by
  rcases hv with eq|eq
  · obtain ⟨j,b,t,h,c,o,p,l,r,f,e⟩ := mirror211 lb ends rt can occ pre long room eq
    have l₁ := congrArg List.length eq
    have l₂ := congrArg List.length f
    simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at l₁ l₂
    exact ⟨j,b,t,h,c,o,p,l,r,Nat.eq_of_mul_eq_mul_left (by omega : 0<n) (by omega),.inl f,e⟩
  obtain ⟨Z,hZ⟩ := pre
  let b := (invRev a).rotate Z.length
  have pos : 1 ≤ n := by omega
  have hit : Selection.Root T k b := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : b.length=a.length := by simp [b]
  have rev : invRev U++invRev Z=(List.replicate i b).flatten := by
    rw [show b=(invRev a).rotate Z.length by rfl,
        ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←hZ,
        FreeGroup.invRev_append,←FreeGroup.invRev_length (L₁:=Z),List.rotate_append_length_eq]
  have vv : V <+: (List.replicate i a).flatten := by
    obtain ⟨W,h⟩ := (show U <+: _ from ⟨_,hZ⟩).trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [eq,flatten_replicate_add,List.append_assoc] at h
    exact ⟨W,List.append_cancel_left h⟩
  have len := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at len
  have vs := S71d.invRev_suffix_of_prefix (List.prefix_of_prefix_length_le vv
    (show U <+: _ from ⟨_,hZ⟩) (by omega))
  have front := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate n b).flatten)
    (show invRev U <+: _ from ⟨_,rev⟩) (by rw [length_flatten_replicate,FreeGroup.invRev_length,per];omega)
  obtain ⟨J,hJ⟩ := front
  have same : J=invRev V := by
    have l := congrArg List.length hJ
    rw [List.length_append,length_flatten_replicate,per,FreeGroup.invRev_length] at l
    exact (List.suffix_of_suffix_length_le (show J <:+ invRev U from ⟨_,hJ⟩) vs
      (by rw [FreeGroup.invRev_length];omega)).eq_of_length (by rw [FreeGroup.invRev_length];omega)
  refine ⟨i,b,?_,hit,?_,reverse_occ pos rfl occ,⟨_,rev⟩,?_,?_,per,.inr (by rw [←same,hJ]),?_⟩
  · obtain ⟨A,B,x,y,ha,hb,px,yq,xu,yu,bx,by'⟩ := ends
    refine ⟨invRev B,invRev A,invRev y,invRev x,fixed_rev227 (by omega) hb,
      fixed_rev227 (by omega) ha,?_,?_,prefix_invRev_of_suffix yu,
      S71d.invRev_suffix_of_prefix xu,?_,?_⟩
    · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
    · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
    · rwa [FreeGroup.invRev_length,per]
    · rwa [FreeGroup.invRev_length,per]
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rwa [FreeGroup.invRev_length,per]
  · rwa [FreeGroup.invRev_length,per]
  · rw [←T.ih7 k le_rfl]
    simp only [FreeGroup.invRev_append,List.append_assoc]

end Burnside253.Paths.WindowTurn
