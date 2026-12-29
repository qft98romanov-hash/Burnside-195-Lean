import Burnside253.SoftOneMirror
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

structure TwoSeam (T : TowerFull m n 10 0 (k : ℕ∞)) (X Z U M V : Wd m) where
  P : Wd m
  x : Wd m
  E : Wd m
  y : Wd m
  Q : Wd m
  b : Wd m
  d₁ : Wd m
  d₂ : Wd m
  d₃ : Wd m
  J : Wd m
  e₁ : Wd m
  e₂ : Wd m
  e₃ : Wd m
  px : P++x <+: X
  yq : y++Q <:+ Z
  mid : Fits (roots (withRoots T) n) 62 E
  root : Selection.Root T k b
  can : P++(x++E++y)++Q ∈ T.Can k
  occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q
  axis : (x++E++y) ++ invRev (d₂++J++e₁) = (List.replicate n b).flatten
  cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (d₂++J++e₁)
    U d₁ d₂ d₃ J e₁ e₂ e₃ V
  parts : M=d₃++J++e₃

theorem ThreeMiddle.type2 (h : ThreeMiddle mark O Y F G U M V c s d)
    (shape : ExactShape T one X Z U M V) : Nonempty (TwoSeam T X Z U M V) := by
  rcases shape with lit|side|⟨L,x,E,y,R,b,i,px,yq,mid,root,_,can,occ,d₁,d₂,d₃,J,e₁,e₂,e₃,axis,cut,parts⟩
  · exact (h.not_periodic lit).elim
  · exact (h.not_threeFree side).elim
  exact ⟨⟨L,x,E,y,R,b,d₁,d₂,d₃,J,e₁,e₂,e₃,px,yq,mid,root,can,occ,axis,cut,parts⟩⟩

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)
theorem power : invRev (List.replicate n r.b).flatten =
    r.d₂++r.J++r.e₁++invRev (r.x++r.E++r.y) := by
  rw [←r.axis,FreeGroup.invRev_append,FreeGroup.invRev_invRev]

theorem periodic : FracPower (invRev r.b) (r.d₂++r.J++r.e₁) := by
  refine ⟨n,(show _ <+: _ from ⟨invRev (r.x++r.E++r.y),?_⟩).isInfix⟩
  rw [←S41.invRev_pow,r.power]

theorem splits (h : ThreeMiddle mark O Y F G U M V c s d) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    MiddleSplits H c s d t (U++r.d₃).length (U++r.d₃++r.J).length ∧
      r.J.length < 12*r.b.length := by
  have h' := h.split_periodic r.parts (soft_side ⟨_,_,_,r.cut.triD,.inr (.inr rfl)⟩)
    (soft_side ⟨_,_,_,r.cut.triE,.inr (.inr rfl)⟩) (r.root.inverse le_rfl)
    (Sec72.fracPower_infix r.periodic (List.infix_append_right.trans List.infix_append_left))
  rwa [FreeGroup.invRev_length] at h'

theorem lengths (one : 1 ≤ n) :
    r.d₂.length < 10*r.b.length ∧ r.e₁.length < 10*r.b.length := by
  have rt : invRev r.b ∈ (nextRoots T one).set := r.root.inverse le_rfl
  have fd : Sec72.Free (nextRoots T one).set 10 r.d₂ := soft_side ⟨_,_,_,r.cut.triD,.inr (.inl rfl)⟩
  have fe : Sec72.Free (nextRoots T one).set 10 r.e₁ := soft_side ⟨_,_,_,r.cut.triE,.inl rfl⟩
  have l := Sec72.Free.bnd (nextRoots T one).rotate rt fd _ (List.infix_refl _)
    (Sec72.fracPower_infix r.periodic (List.infix_append_left.trans List.infix_append_left))
  have t := Sec72.Free.bnd (nextRoots T one).rotate rt fe _ (List.infix_refl _)
    (Sec72.fracPower_infix r.periodic List.infix_append_right)
  rw [FreeGroup.invRev_length] at l t
  exact ⟨l,t⟩

theorem cost (h : ThreeMiddle mark O Y F G U M V c s d) :
    n*r.b.length < (r.x++r.E++r.y).length+32*r.b.length := by
  have size := congrArg List.length r.axis
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size
  simp only [List.length_append]
  have := (r.splits h).2
  obtain ⟨_,_⟩ := r.lengths one
  omega

theorem wide (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 233 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    31*r.b.length < r.x.length ∧ 31*r.b.length < r.y.length := by
  have fu : FracPower r.b (r.x++r.E++r.y) := ⟨n,(show _ <+: _ from ⟨_,r.axis⟩).isInfix⟩
  have size := r.cost h
  have fl := (TailChart.fixed_strip (by omega) left).2.infix r.px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix r.yq.isInfix
  have root : r.b ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact r.root
  have l := fl r.b root r.x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := r.mid r.b root r.E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have ry := fr r.b root r.y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l ry
  have := Nat.mul_le_mul_right r.b.length lb
  constructor <;> omega

end TwoSeam
end Burnside253.Paths.Track
