-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftOneThree

/-! Reversal does not preserve the initial phase of the seam.
Rotate by the length of its complement before using the same
two-triangle description from the other end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SeamCuts.mirror (h : SeamCuts T P W Q a U M V) (pos : 1 ≤ n)
    (rt : Selection.Root T k a) :
    ∃ b, Selection.Root T k b ∧
      SeamCuts T (invRev Q) (invRev W) (invRev P) b (invRev V) (invRev M) (invRev U) := by
  obtain ⟨d₁,d₂,d₃,J,e₁,e₂,e₃,eq,cut,mid⟩ := h
  let B := d₂++J++e₁
  have ri := rt.inverse le_rfl
  refine ⟨(invRev a).rotate B.length,ri.rotate pos le_rfl _,
    invRev e₂,invRev e₁,invRev e₃,invRev J,invRev d₂,invRev d₁,invRev d₃,?_,?_,?_⟩
  · have rev : invRev e₁++invRev J++invRev d₂ = invRev B := by
      simp only [B,FreeGroup.invRev_append,List.append_assoc]
    rw [rev,FreeGroup.invRev_invRev,←L515.pow_rotate ri.prim.length_pos,
      ←S41.invRev_pow,←eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]
    exact (List.rotate_append_length_eq ..).symm
  · refine ⟨by rw [cut.hR,FreeGroup.invRev_append],by rw [cut.hL,FreeGroup.invRev_append],
      rfl,?_,?_,?_,?_⟩
    · have e := cut.hres
      change (setData T (withRoots T)).can k _ = _ at e ⊢
      rw [setData_can_of_le T (withRoots T) le_rfl] at e ⊢
      have hh := congrArg invRev e
      rw [← T.ih7 k le_rfl] at hh
      simpa only [FreeGroup.invRev_append,List.append_assoc] using hh
    · intro bad
      apply cut.hne
      simpa using congrArg invRev bad
    · exact (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triE
    · exact (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triD
  · simp only [mid,FreeGroup.invRev_append,List.append_assoc]

theorem ExactShape.mirror (h : ExactShape T one X Z U M V) :
    ExactShape T one (invRev Z) (invRev X) (invRev V) (invRev M) (invRev U) := by
  rcases h with (nil|⟨a,rt,fr⟩) | ⟨D,J,K,mid,fd,fj,fk⟩ |
    ⟨P,x,E,y,Q,a,i,px,yq,small,rt,_,can,occ,cuts⟩
  · exact .inl (.inl (by rw [nil];rfl))
  · exact .inl (.inr ⟨_,rt.inverse le_rfl,fracPower_invRev fr⟩)
  · have rev {A : Wd m} (f : Sec72.Free (nextRoots T one).set 10 A) :
        Sec72.Free (nextRoots T one).set 10 (invRev A) :=
      S72.free_invRev (Rt:=(nextRoots T one).set)
        (fun _ hr => (show Selection.Root T k _ from hr).inverse le_rfl) f
    exact .inr (.inl ⟨_,_,_,by simp only [mid,FreeGroup.invRev_append,List.append_assoc],
      rev fk,rev fj,rev fd⟩)
  obtain ⟨b,rb,cuts'⟩ := cuts.mirror one rt
  have eq : invRev (x++E++y) = invRev y++invRev E++invRev x := by
    simp only [FreeGroup.invRev_append,List.append_assoc]
  rw [eq] at cuts'
  refine .inr (.inr ⟨invRev Q,invRev y,invRev E,invRev x,invRev P,b,n,
    ?_,?_,?_,rb,?_,?_,?_,cuts'⟩)
  · simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  · simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
  · rw [←nextRoots_eq T (withRoots T) one rfl] at small ⊢
    exact next_inv_fit T one small
  · obtain ⟨_,_,_,_,_,_,_,e,_⟩ := cuts'
    exact ⟨_,e⟩
  · rw [←eq]
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  · rw [←eq]; exact reverse_occ one rfl occ

end Burnside253.Paths.Track
