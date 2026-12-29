-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietDefs
import Burnside253.SoftProtectDetail
namespace Burnside253.Paths.Track.Protect
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {X Z U M V : Wd m}

theorem DetailedShape.quietCenter (h : DetailedShape T one X Z U M V) :
    QuietCenter T one M := by
  have nil : Sec72.Free (nextRoots T one).set 10 [] := by
    intro b hb sub
    have z := sub.length_le
    have plen := hb.prim.length_pos
    rw [length_flatten_replicate,List.length_nil] at z
    omega
  rcases h with f|⟨P,x,E,y,Q,a,i,_,_,_,rt,_,_,_,_,detail⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inl f⟩
  rcases detail with ⟨_,_,fr⟩|⟨v,d₁,d₂,d₃,G,e₁,e₂,e₃,v₀,Y,eq,comp,cut,_⟩|
      ⟨H,E,Y,eq,_,f₁,f₂,f₃,_⟩
  · exact ⟨[],M,[],by simp,nil,nil,.inr ⟨a,rt,fr⟩⟩
  · have h3 := selected_ih3 T (withRoots T) one rfl
    have sf := (setData T (withRoots T)).toTower.sideFree_zero k h3
    have ld := (BurnsideOdd.S72.tfree_iff _ _ _).mp (sf _ _ _ cut.triD).2.2
    have re := (BurnsideOdd.S72.tfree_iff _ _ _).mp (sf _ _ _ cut.triE).2.2
    rw [rt_eq T (withRoots T),← nextRoots_eq T (withRoots T) one rfl] at ld re
    refine ⟨d₃,G,e₃,eq,ld,re,.inr ⟨invRev a,rt.inverse le_rfl,?_⟩⟩
    exact ⟨n,d₂,e₁++invRev (x++E++y),by
      rw [← S41.invRev_pow,← comp];conv_rhs => rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,cut.hv,List.append_assoc _ e₁]⟩
  · exact ⟨H,E,Y,eq,f₁,f₃,.inl f₂⟩


#print axioms DetailedShape.quietCenter
end Burnside253.Paths.Track.Protect
