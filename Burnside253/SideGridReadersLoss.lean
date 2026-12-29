-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridReadersTail
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem fit_inv20 (f : Fits (nextRoots T one).set 20 A) :
    Fits (nextRoots T one).set 20 (invRev A) := by
  intro b hb R sub fr
  have hh := f _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev fr)
  simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh

theorem ArmReader.absorb_joint {H B' Y : Wd m}
    (l : ArmReader T one X U) (r : ArmReader T one (invRev Z) (invRev V))
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (lo : 31*a.length ≤ x.length) (hi : 31*a.length ≤ y.length)
    (qv : Q=D++V) (yd : Y=[] ∨ D=[])
    (loss : SoftLoss T P (x++E++y) Q a U H B' (Y++V)) :
    False := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,joint⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have easy (part : e <+: e₁) : False :=
    l.blocked px (by rw [pe,List.append_assoc])
      (((b1.infix part.isInfix).append a1).mono (by decide)) occ rt pw (by omega)
  rcases joint with ⟨p,_⟩|⟨s,K',su,sl,j,kq,red,_⟩
  · exact easy ((List.prefix_append _ _).trans p)
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,_⟩|⟨K,ek,kt⟩
  · exact easy ⟨J,ej.symm⟩
  rcases opt with rfl|nil
  swap
  · exact easy (by rw [nil];exact List.nil_prefix)
  rcases yd with rfl|nil
  swap
  · exact r.blocked_right yq qv (by rw [nil];exact grid_empty) occ rt pw (by omega)
  simp only [List.append_nil,List.nil_append] at red cut kq
  rw [ek,←List.append_assoc] at pe
  rw [kt,←cut] at red kq
  obtain ⟨u,J,cu,ea,ul,f⟩ := l.inside_tail b1 a1
    (by rw [←pe];exact (List.prefix_append _ _).trans px)
    (by rw [pe]) (by rw [pe];simp) px occ rt pw lo
  have size : s.length < y.length := by
    rw [List.length_append,List.length_append] at sl;omega
  have sy : s <:+ y := List.suffix_of_suffix_length_le su (List.suffix_append _ _) (by omega)
  have q : invRev Q++invRev y <+: invRev Z := by
    obtain ⟨R,eq⟩ := yq
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  have part : invRev Q++invRev s <+: invRev Z := by
    obtain ⟨R,eq⟩ := sy
    refine List.IsPrefix.trans ?_ q
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,List.append_assoc]⟩
  have align : invRev V++invRev e₂++K++d₃ = invRev Q++invRev s := by
    rw [←show invRev (s++Q) = invRev Q++invRev s from FreeGroup.invRev_append,kq]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  obtain ⟨v,H,cv,eb,vl,g⟩ := r.inside_tail (fit_inv20 b2) a3
    (by rw [align];exact part)
    (by rw [align,List.length_append];omega)
    (by rw [qv,FreeGroup.invRev_length,FreeGroup.invRev_length,List.length_append];omega)
    q rev (rt.inverse le_rfl) fv (by simp only [FreeGroup.invRev_length];omega)
  refine common_impossible cu cv ea eb ul vl f g ?_
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
  refine Eq.trans ?_ red
  apply FreeGroup.reduce.sound
  rw [kq]
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
  group

end Burnside253.Paths.Track



