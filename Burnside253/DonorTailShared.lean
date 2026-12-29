-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorTailBase

/-! The empty fourth case. Retain K₁ between the first and second
triangles, as well as the two different old seam blockers. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {j p : ℕ} {K H J Y S : Wd m} {z : Line (Fin m × Bool)}

namespace DonorTail

theorem free_inverse (free : Sec72.Free (nextRoots T one).set 10 D) :
    Sec72.Free (nextRoots T one).set 10 (invRev D) :=
  S72.free_invRev (Rt:=(nextRoots T one).set)
    (fun _ hb => (show Selection.Root T k _ from hb).inverse le_rfl) free

theorem unprepared (tri : T.toTower.Tri k D F M)
    (fd : Sec72.Free (nextRoots T one).set 10 D)
    (ff : Sec72.Free (nextRoots T one).set 10 F)
    (lx : X=U++D++K) (rz : Z=invRev K++F++V)
    (red : FreeGroup.reduce (X++Z)=(U++D)++(F++V)) :
    Common T one X (invRev Z) U M (invRev V) D (invRev F) K := by
  have right : invRev Z=invRev V++invRev F++K := by
    simp only [rz,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  refine ⟨fd,free_inverse ff,⟨[],by rw [List.append_nil,lx]⟩,
    ⟨[],by rw [List.append_nil,right]⟩,?_,?_,.inl lx,.inl right⟩
  · rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    simp only [lx,rz,←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  rw [FreeGroup.invRev_invRev,T.toTower.cls_append,T.toTower.triAt_cls tri]

theorem bound (px : P++x <+: X)
    (rt : Selection.Root T k a) (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (wide : 11*a.length ≤ x.length)
    (early : U.length ≤ P.length) (last : P.length ≤ (U++D++K++A).length)
    (fa : Sec72.Free (nextRoots T one).set 10 A) (visible : U++D++K++A <+: X) :
    EndBound T one X U D K := by
  refine .inr ⟨A,fa,visible,?_⟩
  intro z i j cz rd iU t clean late
  exact (clean_end cz rd (iU.trans_le early) px occ rt pw wide clean late).trans_le last

theorem fourth {d₁ d₂ d₃ e₁ e₂ s : Wd m}
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (qv : Q=D++V)
    (td : (setData T (withRoots T)).toTower.Tri k d₁ d₂ d₃)
    (te : (setData T (withRoots T)).toTower.Tri k e₁ e₂ M)
    (pe : P=U++e₁++K++d₁)
    (su : s <:+ x++E++y) (sl : s.length+n*a.length < (x++E++y).length+10*a.length)
    (kq : s++Q=invRev (K++d₃)++e₂++V)
    (red : FreeGroup.reduce ((U++e₁++K++d₃)++(s++Q))=(U++e₁)++(e₂++V)) :
    Common T one X (invRev Z) U M (invRev V) e₁ (invRev e₂) K := by
  have size : s.length < y.length := by rw [List.length_append,List.length_append] at sl;omega
  have sy : s <:+ y := List.suffix_of_suffix_length_le su (List.suffix_append _ _) size.le
  have q : invRev Q++invRev y <+: invRev Z := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  have part : invRev Q++invRev s <+: invRev Z := by
    obtain ⟨R,eq⟩ := sy
    refine List.IsPrefix.trans ?_ q
    exact ⟨invRev R,by rw [←eq,FreeGroup.invRev_append,List.append_assoc]⟩
  have align : invRev V++invRev e₂++K++d₃ = invRev Q++invRev s := by
    rw [←show invRev (s++Q) = invRev Q++invRev s from FreeGroup.invRev_append,kq]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have l : U++e₁++K++d₁ <+: X := by rw [←pe];exact (List.prefix_append _ _).trans px
  have r : invRev V++invRev e₂++K++d₃ <+: invRev Z := by rwa [align]
  refine ⟨soft_side ⟨_,_,_,te,.inl rfl⟩,
    free_inverse (soft_side ⟨_,_,_,te,.inr (.inl rfl)⟩),
    (List.prefix_append _ _).trans l,(List.prefix_append _ _).trans r,?_,?_,?_,?_⟩
  · rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    rw [kq]
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group
  · rw [FreeGroup.invRev_invRev]
    simpa using Protect.type2_cls (L:=e₁) (U:=[]) te (by simp)
  · exact bound px rt pw occ lo (by rw [pe];simp only [List.length_append];omega) (by rw [pe])
      (soft_side ⟨_,_,_,td,.inl rfl⟩) l
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev pw
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  exact bound q (rt.inverse le_rfl) fv rev (by simp only [FreeGroup.invRev_length];omega)
    (by rw [qv,FreeGroup.invRev_length,FreeGroup.invRev_length,List.length_append];omega)
    (by rw [align,List.length_append];omega)
    (soft_side ⟨_,_,_,td,.inr (.inr rfl)⟩) r


theorem classify (loss : SoftLoss T P (x++E++y) Q a U [] M V)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (small : x.length+E.length+10*a.length ≤ n*a.length)
    (qv : Q=D++V)
    (reader : ArmReader T one X U ∨ ArmReader T one (invRev Z) (invRev V)) :
    ∃ A B K, Common T one X (invRev Z) U M (invRev V) A B K := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,_,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have easy (part : e <+: e₁) : ¬ArmReader T one X U := fun h =>
    h.blocked px (by rw [pe,List.append_assoc]) (((b1.infix part.isInfix).append a1).mono (by decide))
      occ rt pw lo
  rw [List.nil_append] at cut
  rcases node with ⟨p,eq⟩|⟨s,K',su,sl,j,kq,red,_⟩
  · have right := reader.resolve_left (easy ((List.prefix_append _ _).trans p))
    exact (right.blocked_right yq eq (b2.mono (by decide)) occ rt pw hi).elim
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,pj⟩|⟨K,ek,kt⟩
  · have right := reader.resolve_left (easy ⟨J,ej.symm⟩)
    have sub : K' <:+ d₃ := by
      rw [cut]
      exact ⟨J,pj.symm⟩
    have p : D <:+ invRev K'++e₂ := by
      rw [qv,←List.append_assoc] at kq
      exact ⟨s,List.append_cancel_right kq⟩
    have fit := (((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono
      (by decide : 20+20 ≤ 40)
    exact (right.blocked_right yq qv fit occ rt pw hi).elim
  rw [ek,←List.append_assoc] at pe
  rw [kt,←cut] at kq red
  exact ⟨_,_,_,fourth px yq rt pw occ lo hi small qv td te pe su sl kq (by
    simpa only [List.append_nil,List.append_assoc] using red)⟩

end DonorTail
end Burnside253.Paths.Track



