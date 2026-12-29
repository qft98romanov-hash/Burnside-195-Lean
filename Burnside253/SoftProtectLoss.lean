-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectReverse
import Burnside253.FlipSource

/-! Readers in prepared products. For each kind of final turn, the
eleven-period prefix and suffix suffice. No visibility is used here. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K H Y S : Wd m}

class FlipGuard (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  splice : Splice6 T
  mix : Mix T

theorem SoftLoss.protected_ends [FlipGuard T] {E₃ : Wd m}
    (loss : SoftLoss T P (x++E++y) Q a U H E₃ (Y++V))
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (qv : Q=D++V) (yd : Y=[] ∨ D=[])
    (ne : H ≠ [] ∨ Y ≠ []) (full : 31*a.length ≤ x.length) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b1 := grid_fit (one:=one) (A:=e₁) ⟨_,_,_,te,.inl rfl⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have blockL {A : Wd m} (eq : P=U++A) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt pw lo
  have blockR {A : Wd m} (eq : Q=A++V) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt pw hi
  rcases ne with nh|ny
  · rw [opt.resolve_left nh,List.append_nil] at pe
    refine ⟨blockL pe (a1.mono (by decide)),?_⟩
    rcases yd with rfl|rfl
    swap
    · exact blockR qv grid_empty
    rw [opt.resolve_left nh] at node
    simp only [List.nil_append] at node
    rcases node with ⟨_,eq⟩|⟨s,K',_,_,j,kq,_⟩
    · exact blockR eq (b2.mono (by decide))
    have sub : K' <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
    have p : D <:+ invRev K'++e₂ := by
      rw [qv,←List.append_assoc] at kq
      exact ⟨s,List.append_cancel_right kq⟩
    exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))
  rw [yd.resolve_left ny,List.nil_append] at qv
  subst Q
  refine ⟨?_,blockR (A:=[]) (by simp) grid_empty⟩
  have easy (part : e <+: e₁) : ¬ArmReader T one X U :=
    blockL (by rw [pe,List.append_assoc]) (((b1.infix part.isInfix).append a1).mono (by decide))
  rcases opt with rfl|nil
  swap
  · exact easy (by rw [nil];exact List.nil_prefix)
  rcases node with ⟨p,_⟩|⟨s,K',su,_,j,kq,red,extra⟩
  · exact easy ((List.prefix_append _ _).trans p)
  rcases List.append_eq_append_iff.mp j with ⟨J,ej,_⟩|⟨K,ek,kt⟩
  · exact easy ⟨J,ej.symm⟩
  rw [ek,←List.append_assoc] at pe
  rw [kt] at red kq
  simp only [List.append_nil] at red
  have orig : FreeGroup.reduce ((U++e₁++(e₂++Y))++V) = (U++e₁++(e₂++Y))++V := by
    rw [List.append_assoc (U++e₁),List.append_assoc e₂ Y V]
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    rw [kq]
    simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    group
  have rev : FracPower (invRev a) (invRev (e₂++Y)++K) := by
    have sf := fracPower_invRev (Sec72.fracPower_infix pw su.isInfix)
    rw [←List.append_assoc _ Y V] at kq
    have eqs := List.append_cancel_right kq
    rw [eqs,List.append_assoc _ e₂ Y,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
      ←List.append_assoc] at sf
    exact Sec72.fracPower_infix sf List.infix_append_left
  intro read
  refine Protect.no_reversed_reader read px pe b1 a1 orig
    (by intro h;exact ny (List.append_eq_nil_iff.mp h).2) rev occ rt pw lo full ?_
  intro b W hb fk fs lk ls large sa pref
  obtain ⟨v,Y₀,N,A₁,tr,hu,pre,can,hn⟩ := extra
  letI : Splice6 T := FlipGuard.splice
  refine reverse_source FlipGuard.mix hn hb rt fk fs lk ls large sa pref can pe tr pre ?_
  rw [hu]
  have eqt : d₃ = t := by simpa only [List.nil_append] using cut
  rw [eqt]
  rw [←List.append_assoc _ Y V] at kq
  have eqs := List.append_cancel_right kq
  rw [eqs]
  exact ⟨e₂++Y,by simp only [List.append_assoc]⟩

theorem SoftParts.protected_ends [FlipGuard T]
    (parts : SoftParts T P (x++E++y) Q a U M V)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (rt : Selection.Root T k a)
    (pw : FracPower a (x++E++y))
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (lo : 11*a.length ≤ x.length) (hi : 11*a.length ≤ y.length)
    (nonfree : ¬Sec72.Free (nextRoots T one).set 10 M)
    (large : n*a.length < (x++E++y).length+20*a.length → 31*a.length ≤ x.length) :
    ¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V) := by
  have blockL {A : Wd m} (eq : P=U++A) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt pw lo
  have blockR {A : Wd m} (eq : Q=A++V) (fit : Fits (nextRoots T one).set 40 A) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt pw hi
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,_,qv,yd,sz,loss⟩
  · exact ⟨blockL (A:=[]) (by simp) grid_empty,blockR (A:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  refine loss.protected_ends px yq rt pw occ lo hi qv yd ?_ (large sz)
  by_contra! bad
  obtain ⟨_,_,_,_,_,_,_,_,te,_⟩ := loss
  apply nonfree
  rw [eq,bad.1,bad.2,List.nil_append,List.append_nil]
  exact soft_side ⟨_,_,_,te,.inr (.inr rfl)⟩

end Burnside253.Paths.Track
