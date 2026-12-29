-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridReadersLoss

/-! The alternatives for simultaneous readers. Only the last (nonempty
fourth) shape can still give a reader when a fractional part survives. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem SoftParts.cost (parts : SoftParts T P W Q a U M V) (rt : Selection.Root T k a)
    (narrow : GridNarrow T M) : n*a.length ≤ W.length+51*a.length := by
  rcases parts with ⟨_,_,eq,_⟩ | ⟨_,_,_,_,G,_,_,_,_,_,eq,head⟩ | ⟨_,_,_,_,_,_,_,_,size,_⟩
  · rw [eq,List.length_append,length_flatten_replicate];omega
  · rcases head with ⟨fr,cost⟩|⟨_,cost⟩
    · have len := narrow _ (rt.inverse le_rfl) G
        (by rw [eq];exact List.infix_append_right.trans List.infix_append_left) fr
      rw [FreeGroup.invRev_length] at len;omega
    · omega
  · omega

def EmptyGuard (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
  (Sec72.Free (nextRoots T one).set 10 M ∧
    ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) ∨
  (¬ArmReader T one (invRev Z) (invRev V) ∧
    ∃ J Y, M=J++Y ∧ Sec72.Free (nextRoots T one).set 10 J ∧ Y≠[] ∧ SoftFraction T Y)

theorem SoftShape.readers (h : SoftShape T one X Z U M V) (lb : 232 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : GridNarrow T M) : EmptyGuard T one X Z U M V := by
  rcases h with ⟨_,_,_,fm,fa,fb,l,r,red⟩ | ⟨P,x,E,y,Q,a,px,yq,mid,rt,fu,occ,parts⟩
  · exact .inr (.inl ⟨fm,fun ⟨x,z⟩ => x.no_initial z fa fb l r red⟩)
  have size := parts.cost rt narrow
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  have xl : 11*a.length ≤ x.length := by omega
  have yl : 11*a.length ≤ y.length := by omega
  have small : x.length+E.length+10*a.length ≤ n*a.length := by omega
  have blockL {D : Wd m} (eq : P=U++D) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one X U := fun h => h.blocked px eq fit occ rt fu xl
  have blockR {D : Wd m} (eq : Q=D++V) (fit : Fits (nextRoots T one).set 40 D) :
      ¬ArmReader T one (invRev Z) (invRev V) := fun h => h.blocked_right yq eq fit occ rt fu yl
  rcases parts with ⟨rfl,rfl,_⟩|⟨_,d₁,_,_,_,_,e₂,_,_,cut,_⟩|
    ⟨H,E₃,Y,D,eq,sy,qv,yd,sizeL,loss⟩
  · exact .inl ⟨blockL (D:=[]) (by simp) grid_empty,blockR (D:=[]) (by simp) grid_empty⟩
  · have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,cut.triD,.inl rfl⟩
    have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    exact .inl ⟨blockL cut.hL (a1.mono (by decide)),blockR cut.hR (b2.mono (by decide))⟩
  rw [List.length_append,List.length_append] at sizeL
  have joint : ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V)) :=
    fun ⟨x,z⟩ => x.absorb_joint z px yq rt fu occ small (by omega) (by omega) qv yd loss
  obtain ⟨d₁,d₂,d₃,e₁,e₂,e,t,td,te,pe,cut,opt,node⟩ := loss
  have a1 := grid_fit (one:=one) (A:=d₁) ⟨_,_,_,td,.inl rfl⟩
  have a3 := grid_fit (one:=one) (A:=d₃) ⟨_,_,_,td,.inr (.inr rfl)⟩
  have b2 := grid_fit (one:=one) (A:=e₂) ⟨_,_,_,te,.inr (.inl rfl)⟩
  have b3 := soft_side (one:=one) (A:=E₃) ⟨_,_,_,te,.inr (.inr rfl)⟩
  rcases opt with rfl|rfl
  · rw [List.nil_append] at eq
    by_cases nil : Y=[]
    · rw [nil,List.append_nil] at eq
      exact .inr (.inl ⟨eq.symm ▸ b3,joint⟩)
    have clean := yd.resolve_left nil
    exact .inr (.inr ⟨blockR qv (by rw [clean];exact grid_empty),E₃,Y,eq,b3,nil,
      .inr ⟨_,rt,Sec72.fracPower_infix fu sy.isInfix⟩⟩)
  rw [List.append_nil] at pe
  refine .inl ⟨blockL pe (a1.mono (by decide)),?_⟩
  rcases yd with rfl|rfl
  swap
  · exact blockR qv grid_empty
  simp only [List.nil_append] at node
  rcases node with ⟨_,eq'⟩|⟨s,K,_,_,j,kq,_⟩
  · exact blockR eq' (b2.mono (by decide))
  have sub : K <:+ d₃ := by rw [cut,j,←List.append_assoc];exact List.suffix_append _ _
  have p : D <:+ invRev K++e₂ := by
    rw [qv,←List.append_assoc] at kq
    exact ⟨s,List.append_cancel_right kq⟩
  exact blockR qv ((((fit_inv20 (a3.infix sub.isInfix)).append b2).infix p.isInfix).mono (by decide))

theorem SoftShape.no_joint (h : SoftShape T one X Z U M V) (lb : 232 ≤ n)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (narrow : GridNarrow T M) (l : ArmReader T one X U)
    (r : ArmReader T one (invRev Z) (invRev V)) : False := by
  rcases h.readers lb left right narrow with p|p|p
  · exact p.1 l
  · exact p.2 ⟨l,r⟩
  · exact p.1 r

end Burnside253.Paths.Track
