-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridGuard
import Burnside253.Thin251Split

/-! Remember the two possible losses at the shoulders separately.
If the surviving seam has no reading of 32 periods the total price of
the turn is at most 51 periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def GridParts (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a U M V : Wd m) : Prop :=
  ∃ A B C, M=A++B++C ∧ NoRigid (nextRoots T one) A ∧
    NoRigid (nextRoots T one) B ∧ NoRigid (nextRoots T one) C ∧
    (A ≠ [] → ∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
    (C ≠ [] → ∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
    (GridNarrow T M → n*a.length ≤ W.length + 51*a.length) ∧
    (W.length + 49*a.length < n*a.length →
      (∃ D, P=U++D ∧ Fits (nextRoots T one).set 20 D) ∧
      (∃ D, Q=D++V ∧ Fits (nextRoots T one).set 20 D) ∧
      Fits (nextRoots T one).set 20 A ∧ Fits (nextRoots T one).set 20 C ∧
      FracPower (invRev a) B ∧ 29*a.length < B.length)

def GridSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P W Q a X : Wd m) : Prop :=
  ∃ U M V, X = U++M++V ∧ U <+: P ∧ V <:+ Q ∧ Seam (nextRoots T one) U M V ∧
    GridParts T one P W Q a U M V

theorem GridSpans.single (small : n*a.length ≤ W.length + 49*a.length)
    (seam : Seam (nextRoots T one) P M Q) (h : NoRigid (nextRoots T one) M)
    (eq : X = P++M++Q) : GridSpans T one P W Q a X :=
  ⟨P,M,Q,eq,List.prefix_refl _,List.suffix_refl _,seam,[],M,[],by simp,
    NoRigid.nil,h,NoRigid.nil,fun f => False.elim (f rfl),fun f => False.elim (f rfl),fun _ => by omega, fun h => False.elim (by omega)⟩

theorem GridParts.shape (h : GridParts T one P (x++E++y) Q a U M V)
    (lb : 232 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (px : P++x <+: X) (yq : y++Q <:+ Z)
    (mid : Fits (roots (withRoots T) n) 62 E)
    (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q)
    (fu : FracPower a (x++E++y)) :
    GridShape T one X Z U M V := by
  obtain ⟨A,B,C,e,da,db,dc,pl,pr,cost,_⟩ := h
  refine ⟨A,B,C,e,da,db,dc,?_⟩
  intro narrow
  have size := cost narrow
  have fl := (TailChart.fixed_strip (by omega) left).2.infix px.isInfix
  have fr := (TailChart.fixed_strip (by omega) right).2.infix yq.isInfix
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) one rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := mid a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length lb
  constructor
  · intro ne
    obtain ⟨H,hp,fit⟩ := pl ne
    exact ⟨P,x,H,E,y,Q,a,px,hp,fit,occ,rt,fu,by omega⟩
  intro ne
  obtain ⟨H,hq,fit⟩ := pr ne
  have hf : Fits (nextRoots T one).set 20 (invRev H) := by
    intro b hb R sub f
    have hh := fit _ (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev f)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  have rev := reverse_occ one rfl occ
  have fv := fracPower_invRev fu
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at rev fv
  refine ⟨invRev Q,invRev y,invRev H,invRev E,invRev x,invRev P,invRev a,?_,?_,hf,
    rev,rt.inverse le_rfl,fv,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega⟩
  · obtain ⟨J,eq⟩ := yq
    exact ⟨invRev J,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append]⟩
  · rw [hq,FreeGroup.invRev_append]

end Burnside253.Paths.Track
