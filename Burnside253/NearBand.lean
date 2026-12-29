-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearBuffers
import Burnside253.FlexInit
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K : Wd m}

private theorem middle_fit (lb : 195 ≤ n)
    (left : Fits (roots (withRoots T) n) (n+44) L)
    (right : Fits (roots (withRoots T) n) (n+44) R)
    (free : FreeMod n T.Rel 10 k D)
    (first : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → X.length < 37*c.length)
    (last : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → X.length < 74*c.length) :
    Fits (roots (withRoots T) n) (n+(n-144)) (L++D++R) := by
  have pos : 1 ≤ n := by omega
  have fr : Sec72.Free (nextRoots T pos).set 10 D :=
    fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
  intro z hz W occ run
  have hz' := hz
  rw [←nextRoots_eq T (withRoots T) pos rfl] at hz'
  have bound := Sec72.Free.bnd (nextRoots T pos).rotate hz' fr
  have high := Nat.mul_le_mul_right z.length (show 242≤n+(n-144) by omega)
  rcases List.infix_append_iff.mp occ with inL|inR|⟨A,B,rfl,la,rb⟩
  · rcases List.infix_append_iff.mp inL with inL|inD|⟨A,B,rfl,la,db⟩
    · exact left.mono (by omega) z hz _ inL run
    · have := bound _ inD run;omega
    have := first hz la (Sec72.fracPower_infix run List.infix_append_left)
    have := bound _ db.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega
  · exact right.mono (by omega) z hz _ inR run
  have fb := last hz rb (Sec72.fracPower_infix run List.infix_append_right)
  have fa := Sec72.fracPower_infix run List.infix_append_left
  rw [List.length_append]
  rcases le_total A.length D.length with le|le
  · have inside := List.suffix_of_suffix_length_le la (List.suffix_append _ _) le
    have := bound _ inside.isInfix fa;omega
  obtain ⟨G,g⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) la le
  rw [←g] at fa la ⊢
  obtain ⟨P,hP⟩ := la
  rw [←List.append_assoc] at hP
  have part : G <:+ L := ⟨P,List.append_cancel_right hP⟩
  have := first hz part (Sec72.fracPower_infix fa List.infix_append_left)
  have := bound _ (List.infix_refl _) (Sec72.fracPower_infix fa List.infix_append_right)
  rw [List.length_append];omega

theorem quiet_band (lb : 195 ≤ n)
    (ha : NewFree T a) (za : Z ∈ fixedWords T) (hit : ten a <:+: Z)
    (hb : NewFree T b) (yb : Y ∈ fixedWords T) (occ : ten b <:+: Y)
    (q1 : QuietPowers T a 37) (q2 : QuietPowers T b 74)
    (fv : FracPower a V) (long : 8*a.length < V.length)
    (fj : FracPower (invRev b) J) (deep : 9*b.length ≤ J.length)
    (x : F++V++K ∈ fixedWords T) (y : invRev K++(J++U) ∈ fixedWords T)
    (no : ∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) :
    Flexible T (by omega) (T.can k ((F++V++K)++(invRev K++(J++U)))) := by
  have old := TailChart.fixed_strip (by omega) x
  have old' := TailChart.fixed_strip (by omega) y
  obtain ⟨L,D₁,D₂,D₃,R,tri,front,back,word⟩ := T.toTower.ih10_step le_rfl old.1 old'.1 no
  apply Flexible.of_strip (by omega)
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [word]
  have left : L <+: F++V++K := by
    rw [front,List.append_assoc];exact List.prefix_append _ _
  have right : R <:+ invRev K++(J++U) := by
    rw [back,←List.append_assoc];exact List.suffix_append _ _
  refine middle_fit lb (old.2.infix left.isInfix) (old'.2.infix right.isInfix) tri.2.2.1 ?_ ?_
  · intro c hc X xs run
    exact buffer_left (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit q1 tri.1 fv
      (by omega) ⟨F,front⟩ hc xs run
  · intro c hc X xs run
    exact buffer_right (by omega) hb (TailChart.fixed_strip (by omega) yb).1 occ q2 tri.2.1 fj
      (by omega) ⟨U,back⟩ hc xs run

#print axioms quiet_band
end Burnside253.Paths.WindowTurn
