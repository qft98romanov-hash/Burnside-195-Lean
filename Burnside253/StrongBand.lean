-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongOpp
import Burnside253.FastWidth
import Burnside253.ChooseRotate
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Decided (fixedWords)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c Y J K W E : Wd m}

private theorem opposed_fit (lb : 195 ≤ n)
    (left : Fits (roots (withRoots T) n) (n+27) L)
    (right : Fits (roots (withRoots T) n) (n+27) R)
    (free : FreeMod n T.Rel 10 k D)
    (first : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <:+ L →
      FracPower c X → FracPower a X)
    (last : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃X⦄, X <+: R →
      FracPower c X → FracPower a (invRev X)) (none : ¬Opposed T a) :
    Fits (roots (withRoots T) n) (n+(n-144)) (L++D++R) := by
  have pos : 1 ≤ n := by omega
  have fr : Sec72.Free (nextRoots T pos).set 10 D :=
    fun b h => free.2 b h.prim (fun j _ hj => h.fresh j hj)
  intro z hz W occ run
  have hz' := hz
  rw [←nextRoots_eq T (withRoots T) pos rfl] at hz'
  have bound := Sec72.Free.bnd (nextRoots T pos).rotate hz' fr
  have high := Nat.mul_le_mul_right z.length (show 195 ≤ n by omega)
  have nl : (n-144)*z.length = n*z.length-144*z.length := Nat.sub_mul ..
  rw [Nat.add_mul]
  rcases List.infix_append_iff.mp occ with inL|inR|⟨A,B,rfl,la,rb⟩
  · rcases List.infix_append_iff.mp inL with inL|inD|⟨A,B,rfl,la,db⟩
    · have := left z hz _ inL run;rw [Nat.add_mul] at this;omega
    · have := bound _ inD run;omega
    have x := left z hz _ la.isInfix (Sec72.fracPower_infix run List.infix_append_left)
    rw [Nat.add_mul] at x
    have := bound _ db.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega
  · have := right z hz _ inR run;rw [Nat.add_mul] at this;omega
  have fb := Sec72.fracPower_infix run List.infix_append_right
  have bb := right z hz _ rb.isInfix fb
  rw [Nat.add_mul] at bb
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
  have fg := Sec72.fracPower_infix fa List.infix_append_left
  have bg := left z hz _ part.isInfix fg
  rw [Nat.add_mul] at bg
  have := bound _ (List.infix_refl _) (Sec72.fracPower_infix fa List.infix_append_right)
  rw [List.length_append]
  by_contra! bad
  exact none ⟨z,G,B,(Selection.root_iff pos).mp hz,fg,fb,first hz part fg,last hz rb fb,
    by omega,by omega,by omega⟩

theorem opposed_band [Stable T] (mix : Mix T) (odd : n%2=1) (lb : 195 ≤ n)
    (ha : NewFree T a) (za : Z ∈ fixedWords T) (hit : ten a <:+: Z)
    (none : ¬Opposed T a)
    (fv : FracPower a V) (long : 7*a.length < V.length)
    (fj : FracPower (invRev a) J) (deep : 4*a.length ≤ J.length)
    (x : F++V++K ∈ fixedWords T) (y : invRev K++(J++U) ∈ fixedWords T)
    (no : ∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) :
    Flexible T (by omega) (T.can k ((F++V++K)++(invRev K++(J++U)))) := by
  have old := TailChart.fixed_strip35 mix (by omega) odd x
  have old' := TailChart.fixed_strip35 mix (by omega) odd y
  obtain ⟨L,D₁,D₂,D₃,R,tri,front,back,word⟩ := T.toTower.ih10_step le_rfl old.1 old'.1 no
  apply Flexible.of_strip (by omega)
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [word]
  have left : L <+: F++V++K := by
    rw [front,List.append_assoc];exact List.prefix_append _ _
  have right : R <:+ invRev K++(J++U) := by
    rw [back,←List.append_assoc];exact List.suffix_append _ _
  refine opposed_fit lb (old.2.infix left.isInfix) (old'.2.infix right.isInfix) tri.2.2.1 ?_ ?_ none
  · intro c hc X xs run
    exact left_line (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit tri.1 fv
      (by omega) ⟨F,front⟩ hc xs run
  · intro c hc X xs run
    exact right_line (by omega) ha (TailChart.fixed_strip (by omega) za).1 hit tri.2.1 fj
      (by omega) ⟨U,back⟩ hc xs run

#print axioms opposed_band
end Burnside253.Paths.WindowTurn
