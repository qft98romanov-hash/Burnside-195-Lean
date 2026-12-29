-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorReady
import Burnside253.DonorTailBase
import Burnside253.DonorCost

/-! Translate a reading in the donor's direction into an initial
piece of the complementary power on the receiving side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}
variable {x₀ : Line (Fin m × Bool)} {z z' : ℕ}

variable {E I B₀ : Wd m}
local notation "cv" => T.toTower.cls k

theorem donor_factor (cur : (nextRoots T one).family.current x₀)
    (rd : Reads Z x₀ l r) (pre : I++E <+: Z)
    (lo : l ≤ I.length) (hi : (I++E).length ≤ r) :
    ∃ b : Wd m, Selection.Root T k b ∧ b.length=x₀.p ∧ FracPower b E := by
  obtain ⟨K,w⟩ := pre
  obtain ⟨b,hb,q,rfl⟩ := cur
  rw [←w] at rd
  rw [List.length_append] at hi
  exact ⟨_,hb,rfl,(frac_iff _ I E K).mpr ⟨q,rd.restrict lo (Nat.le_add_right _ _) hi⟩⟩

theorem TailWitness.extension (tail : TailWitness T one Z X (invRev V) (invRev M) U x₀.p r)
    (lb : 233 ≤ n) (fixed : X ∈ Decided.fixedWords T)
    (cur : (nextRoots T one).family.current x₀) (rd : Reads Z x₀ l r)
    (near : (invRev V).length < l+12*x₀.p)
    (pre : E <+: V) (pos : 0 < E.length) (fit : l+E.length ≤ V.length) :
    ∃ F B C a S I, Sec72.Free (nextRoots T one).set 10 F ∧
      X=U++F++B++C ∧ Ready T (withRoots T) (U++F) B C a S ∧
      21*a.length ≤ B.length ∧ 2*B.length ≤ (n+44)*a.length ∧
      cv (U++M)=cv (U++F++I) ∧ I++E <+: invRev (List.replicate n a).flatten ∧
      I.length+E.length+B.length+10*a.length ≤ n*a.length := by
  obtain ⟨D,F,K,fd,ff,w₁,w₂,red,cls,wide,stop⟩ := tail
  obtain ⟨A,eq⟩ := S71d.invRev_suffix_of_prefix pre
  have len := congrArg List.length eq
  simp only [List.length_append,FreeGroup.invRev_length] at len
  rw [FreeGroup.invRev_length] at near
  have sp : A++(invRev E++D++K) = invRev V++D++K := by
    rw [←eq];simp only [List.append_assoc]
  obtain ⟨b,hb,bp,fr⟩ := donor_factor cur rd (sp.symm ▸ w₁ : A++(invRev E++D++K) <+: Z)
    (by omega) (by rw [sp];exact stop)
  have short : D.length < 10*x₀.p := by
    obtain ⟨C,h⟩ := w₁
    have side : Geometry.Side (nextRoots T one).family Z (invRev V).length
        ((invRev V).length+D.length) := by
      rw [←h]
      simpa only [List.append_assoc] using side_of_free (nextRoots T one) fd (invRev V) (K++C)
    simp only [List.length_append,FreeGroup.invRev_length] at stop
    by_contra! bad
    have sub := rd.restrict (a:=V.length) (b:=V.length+D.length) (by omega)
      (Nat.le_add_right _ _) (by omega)
    have h₁ := side.bound cur sub (by rw [FreeGroup.invRev_length]) (by rw [FreeGroup.invRev_length])
    omega
  have cost : (invRev E++D).length ≤ 22*b.length := by
    rw [List.length_append,FreeGroup.invRev_length];omega
  have endp : invRev E++D <:+ invRev V++D := ⟨A,by rw [←eq,List.append_assoc]⟩
  obtain ⟨B,C,a,S,init,h,large,small,power,per⟩ := Protect.donor_ready (by omega)
    fixed w₂ red hb fr (by omega) cost endp (by rw [List.length_append,FreeGroup.invRev_length];omega)
  refine ⟨F,B,C,a,S,invRev D,ff,init,h,large,small,?_,?_,?_⟩
  · have diff := congrArg (fun x => x⁻¹) cls
    simp only [Tower.cls_append,Tower.cls_invRev,inv_inv,mul_inv_rev] at diff
    simp only [Tower.cls_append,Tower.cls_invRev,diff,mul_assoc]
  · rwa [FreeGroup.invRev_append,FreeGroup.invRev_invRev] at power
  have price := Nat.mul_le_mul_right a.length lb
  rw [Nat.add_mul] at small
  rw [FreeGroup.invRev_length]
  omega
end Burnside253.Paths.Track

