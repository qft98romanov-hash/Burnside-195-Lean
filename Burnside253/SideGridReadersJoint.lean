-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridReaders

/-! Readers on a common cancelled tail force one additional cancellation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {K : Wd m}

theorem ArmReader.reaches_tail (reader : ArmReader T one (U++D++K) U)
    (fit : Fits (nextRoots T one).set 40 D) :
    ∃ x B, (nextRoots T one).family.current x ∧ U++D = B++[x.letter 0] ∧
      ∀ t, t < 11*x.p → K[t]? = some (x.letter (1+t)) := by
  obtain ⟨z,i,j,cz,r,early,first,_,big⟩ := reader
  have left := inside fit cz r
  have pos := z.pos
  have bound : (U++D).length+11*z.p < j := by rw [List.length_append];omega
  have st : i < (U++D).length := by rw [List.length_append];omega
  obtain ⟨x,cx,px,al⟩ := (nextRoots T one).translate cz ((U++D).length-1) 0
  simp only [Nat.zero_add] at al
  have last : ∃ B, U++D=B++[x.letter 0] := by
    have f := r.at_pos ((U++D).length-1) (by omega) (by omega)
    rw [List.getElem?_append_left (by omega),← Nat.add_zero ((U++D).length-1),←al] at f
    rw [Nat.add_zero] at f
    rcases List.eq_nil_or_concat (U++D) with e|⟨B,b,e⟩
    · rw [e,List.length_nil] at st;omega
    · rw [e,List.concat_eq_append] at f ⊢
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel,
        List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,
        Option.some.injEq] at f
      exact ⟨B,by rw [f]⟩
  obtain ⟨B,eq⟩ := last
  refine ⟨x,B,cx,eq,?_⟩
  intro t lt
  have f := r.at_pos ((U++D).length+t) (by omega) (by omega)
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at f
  rw [al,show (U++D).length-1+(1+t)=(U++D).length+t by omega]
  exact f

theorem ArmReader.no_common (left : ArmReader T one (U++A++K) U)
    (right : ArmReader T one (V++B++K) V)
    (fa : Fits (nextRoots T one).set 40 A)
    (fb : Fits (nextRoots T one).set 40 B)
    (red : FreeGroup.reduce ((U++A)++invRev (V++B)) = (U++A)++invRev (V++B)) :
    False := by
  obtain ⟨u,J,cu,ea,f⟩ := left.reaches_tail fa
  obtain ⟨v,H,cv,eb,g⟩ := right.reaches_tail fb
  have same : Match u v 1 (min (11*u.p) (11*v.p)) := by
    intro t low hi
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le low
    exact Option.some.inj ((f r (by omega)).symm.trans (g r (by omega)))
  have eq : u=v := by
    by_contra ne
    have a := Geometry.overlap cu cv ne same
    have b := Geometry.overlap cv cu (Ne.symm ne) same.symm
    omega
  subst v
  rw [ea,eb,FreeGroup.invRev_append] at red
  have drop : FreeGroup.reduce ((J++[u.letter 0])++(invRev [u.letter 0]++invRev H)) =
      FreeGroup.reduce (J++invRev H) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have small : (FreeGroup.reduce (J++invRev H)).length ≤ (J++invRev H).length :=
    FreeGroup.reduce.red.length_le
  rw [drop] at red
  rw [red] at small
  simp only [List.length_append,FreeGroup.invRev_length,List.length_singleton] at small
  omega

theorem ArmReader.no_initial (left : ArmReader T one X U)
    (right : ArmReader T one (invRev Z) (invRev V))
    (fa : Sec72.Free (nextRoots T one).set 10 A)
    (fb : Sec72.Free (nextRoots T one).set 10 B)
    (px : X=U++A++K) (qz : Z=invRev K++B++V)
    (red : FreeGroup.reduce (X++Z) = (U++A)++(B++V)) : False := by
  rw [px] at left
  rw [qz,FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_invRev,
    ←List.append_assoc] at right
  have f : Fits (nextRoots T one).set 40 (invRev B) := by
    intro b hb R sub fr
    have hh := (side_fit60 fb).mono (by decide : 20 ≤ 40) _
      (hb.inverse le_rfl) _ (infix_invRev sub) (fracPower_invRev fr)
    simpa only [FreeGroup.invRev_length,FreeGroup.invRev_invRev] using hh
  refine left.no_common right ((side_fit60 fa).mono (by decide)) f ?_
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev]
  refine Eq.trans ?_ red
  apply FreeGroup.reduce.sound
  rw [px,qz]
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
  group

end Burnside253.Paths.Track

