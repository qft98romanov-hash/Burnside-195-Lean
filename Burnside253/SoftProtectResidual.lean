-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftProtectGate
import Burnside253.SoftRawReturn

/-! Transfer of a full marker in the residual fraction to the
complementary turn in the fixed operand (the first case of (15)). -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j t : ℕ} {Y : Config m} {b S R' H : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem through (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (old : X ∈ T.Can k) (pre : D++H <+: X)
    (cls : cv D = cv (L++M)) (power : M++H <+: invRev (List.replicate n b).flatten)
    (short : M.length+H.length+U.length+10*b.length ≤ n*b.length)
    (gate : Marker T k P) (at_end : P <:+ X.take t)
    (lo : D.length+P.length ≤ t) (hi : t ≤ D.length+H.length) :
    X.take t <+: A++B := by
  let z := t-D.length
  have le : z ≤ H.length := by unfold z;omega
  have sub : X.take t = D++H.take z := by
    obtain ⟨J,hj⟩ := pre
    rw [←hj,List.take_append_of_le_length (by rw [List.length_append];omega),
      show t=D.length+z by unfold z;omega,List.take_length_add_append]
  have pow : (invRev (List.replicate n b).flatten).take (M.length+z) = M++H.take z := by
    obtain ⟨J,hj⟩ := power
    rw [←hj,List.take_append_of_le_length (by rw [List.length_append];omega),
      List.take_length_add_append]
  have back : P <:+ (invRev (List.replicate n b).flatten).take (M.length+z) := by
    rw [pow]
    rw [sub] at at_end
    apply List.IsSuffix.trans _ (List.suffix_append _ _)
    exact List.suffix_of_suffix_length_le at_end (List.suffix_append _ _)
      (by rw [List.length_take];unfold z;omega)
  have can := r.extension_can (Z:=X.take t) ⟨X.drop t,by rw [List.take_append_drop];exact old⟩
    gate at_end back
  have image : cv (X.take t) = cv (L++(invRev (List.replicate n b).flatten).take (M.length+z)) := by
    rw [pow,sub,←List.append_assoc,T.toTower.cls_append k D _,cls,T.toTower.cls_append k (L++M)]
  have size : M.length+z + U.length + 10*b.length ≤ n*b.length := by omega
  exact (r.extension rfl g size image can
    (m₀:=M.length+z) (by simp [Transport.part]) le_rfl).1


theorem residual (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (old : X ∈ T.Can k) (pre : D++H <+: X)
    (cls : cv D = cv (L++M)) (power : M++H <+: invRev (List.replicate n b).flatten)
    (short : M.length+H.length+U.length+10*b.length ≤ n*b.length)
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : D.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ D.length+H.length) :
    X.take (π+((mark.sheet F.length).hi j-c)) =
       A.take (π+((mark.sheet F.length).hi j-c)) ∧
       π+((mark.sheet F.length).hi j-c) ≤ A.length := by
  have adj := next_cell (mark.sheet F.length) j
  have adj' := next_cell (mark.sheet F.length) (j+1)
  have at2 : c ≤ (mark.sheet F.length).lo (j+2) :=
    (((lo.trans (Nat.le_add_right _ _)).trans adj).trans (Nat.le_add_right _ _)).trans adj'
  have late := end_gate sl mark eq good at2 fin
  obtain ⟨I,mi,suf⟩ := end_marker mark
  apply initial_bound (j:=j) r g sl mark hw eq hi lo fin
  apply through r g old pre cls power short mi (suf.trans late) _ stop
  have width := (mark.cells eq).width
  have := suf.length_le
  unfold Grid.hi
  omega


/-- Data for (15), with a based source and the actual corresponding
occurrence of the complementary turn, including the old upper bound. -/
def ReturnAt (T : TowerFull m n 10 0 (k : ℕ∞)) (L b X Z : Wd m) (e : ℕ) : Prop :=
  ∃ U R S A B C, X=L++U++R ∧ 21*b.length ≤ U.length ∧ 2*U.length ≤ (n+44)*b.length ∧
    Ready T (withRoots T) L U R b S ∧ Corresponds T (withRoots T) L R S A B C ∧
    Z.take e = A.take e ∧ e ≤ A.length

theorem type2_cls {d₁ d₂ d₃ : Wd m}
    (tri : (setData T (withRoots T)).toTower.Tri k d₁ d₂ d₃)
    (lp : L=U++d₁) : cv (U++d₃) = cv (L++d₂) := by
  have e := (setData T (withRoots T)).toTower.triAt_cls (i:=k) tri
  apply (T.toTower.cls_eq_iff le_rfl).mpr
  rw [←setData_can_of_le T (withRoots T) le_rfl]
  apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
  rw [lp]
  simp only [(setData T (withRoots T)).toTower.cls_append,←e,mul_assoc]

end Protect
end Burnside253.Paths.Track
