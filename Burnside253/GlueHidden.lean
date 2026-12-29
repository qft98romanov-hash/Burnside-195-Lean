-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubClauses

/-! Two disjoint separators in the common text between the second
and fifth copies. The tenth power in the old canonical language supplies
a selected root by rk:mark, even when the list of long marks is empty. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {a b Z : Wd m}

/-- The old IH11 is used inside Selection.mark. Neither an extra
minimality hypothesis nor an independently given long power is needed. -/
theorem NewFree.hidden_root (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) :
    ∃ b, Selection.Root T k b ∧ CycContains a (ten b) ∧ 10*b.length ≤ a.length := by
  have prev : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T (Burnside253.Step.withRoots T) hj]
    exact ha.2.2 j (by omega)
  have next := ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ] at next
  obtain ⟨b,hb,cyc⟩ := Selection.mark hn le_rfl ha.1 prev next old sub
  exact ⟨b,hb,cyc,by rw [← length_flatten_replicate 10 b]; exact cyc.length_le⟩

/-- Cut at the start of the cyclic occurrence. Two complete copies
of the resulting rotation fit strictly inside three original copies. -/
theorem double_cyclic (pos : 0 < a.length) (hit : CycContains a b) :
    ∃ A B C, (List.replicate 3 a).flatten = A++b++B++b++C ∧
      A.length < a.length ∧ (b++B).length = a.length ∧ 0 < C.length := by
  obtain ⟨z,L,R,e⟩ := hit
  let t := (z+L.length)%a.length
  let D := a.take t
  let E := a.drop t
  have cut : D++E = a := List.take_append_drop ..
  have short : t < a.length := Nat.mod_lt _ pos
  have part : E++D = b++(R++L) := by
    change a.drop ((z+L.length)%a.length) ++ a.take ((z+L.length)%a.length) = _
    rw [← List.rotate_eq_drop_append_take_mod,← List.rotate_rotate,← e,
      List.append_assoc L b R,List.rotate_append_length_eq,List.append_assoc]
  have ld : D.length < a.length := by unfold D;rw [List.length_take];omega
  have total := congrArg List.length cut
  rw [List.length_append] at total
  refine ⟨D,R++L,R++L++E,?_,ld,?_,?_⟩
  · calc
      _ = (D++E)++(D++E)++(D++E) := by
        rw [cut];simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,
          List.flatten_nil,List.append_nil,List.append_assoc]
      _ = D++(E++D)++(E++D)++E := by simp only [List.append_assoc]
      _ = _ := by rw [part];simp only [List.append_assoc]
  · rw [← part,List.length_append];omega
  · rw [List.length_append];omega

theorem NewFree.hidden_five (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) :
    ∃ b P Q U, Selection.Root T k b ∧
      (List.replicate 5 a).flatten = P++ten b++Q++ten b++U ∧
      2*a.length ≤ P.length ∧ P.length < 3*a.length ∧
      (P++ten b++Q++ten b).length < 5*a.length ∧ (ten b++Q).length = a.length ∧
      CycContains a (ten b) ∧ 10*b.length ≤ a.length := by
  obtain ⟨b,hb,hit,short⟩ := ha.hidden_root hn old sub
  obtain ⟨A,B,C,e,pre,len,last⟩ := double_cyclic ha.1.length_pos hit
  refine ⟨b,(List.replicate 2 a).flatten++A,B,C,hb,?_,?_,?_,?_,len,hit,short⟩
  · rw [show 5 = 2+3 by decide,flatten_replicate_add,e]
    simp only [List.append_assoc]
  · rw [List.length_append,length_flatten_replicate];omega
  · rw [List.length_append,length_flatten_replicate];omega
  · have le := congrArg List.length e
    simp only [List.length_append,length_flatten_replicate] at le ⊢
    omega

theorem NewFree.hidden_pair (ha : NewFree T a) (hn : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z) (L R : Wd m) :
    ∃ b P Q U, Selection.Root T k b ∧ joinAt a 10 L R = P++ten b++Q++ten b++U ∧
      L.length+2*a.length ≤ P.length ∧ (P++ten b++Q++ten b).length < L.length+5*a.length ∧
      (ten b++Q).length = a.length := by
  obtain ⟨b,P,Q,U,hb,e,lo,_,hi,len,_⟩ := ha.hidden_five hn old sub
  refine ⟨b,L++P,Q,U++(List.replicate 5 a).flatten++R,hb,?_,?_,?_,len⟩
  · rw [joinAt,show 10=5+5 by decide,flatten_replicate_add]
    conv => lhs; arg 1; arg 2; arg 1; rw [e]
    simp only [List.append_assoc]
  · rw [List.length_append];omega
  · simp only [List.length_append] at hi ⊢
    omega

end Burnside253.Paths.Hub
