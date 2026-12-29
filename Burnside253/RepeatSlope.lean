-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatShort

/-! A least integer linear bound for the packing scores of powers.
The intercept is arbitrary, so fixed exterior words do not matter. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T i)

include hn sel in
theorem Slope.of_word (Y : Wd m) :
    Slope T D Y (score (current T D) ((Vw T D).can i Y) + 20) := by
  have h3 := Selection.next_ih3 (Vw T D) (by omega) le_rfl (fun _ hj => setData_rel_of_le T D hj)
    ((setData_rel_succ T D).trans sel)
  refine ⟨0,fun j => ?_⟩
  rw [Nat.add_zero,←setData_can_of_le T D le_rfl]
  exact power_bound (Vw T D) hn le_rfl h3 (score _) (mono _) (cut (rt_rot _ h3))
    (fun f => Pack10.right (rt_rot _ h3) f) (Pack10.add _) _ _

theorem Slope.period (h : Slope T D Y budget) {γ : ℕ}
    (shape : ∀ j, γ ≤ j → (Vw T D).can i (prod Y j) = L++prod A (j-γ)++R) (q : ℕ) :
    score (current T D) (A.rotate q) ≤ budget := by
  let E := score (current T D)
  have lo (j : ℕ) : j * E (A.rotate q) ≤ E (prod (A.rotate q) j) := by
    induction j with
    | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
    | succ j ih =>
      have h := Pack10.add (current T D) (prod (A.rotate q) j) (A.rotate q)
      change E _ + E _ ≤ E _ at h
      rw [prod,Sec72.flatten_replicate_succ,Nat.succ_mul]
      exact (Nat.add_le_add_right ih _).trans h
  obtain ⟨C,g⟩ := h
  let j := (γ+1)*budget + C + 1
  have sub : prod (A.rotate q) j <:+: T.can i (prod Y (γ+1+j)) := by
    rw [←setData_can_of_le T D le_rfl]
    change _ <:+: (Vw T D).can i _
    rw [shape _ (by omega), show γ+1+j-γ=j+1 by omega]
    exact (rotation_infix A q j).trans (List.infix_append ..)
  have est : j * E (A.rotate q) ≤ (γ+1+j)*budget+C :=
    (lo j).trans ((mono _ sub).trans (g _))
  change E _ ≤ budget
  by_contra! bad
  have a := Nat.mul_le_mul_left j (show budget+1 ≤ E (A.rotate q) from bad)
  rw [Nat.add_mul (γ+1) j budget] at est
  rw [Nat.mul_succ] at a
  unfold j at *
  omega

/-- Minimize the integer slope among words in the required new
conjugacy class, then return to a period from the old IH 13. -/
theorem minimum (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T i)
    (live : FreeGroup.mk X ^ n ∉ relN (Vw T D).Rel (i+1)) :
    ∃ A : Wd m, A ∈ (Vw T D).Cycl i ∧ Recurs T A ∧
      Conj (relN (Vw T D).Rel (i+1)) X A ∧
      ∀ q Y h, Conj (relN (Vw T D).Rel (i+1)) (A.rotate q) Y → Slope T D Y h →
        score (current T D) (A.rotate q) ≤ h := by
  classical
  let S := Vw T D
  let N := relN S.Rel (i+1)
  let P (k : ℕ) := ∃ Y : Wd m, Conj N X Y ∧ Slope T D Y k
  have ex : ∃ k, P k := ⟨_,X,conj_refl' X,Slope.of_word hn sel X⟩
  obtain ⟨Y,c,s⟩ := Nat.find_spec ex
  have y : FreeGroup.mk Y ^ n ∉ N := fun h => live (conj_pow_mem c h)
  have old : FreeGroup.mk Y ^ n ∉ relN S.Rel i :=
    fun h => y (S.N_mono (Nat.le_succ i) h)
  obtain ⟨j₀,M,W,Z,A,hj₀,hcan,ha⟩ := (setData T D).ih13 i le_rfl Y old
  have ya := conj_mono (S.N_mono (Nat.le_succ i)) (show Conj (relN S.Rel i) Y A from ha)
  have c' := conj_trans c ya
  have a : FreeGroup.mk A ^ n ∉ N := fun h => live (conj_pow_mem c' h)
  have cy := cycl_of_ihUpper S le_rfl hj₀ hcan (fun h => a (S.N_mono (Nat.le_succ i) h))
  let L := W ++ prod A (M-j₀)
  have shape : ∀ j, M ≤ j → S.can i (prod Y j) = L++prod A (j-M)++Z := by
    intro j hj
    change S.can i (List.replicate j Y).flatten = _
    rw [hcan j hj,show j-j₀=(M-j₀)+(j-M) by omega,flatten_replicate_add]
    simp only [L,prod,List.append_assoc]
  refine ⟨A,cy,⟨L,Z,?_⟩,c',fun q B h b e => ?_⟩
  · intro j
    have t := shape (j+M) (by omega)
    rw [Nat.add_sub_cancel] at t
    have u := S.can_mem i le_rfl (prod Y (j+M))
    rw [t] at u
    change _ ∈ (setData T D).Can i at u
    rwa [setData_Can_of_le T D le_rfl] at u
  · exact (s.period shape q).trans (Nat.find_min' ex (show P h from
      ⟨B,conj_trans (conj_trans c' (conj_rot A q)) b,e⟩))

end Burnside253.Repeat
