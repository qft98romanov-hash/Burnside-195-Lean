-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerReserve

/-! The contact invariant is preserved under every ordered step. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B : Config m} {p : ℕ → ℕ} {s : Finset ℕ}

/-- A turn away from the seam translates both of its endpoints by
the same amount. The actual contact is therefore unchanged. -/
theorem Step.stable_touch (ed : Step T D hn N p i A B)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (ne : j ≠ i) (ne' : j+1 ≠ i) : touch N A j = touch N B j := by
  unfold touch
  split
  swap
  · rfl
  next pair =>
    obtain ⟨hj,hj'⟩ := pair
    rcases lt_or_gt_of_ne ne with lo|hi
    · have u := ed.left _ hj lo
      have a := u.same
      have b := (ed.left _ hj' (by omega)).same
      have c := u.loss
      have d := u.gain
      rw [cost,ite_eq_right ne'] at c d
      unfold Span.contact Span.stop
      omega
    · have u := ed.right _ hj' (by omega)
      have a := Front.same (ed.right _ hj hi)
      have b := Front.same u
      have c := Front.loss u
      have d := Front.gain u
      rw [cost,ite_eq_right (by omega : i+1 ≠ j+1),Span.width_reflect,Span.width_reflect] at c d
      have := (old.bar _ hj).bound
      have := (old.bar _ hj').bound
      have := (now.bar _ hj).bound
      have := (now.bar _ hj').bound
      simp only [Span.reflect,Span.contact,Span.stop] at *
      omega

theorem Step.width_balance (ed : Step T D hn N p i A B) (fresh : i ∉ s)
    (hj : On N j) (ne : j ≠ i) :
    (A.s j).width + debt s j (p j) ≤ (B.s j).width + debt (insert i s) j (p j) ∧
    (B.s j).width + debt s j (p j) ≤ (A.s j).width + debt (insert i s) j (p j) := by
  rw [debt_charge fresh hj.1]
  rcases lt_or_gt_of_ne ne with l|r
  · have f := ed.left j hj l
    have := f.loss
    have := f.gain
    omega
  · have f := ed.right j hj r
    have loss := Front.loss f
    have gain := Front.gain f
    simp only [Span.width_reflect] at loss gain
    omega

theorem Reserve.left_need (h : Reserve n N p s A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : i+1 = j) :
    20*p j + (A.s i).contact (A.s j) ≤ (A.s j).width := by
  have lo := h.keep j hj
  have eq : j-1 = i := by omega
  have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
  rw [eq] at f
  rw [remaining,eq,ite_eq_right fresh,f] at lo
  have := charge_ge (p j) ((A.s i).contact (A.s j))
  split_ifs at lo <;> omega

theorem Reserve.right_need (h : Reserve n N p s A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : j+1 = i) :
    20*p j + (A.s j).contact (A.s i) ≤ (A.s j).width := by
  have lo := h.keep j hj
  have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
  rw [near] at f
  rw [remaining,near,ite_eq_right fresh,f] at lo
  have := charge_ge (p j) ((A.s j).contact (A.s i))
  split_ifs at lo <;> omega

private theorem Reserve.other_step (h : Reserve n N p s A)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (hj : On N j) (ne : j ≠ i) :
    (if j ∈ s then 11*p j else 10*p j) + remaining N B (insert i s) j (p j) ≤ (B.s j).width ∧
    (j ∉ s → (B.s j).width + 72*p j ≤ n*p j + spent N B (insert i s) j (p j) + allowance N p j) := by
  have low := h.keep j hj
  have high := h.high j hj
  have pos := hj.1
  by_cases left : j-1 = i
  · have near : i+1=j := by omega
    have keep := ed.stable_touch old now ne (show j+1 ≠ i by omega)
    have hl : On N (j-1) := left.symm ▸ hi
    have c := touch_left (A:=A) hj hl
    have c' := touch_left (A:=B) hj hl
    rw [left] at c c'
    have same : A.w.length-(A.s j).stop = B.w.length-(B.s j).stop :=
      Front.same (ed.right j hj (by omega))
    have loss := ed.side.loss_right sel (old.bar _ hj) (now.bar _ hj) same
      (h.left_need hj hi fresh near)
    simp only [remaining,spent,Finset.mem_insert,ne,left,show j+1 ≠ i by omega,false_or,
      true_or,ite_true,ite_eq_right fresh,c,c',keep] at low high ⊢
    have := charge_ge (p j) ((A.s i).contact (A.s j))
    refine ⟨by split_ifs at low ⊢ <;> omega,?_⟩
    intro nj
    have gain := ed.side.gain_right_paid sel (old.bar _ hj) (now.bar _ hj)
      (old.lt _ _ hi hj (by omega)) same (.inr (h.left_need hj hi fresh near))
    have := high nj
    omega
  by_cases right : j+1 = i
  · have keep := ed.stable_touch old now left (show j-1+1 ≠ i by omega)
    have hr : On N (j+1) := right.symm ▸ hi
    have c := touch_right (A:=A) hj hr
    have c' := touch_right (A:=B) hj hr
    rw [right] at c c'
    have same := (ed.left j hj (by omega)).same
    have loss := ed.side.loss_left sel (old.bar _ hj) (now.bar _ hj) same
      (h.right_need hj hi fresh right)
    simp only [remaining,spent,Finset.mem_insert,ne,right,left,false_or,true_or,ite_true,
      ite_eq_right fresh,c,c',keep] at low high ⊢
    have := charge_ge (p j) ((A.s j).contact (A.s i))
    refine ⟨by split_ifs at low ⊢ <;> omega,?_⟩
    intro nj
    have gain := ed.side.gain_left_paid sel (old.bar _ hj) (now.bar _ hj)
      (old.lt _ _ hj hi (by omega)) same (.inr (h.right_need hj hi fresh right))
    have := high nj
    omega
  have keep₁ := ed.stable_touch old now left (show j-1+1 ≠ i by omega)
  have keep₂ := ed.stable_touch old now ne right
  have eq := ed.width_balance fresh hj ne
  simp only [debt,Finset.mem_insert,left,right,false_or] at eq
  have width : (B.s j).width = (A.s j).width := by omega
  simp only [remaining,spent,Finset.mem_insert,ne,left,right,false_or,keep₁,keep₂,width] at low high ⊢
  exact ⟨low,high⟩

theorem Reserve.clean_after (h : Reserve n N p s A)
    (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (hj : On N j) (nj : j ∉ insert i s) :
    Marked (nextRoots T hn) B.w (p j) (B.s j) (due N B (insert i s) j (p j)) := by
  rw [Finset.mem_insert,not_or] at nj
  have mark := h.stamp j hj nj.2 _ old
  have pos := hj.1
  have prev := old.bar j hj
  have curr := now.bar j hj
  have far (l : j-1 ≠ i) (r : j+1 ≠ i) :
      due N A s j (p j) = due N B (insert i s) j (p j) := by
    have t := ed.stable_touch old now l (show j-1+1 ≠ i by omega)
    have u := ed.stable_touch old now nj.1 r
    simp [due,unpaid,Discount,Finset.mem_insert,nj.1,l,r,t,u]
  rcases lt_or_gt_of_ne nj.1 with l|r
  · have f := ed.left j hj l
    have pre := Marked.take_prefix f.full f.same
    by_cases near : j+1 = i
    · have loss := ed.side.loss_left sel prev curr f.same (h.right_need hj hi fresh near)
      have stable := ed.stable_touch old now (show j-1 ≠ i by omega) (show j-1+1 ≠ i by omega)
      have choice : due N A s j (p j) = due N B (insert i s) j (p j) + 20 ∨
          (due N A s j (p j) = due N B (insert i s) j (p j) + 17 ∧ touch N A j ≤ 2*p j) := by
        by_cases l : j-1 ∈ s <;> by_cases d : touch N B (j-1) ≤ 2*p j <;>
          by_cases c : touch N A j ≤ 2*p j <;>
          simp [due,unpaid,Discount,near,fresh,l,show j-1 ≠ i by omega,stable,d,c]
      rcases choice with eq|⟨eq,small⟩
      swap
      · have c := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
        rw [near] at c
        rw [eq] at mark
        exact mark.pay17 curr f.same pre (by have := prev.large;omega) (by omega)
      rw [eq] at mark
      exact mark.pay_front curr (old.bar i hi) (old.lt _ _ hj hi l) f.same pre loss.le
    rw [far (by omega) near] at mark
    have loss := f.loss
    rw [cost, ite_eq_right near] at loss
    exact mark.copy_front curr f.same pre (by have := prev.large;omega) (by omega)
  · have f := ed.right j hj r
    have pre := Marked.take_prefix (Front.full f) (Front.same f)
    have mark' := mark.mirror (by unfold due unpaid; split_ifs <;> omega) (prev.mirror sel)
    apply Marked.unmirror curr (by unfold due unpaid; split_ifs <;> omega)
    by_cases near : i+1 = j
    · have loss := ed.side.loss_right sel prev curr (Front.same f) (h.left_need hj hi fresh near)
      have eqi : j-1 = i := by omega
      have stable := ed.stable_touch old now (show j ≠ i by omega) (show j+1 ≠ i by omega)
      have choice : due N A s j (p j) = due N B (insert i s) j (p j) + 20 ∨
          (due N A s j (p j) = due N B (insert i s) j (p j) + 17 ∧ touch N A i ≤ 2*p j) := by
        by_cases l : j+1 ∈ s <;> by_cases d : touch N B j ≤ 2*p j <;>
          by_cases c : touch N A i ≤ 2*p j <;>
          simp [due,unpaid,Discount,eqi,fresh,l,show j+1 ≠ i by omega,stable,d,c]
      rcases choice with eq|⟨eq,small⟩
      swap
      · have c := touch_left (A:=A) hj (show On N (j-1) from eqi.symm ▸ hi)
        rw [eqi] at c
        rw [eq] at mark'
        exact mark'.pay17 (curr.mirror sel) (Front.same f) pre
          (by rw [Span.width_reflect];have := prev.large;omega)
          (by simp only [Span.width_reflect];omega)
      rw [eq] at mark'
      apply mark'.pay_front (curr.mirror sel) ((old.bar i hi).mirror sel)
        ((Marked.reflect_lt (old.bar i hi) prev).mpr (old.lt _ _ hi hj r)) (Front.same f) pre
      rw [Square.Span.reflect_contact (old.bar i hi).bound prev.bound]
      exact loss.le
    rw [far (by omega) (by omega)] at mark'
    have loss := Front.loss f
    rw [cost,ite_eq_right near] at loss
    exact mark'.copy_front (curr.mirror sel) (Front.same f) pre
      (by rw [Span.width_reflect];have := prev.large;omega) (by omega)

theorem Reserve.after (h : Reserve n N p s A) (sel : D.Rel = Selection.nextRel T k)
    (old : Ordered (nextRoots T hn) N p A) (now : Ordered (nextRoots T hn) N p B)
    (hi : On N i) (fresh : i ∉ s) (ed : Step T D hn N p i A B)
    (pay : 51*p i + 2 ≤ (B.s i).width + debt s i (p i) + edgeCredit N i (p i)) :
    Reserve n N p (insert i s) B := by
  constructor
  · intro j hj
    by_cases eq : j=i
    · subst j
      have := h.high i hi fresh
      have := old.spent_le (s:=s) hi
      have := (ed.side.cost sel).1
      rw [ite_eq_left (Finset.mem_insert_self i s),ite_eq_left (Finset.mem_insert_self i s),debt_charge fresh hi.1]
      omega
    have low := h.low j hj
    have balance := (ed.width_balance fresh hj eq).1
    simp only [Finset.mem_insert,eq,false_or]
    exact low.trans (Nat.add_le_add_right balance _)
  · intro j hj no
    rw [Finset.mem_insert,not_or] at no
    exact (h.other_step sel old now hi fresh ed hj no.1).2 no.2
  · intro j hj
    by_cases eq : j=i
    · subst j
      rw [if_pos (Finset.mem_insert_self _ _)]
      exact h.center_keep sel old now hi fresh ed.side pay
    simp only [Finset.mem_insert,eq,false_or]
    exact (h.other_step sel old now hi fresh ed hj eq).1
  · intro j hj nj F ord
    exact (h.clean_after sel old now hi fresh ed hj nj).reroot (ord.bar j hj)

  · intro j mj
    rcases Finset.mem_insert.mp mj with rfl|old
    · exact hi
    · exact h.inside _ old

end Burnside253.Paths.Track
