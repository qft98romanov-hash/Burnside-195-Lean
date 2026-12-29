-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GapReserve
/-! If a mark from the original list lies strictly between two readings,
the first intervening mark is protected on the left and the last one
is protected on the right. In the case of a single intervening mark
the two protections combine by additivity. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k i j r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    {I J : Span} {F : Roots (Fin m × Bool)}

namespace Cube
variable (g : Cube T D hn N p O)

private theorem no_left (bar : Bar (nextRoots T hn) (g.v x).w r I)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (hi : On N i) (lt : I.start < ((g.v x).s i).start)
    (first : ∀ t, On N t → t < i → ((g.v x).s t).start ≤ I.start) :
    g.w (Function.update x (i-1) false) i = g.w x i := by
  by_cases prev : On N (i-1)
  swap
  · unfold w
    rw [show g.v (Function.update x (i-1) false) = g.v x by
      apply g.agree
      intro t ht
      exact Function.update_of_ne (by rintro rfl; contradiction) ..]
  have hi' := hi.1
  rcases (first _ prev (by omega)).eq_or_lt with eq|low
  · rw [←off _ prev eq,Function.update_eq_self]
  have gap : Gap N (g.v x) (i-1) I := by
    refine ⟨prev.2,?_,?_⟩
    · intro t ht le
      rcases le.eq_or_lt with rfl|a
      · exact low
      exact ((g.valid _).lt _ _ ht prev a).trans low
    · intro t ht gt
      rcases (show i ≤ t by omega).eq_or_lt with rfl|a
      · exact lt
      exact lt.trans ((g.valid _).lt _ _ hi ht a)
  have e := congrArg Span.width (g.gap_back_mark bar gap long (by rw [Nat.sub_add_cancel hi'];exact hi))
  simp only [Span.width_reflect,Nat.sub_add_cancel hi'] at e
  exact e

private theorem no_right (bar : Bar (nextRoots T hn) (g.v x).w r I)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (hi : On N i) (lt : ((g.v x).s i).start < I.start)
    (last : ∀ t, On N t → i < t → I.start ≤ ((g.v x).s t).start) :
    g.w (Function.update x (i+1) false) i = g.w x i := by
  by_cases succ : On N (i+1)
  swap
  · unfold w
    rw [show g.v (Function.update x (i+1) false) = g.v x by
      apply g.agree
      intro t ht
      exact Function.update_of_ne (by rintro rfl; contradiction) ..]
  rcases (last _ succ (by omega)).eq_or_lt with eq|low
  · rw [←off _ succ eq.symm,Function.update_eq_self]
  have gap : Gap N (g.v x) i I := by
    refine ⟨hi.2,?_,?_⟩
    · intro t ht le
      rcases le.eq_or_lt with rfl|a
      · exact lt
      exact ((g.valid _).lt _ _ ht hi a).trans lt
    · intro t ht gt
      rcases (show i+1 ≤ t by omega).eq_or_lt with rfl|a
      · exact low
      exact low.trans ((g.valid _).lt _ _ succ ht a)
  exact congrArg Span.width (g.gap_front_mark bar gap long hi)

private theorem mark_restore (hi : On N i) (x : State) (j : ℕ) (ne : i ≠ j)
    (eq : g.w (Function.update x j false) i = g.w x i)
    (mark : g.mark (Function.update x j false) i 47) : g.mark x i 47 := by
  by_cases hj : On N j
  swap
  · have e : g.v (Function.update x j false) = g.v x := by
      apply g.agree
      intro u hu
      exact Function.update_of_ne (by rintro rfl;contradiction) ..
    unfold Cube.mark at *
    rwa [e] at mark
  cases bit : x j
  · rwa [←bit,Function.update_eq_self] at mark
  have step := g.pair hj x
  rw [←bit,Function.update_eq_self] at step
  have old := (g.valid (Function.update x j false)).bar _ hi
  have now := (g.valid x).bar _ hi
  rcases lt_or_gt_of_ne ne with lt|gt
  · have h := step.left _ hi lt
    exact Marked.copy_front mark now h.same (Marked.take_prefix h.full h.same)
      (by have := old.1;omega) eq.le
  · have h := step.right _ hi gt
    have rev := Marked.mirror mark (by decide) (old.mirror g.rules.selected)
    exact Marked.unmirror now (by decide)
      (rev.copy_front (now.mirror g.rules.selected) (Front.same h)
        (Marked.take_prefix (Front.full h) (Front.same h))
        (by rw [Span.width_reflect];have := old.1;omega) eq.le)

theorem mark_clear (hi : On N i) (initial : g.mark zero i 47) (x : State)
    (l : x (i-1) = false) (r : x (i+1) = false) : g.mark x i 47 := by
  by_cases act : x i = true
  · apply Marked.of_long ((g.valid x).bar _ hi)
    have low := (g.valid x).turned i hi (by simp [hi,act])
    simp [debt,l,r] at low
    omega
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    apply g.mark_restore hi x j (by omega) eq
    exact mark_clear hi initial (Function.update x j false)
      (by rw [Function.update_of_ne (show i-1 ≠ j by omega)];exact l)
      (by rw [Function.update_of_ne (show i+1 ≠ j by omega)];exact r)
  have same : g.v x = g.v zero := by
    apply g.agree
    intro j hj
    by_contra! bad
    have yes : x j = true := by simpa [zero] using bad
    have diff : j ≠ i := by rintro rfl; contradiction
    have diff' : j ≠ i-1 := by intro e;rw [e,l] at yes;contradiction
    have diff'' : j ≠ i+1 := by intro e;rw [e,r] at yes;contradiction
    exact h ⟨j,mem_active.mpr ⟨hj,yes⟩,by omega⟩
  unfold mark at *
  rwa [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

theorem no_losses (hi : On N i) (initial : g.mark zero i 47)
    (left : g.w (Function.update x (i-1) false) i = g.w x i)
    (right : g.w (Function.update x (i+1) false) i = g.w x i) :
    g.mark x i 47 := by
  let a := Function.update (Function.update x (i-1) false) (i+1) false
  have pos := hi.1
  have top : g.w a i = g.w x i := by
    have add := g.additive hi (x i)
    rw [g.reduce hi,g.reduce hi x] at left right
    rw [g.reduce hi a,g.reduce hi x]
    simp only [a,Function.update_self,Function.update_of_ne (show i-1 ≠ i+1 by omega),
      Function.update_of_ne (show i+1 ≠ i-1 by omega),Function.update_of_ne (show i ≠ i+1 by omega),
      Function.update_of_ne (show i ≠ i-1 by omega)] at left right ⊢
    cases el : x (i-1) <;> cases er : x (i+1) <;> rw [el,er] at left right <;> omega
  apply g.mark_restore hi x (i-1) (by omega) left
  apply g.mark_restore hi _ (i+1) (by omega) (top.trans left.symm)
  exact g.mark_clear hi initial a (by simp [a,show i-1 ≠ i+1 by omega]) (by simp [a])

theorem wide_hidden
    (initial : ∀ i, On N i → g.mark zero i 47)
    (left : Bar (nextRoots T hn) (g.v x).w r I) (right : Bar (nextRoots T hn) (g.v x).w w J)
    (long : Marked (nextRoots T hn) (g.v x).w r I 30) (long' : Marked (nextRoots T hn) (g.v x).w w J 30)
    (off : ∀ t, On N t → ((g.v x).s t).start = I.start → x t = false)
    (off' : ∀ t, On N t → ((g.v x).s t).start = J.start → x t = false)
    (hidden : ∃ i, On N i ∧ I.start < ((g.v x).s i).start ∧ ((g.v x).s i).start < J.start) :
    WideGap (nextRoots T hn) (g.v x).w I J := by
  let P := fun i => On N i ∧ I.start < ((g.v x).s i).start ∧ ((g.v x).s i).start < J.start
  let a := Nat.find hidden
  let b := Nat.findGreatest P N
  obtain ⟨ha,la,ra⟩ : P a := Nat.find_spec hidden
  obtain ⟨hb,lb,rb⟩ : P b := Nat.findGreatest_spec ha.2 (P:=P) ⟨ha,la,ra⟩
  have l := g.no_left left long off ha la (by
    intro t ht lt
    by_contra! bad
    exact lt.not_ge (Nat.find_min' hidden ⟨ht,bad,((g.valid x).lt _ _ ht ha lt).trans ra⟩))
  have r := g.no_right right long' off' hb rb (by
    intro t ht gt
    by_contra! bad
    exact gt.not_ge (Nat.le_findGreatest ht.2 (P:=P) ⟨ht,lb.trans ((g.valid x).lt _ _ hb ht gt),bad⟩))
  refine ⟨_,_,(g.valid x).bar _ ha,la,ra,?_⟩
  rcases (show a ≤ b from Nat.le_findGreatest ha.2 (P:=P) ⟨ha,la,ra⟩).eq_or_lt with eq|lt
  · rw [eq] at l ha ⊢
    exact .inl (g.no_losses ha (initial _ ha) l r).width
  right
  refine ⟨?_,_,_,(g.valid x).bar _ hb,(g.valid x).lt _ _ ha hb lt,rb,?_⟩
  · exact (g.restore29 ha x (a-1) (by have := ha.1;omega) l
      ((g.valid _).beside_mark (i:=a-1) ha (by simp) (.inr (Nat.sub_add_cancel ha.1)))).width
  · exact (g.restore29 hb x (b+1) (by omega) r
      ((g.valid _).beside_mark (i:=b+1) hb (by simp) (.inl rfl))).width
end Cube
end Burnside253.Paths.Track
