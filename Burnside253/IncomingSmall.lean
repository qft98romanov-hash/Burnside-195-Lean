-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice

namespace Burnside253.Incoming
open Descending Adaptive
variable {A : Chain} {n : ℤ} {i : ℕ} {s : Bool} {c : Cell}

/-- A continuing request forces every cell to have a long reading,
including the cells with the opposite value of the requested bit. -/
theorem long_cell (ht : c.t.Good n) (cheap : Cheap c) {j : ℕ}
    (hc : c.calc.Continues n (phase c j) s) (a i b : Bool) :
    c.t.H n - (if c.a ≤ c.t.p then 98 else 104)*(c.t.p:ℤ) < 2*c.t.F a i b := by
  obtain ⟨⟨b',l',h'⟩,b'',h''⟩ := Site.sides hc
  have bad := h'' a
  split
  · next le =>
    have shrink : c.calc = mixed c.t := ite_eq_left le
    rw [shrink,Site.level,mixed_R,mixed_H] at h' bad
    simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add,Site.R] at h' bad
    have := ht.pos
    by_cases hs : i = s
    · subst i
      have := (ht.sum false s b'').1
      have := (ht.sum true s b'').1
      have := cheap le (!a) a s b''
      have := ht.col a s b'' b
      cases a <;> simp only [Bool.not_true,Bool.not_false] at * <;>
        split at bad <;> omega
    · have eq : i = !s := by cases i <;> cases s <;> simp_all
      subst i
      have := (ht.sum false s b').1
      have := (ht.sum true s b').1
      have := cheap le (!a) a (!s) b'
      have := ht.col a (!s) b' b
      cases a <;> simp only [Bool.not_true,Bool.not_false] at * <;>
        split at h' <;> omega
  · next large =>
    simp only [phase,large,Cell.calc,Site.level,Site.R,↓reduceIte] at h' bad
    by_cases hs : i = s
    · subst i
      have := (ht.sum a s b'').1
      have := ht.col a s b'' b
      omega
    · have eq : i = !s := by cases i <;> cases s <;> simp_all
      subst i
      have := (ht.sum l' s b').1
      have := ht.col l' (!s) b' b
      have := ht.row l' a (!s) b
      omega

theorem above61 (ht : c.t.Good n) (cheap : Cheap c) (hn : 233 ≤ n) {j : ℕ}
    (hc : c.calc.Continues n (phase c j) s) (a i b : Bool) :
    (if c.a ≤ c.t.p then 123 else 129)*(c.t.p:ℤ) < 2*c.t.F a i b := by
  have bound : 233*(c.t.p:ℤ) ≤ c.t.H n :=
    mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have e := long_cell ht cheap hc a i b
  by_cases le : c.a ≤ c.t.p <;> simp only [le,↓reduceIte] at e ⊢ <;> omega

/-- The actual column propagates acceptance from the end of the ray.
An initial test at a smaller site need not succeed in both columns. -/
theorem Valid.profile (h : Valid A n) (x : State)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F (x (i-1)) (x i) (x (i+1)) ≤ t.H n - 44*t.p)
    (d : Bool) (j : ℕ) : request n (walk A j d) 0 (x j) = true := by
  suffices aux : ∀ k j, room A j d < k → request n (walk A j d) 0 (x j) = true from
    aux _ _ (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro j len
    by_cases hj : live A j
    · have shorter : room A (next j d) d < k := by
        unfold live at hj
        cases d <;> simp [room,next] at len ⊢ <;> omega
      have bound := small j hj
      have bound' : 2*(paySite A j true).F (x (j-1)) (x j) (x (j+1)) ≤
          (paySite A j true).H n - 44*(paySite A j true).p := by
        have paid := pay_band A j true (x (j-1)) (x j) (x (j+1))
        have sum := (h.table j hj true).sum (x (j-1)) (x j) (x (j+1))
        have per : (paySite A j true).p = (site A j true).p := rfl
        simp only [Site.H,per] at sum bound paid ⊢
        omega
      clear bound
      have bound := bound'
      have sum := ((pay_good h.toGood hj true).sum (x (j-1)) (x j) (x (j+1))).1
      have least : (paySite A j true).F (x (j-1)) (x j) (x (j+1)) ≤
          (paySite A j true).F (x (j-1)) (!(x j)) (x (j+1)) := by
        omega
      rw [walk_eq hj]
      have ok := ih _ shorter
      have more (d : Bool) (l : Bool)
          (h : 2*(paySite A j d).F l (x j) (x (next j d)) ≤
            (paySite A j d).H n - 44*(paySite A j d).p)
          (ht : (paySite A j d).Good n) (le : (paySite A j d).q ≤ (paySite A j d).p) :
          (paySite A j d).F l (x j) (x (next j d)) ≤ (paySite A j d).F l (!(x j)) (!(x (next j d))) := by
        have := (ht.sum l (x j) (!(x (next j d)))).1
        have := ht.small le l (x j) (!(x (next j d))) (x (next j d))
        omega
      cases d
      · have lb : 2*(paySite A j false).F (x (j+1)) (x j) (x (j-1)) ≤
            (paySite A j false).H n - 44*(paySite A j false).p := by
          rw [pay_flip A j false]
          exact bound
        rw [pay_flip A j true (x (j-1)), pay_flip A j true (x (j-1))] at least
        exact winner (c:=atSite A j false) (l:=x (j+1)) (b:=x (j-1))
          (pay_good h.toGood hj false) (cheap_at h.toGood hj _) (h.walk_good _ _) least ok
          (fun le _ => more false _ lb (pay_good h.toGood hj false) le)
      · exact winner (c:=atSite A j true) (l:=x (j-1)) (b:=x (j+1))
          (pay_good h.toGood hj true) (cheap_at h.toGood hj _) (h.walk_good _ _) least ok
          (fun le _ => more true _ bound (pay_good h.toGood hj true) le)
    · have emp : walk A j d = [] := by
        unfold walk
        cases room A j d <;> simp [routeCells,hj]
      rw [emp]; rfl

theorem Valid.agree (h : Valid A n) (x : State)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F (x (i-1)) (x i) (x (i+1)) ≤ t.H n - 44*t.p) :
    ∀ i, live A i → solve A n i = x i := by
  have yes (j : ℕ) (_ : live A j) (d : Bool) := h.profile x small d j
  apply descending (A:=A) (P:=fun i => solve A n i = x i)
  intro j hj ih
  have usable (d : Bool) : Usable A n j d (x (next j d)) := by
    by_cases hs : silent A j d
    · exact Or.inl hs
    · right
      have hv : live A (next j d) := by
        by_contra no; exact hs (Or.inl no)
      by_cases bigger : (entry A j).p < (entry A (next j d)).p
      · simp [allow,hs,bigger,ih _ hv bigger]
      · simpa [allow,hs,bigger] using yes _ hv d
  obtain ⟨l,b,w⟩ := h.best hj
  have lower := (h.rectangle hj (usable false) (usable true) w).2.2.2
  have bound := small j hj
  by_contra ne
  have eq : (!solve A n j) = x j := by
    cases e : solve A n j <;> cases e' : x j <;> simp [e,e'] at ne ⊢
  rw [eq] at lower
  exact not_lt_of_ge bound lower

theorem Valid.zero (h : Valid A n)
    (small : ∀ i, live A i →
      let t := site A i true
      2*t.F false false false ≤ t.H n - 44*t.p) :
    ∀ i, solve A n i = false := by
  intro j
  by_cases hj : live A j
  · exact h.agree (fun _ => false) small j hj
  · exact outside hj n


end Burnside253.Incoming
