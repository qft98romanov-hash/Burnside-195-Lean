-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Sweep

/-! A left-to-right minimax sweep. The final site has no free
neighbour, hence its minimax value is a genuine minimum.
This is the table part of the right representative lemma. -/

namespace Burnside253.Sweep
open Descending Adaptive Relation

variable {A : Chain} {n : ℤ} {x : State} {i k : ℕ}

def leftPlan (A : Chain) (x : State) : ℕ → Bool
  | 0 => x 0
  | k+1 => choose (site A (k+1) false) (leftPlan A x k)

def leftTarget (A : Chain) (x : State) : State := fun i =>
  if live A i then leftPlan A x i else x i

theorem left_out (A : Chain) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = leftTarget A x i := by simp [leftTarget,hi]

theorem left_eq (x : State) (hi : live A i) :
    leftTarget A x i = choose (site A i false) (leftTarget A x (i-1)) := by
  have prev : leftTarget A x (i-1) = leftPlan A x (i-1) := by
    by_cases zero : i-1 = 0
    · rw [zero,← left_out A x _ (by unfold live; omega),leftPlan]
    · have h : live A (i-1) := by unfold live at *; omega
      simp [leftTarget,h]
  rw [prev,leftTarget,ite_eq_left hi]
  cases i with
  | zero => exact (Nat.lt_irrefl _ hi.1).elim
  | succ j => rfl

theorem left_core (g : Good A n) (x : State) : Width A n 41 (leftTarget A x) := by
  intro i hi
  unfold bound len
  rw [left_eq x hi]
  exact (chosen_bound (g.table i hi false) (leftTarget A x (i+1)) _).le

theorem left_min (g : Good A n) (hi : live A i) (e : i = A.length) (x : State) (s : Bool) :
    len A (leftTarget A x) i ≤
      (site A i true).F (leftTarget A x (i-1)) s (leftTarget A x (i+1)) := by
  have endpoint := g.endpoint i hi true (by simp [next,live,e])
  have eq (z : Bool) :
      worst (site A i false) z (leftTarget A x (i-1)) =
        (site A i true).F (leftTarget A x (i-1)) z (leftTarget A x (i+1)) := by
    change max ((site A i true).F (leftTarget A x (i-1)) z false)
      ((site A i true).F (leftTarget A x (i-1)) z true) = _
    cases leftTarget A x (i+1) <;> rw [endpoint _ z,max_self]
  unfold len
  rw [← eq,← eq,left_eq x hi]
  exact chosen_le _ _ _

theorem left_last (g : Good A n) (x : State) (hi : live A i) (e : i = A.length) :
    2 * len A (leftTarget A x) i < (n+20)*(site A i true).p := by
  have cheap := left_min g hi e x (!(leftTarget A x i))
  have sum := ((g.table _ hi true).sum (leftTarget A x (i-1))
    (leftTarget A x i) (leftTarget A x (i+1))).2
  unfold Site.H at sum
  unfold len at cheap ⊢
  rw [add_mul]
  omega

/-- The interpolation between the two core states need not follow the
minimax scan itself. Choosing the orientation keeps the last site in
the core on the *entire* connecting path. -/
theorem right_rep (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x) :
    ∃ y, Width A n 41 y ∧ (∀ i, live A i → i = A.length → bound A n 20 y i) ∧
      EqvGen (Edge A 22 (Guard A n 41)) x y := by
  exact ⟨leftTarget A x,left_core g x,fun _ hi e => (left_last g x hi e).le,
    connect g (by omega) hx (left_core g x) (left_out A x)⟩

/-- If the final site was too long, either possible value after the
preceding choices still has more than 52 periods. In particular the
chosen representative does not lose its final mark. -/
theorem last_survives (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x)
    (hi : live A i) (e : i = A.length) (big : ¬bound A n 20 x i) (s : Bool) :
    52 * (site A i true).p <
      (site A i true).F (leftTarget A x (i-1)) s (leftTarget A x (i+1)) := by
  have init := hx i hi
  unfold bound len at init big
  rw [add_mul] at init big
  rw [← left_out A x (i+1) (by simp [live,e])]
  have gl := g.table i hi true
  have base : 229 * ((site A i true).p:ℤ) ≤ (site A i true).H n :=
    mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have le := gl.row (leftTarget A x (i-1)) (x (i-1)) (x i) (x (i+1))
  have ge := gl.row (x (i-1)) (leftTarget A x (i-1)) (x i) (x (i+1))
  have sum := (gl.sum (leftTarget A x (i-1)) (x i) (x (i+1))).1
  unfold Site.H at sum base
  by_cases same : s = x i
  · rw [same]; omega
  · have neq : s = !(x i) := by cases s <;> cases a : x i <;> simp_all
    rw [neq]; omega

/-- If the final mark has at least 52 periods at the start, it has at
least that many at the end. If already short enough, no change is made. -/
theorem right_rep_marked (g : Good A n) (hn : 229 ≤ n) (hx : Width A n 41 x)
    (marked : ∀ i, live A i → i = A.length → 52 * (site A i true).p ≤ len A x i) :
    ∃ y, Width A n 41 y ∧ (∀ i, live A i → i = A.length →
      52 * (site A i true).p ≤ len A y i ∧ bound A n 20 y i) ∧
      EqvGen (Edge A 22 (Guard A n 41)) x y := by
  by_cases small : ∀ i, live A i → i = A.length → bound A n 20 x i
  · exact ⟨x,hx,fun i hi e => ⟨marked i hi e,small i hi e⟩,.refl _⟩
  refine ⟨leftTarget A x,left_core g x,?_,connect g (by omega) hx (left_core g x) (left_out A x)⟩
  intro i hi e
  have big : ¬bound A n 20 x i := by
    intro h
    apply small
    intro j _ hj
    rwa [show j = i by omega]
  exact ⟨(last_survives g hn hx hi e big (leftTarget A x i)).le,
    (left_last g x hi e).le⟩

/-- After a left extension the first position alone may exceed the
core width. A distinct rightmost position starts at offset at most 20. -/
def LeftInput (A : Chain) (n : ℤ) (x : State) : Prop :=
  (∀ i, live A i → bound A n (if i = 1 then 61 else 41) x i) ∧
  (∀ i, live A i → i = A.length → 2 ≤ A.length → bound A n 20 x i)

theorem left_guard (g : Good A n) (hx : LeftInput A n x) (k : ℕ) :
    Guard A n 62 (mix (leftTarget A x) x k) := by
  have done (i : ℕ) (hi : live A i) (h : i ≤ k) :
      bound A n 41 (mix (leftTarget A x) x k) i := by
    unfold bound
    rw [mixed_left h,left_eq x hi]
    exact (chosen_bound (g.table i hi false) (mix (leftTarget A x) x k (i+1)) _).le
  have first (i : ℕ) (hi : live A i) (e : i = 1) (h : k < i) :
      bound A n 61 (mix (leftTarget A x) x k) i := by
    rw [show k = 0 by omega,mix_zero (A:=A) (fun j hj => (left_out A x j hj).symm)]
    simpa only [e,↓reduceIte] using hx.1 i hi
  constructor
  · intro i hi
    rcases le_or_gt i k with h|h
    · exact (done i hi h).mono (by decide)
    by_cases e : i = 1
    · exact (first i hi e h).mono (by decide)
    · exact mix_right_bound g hi h (by simpa only [e,↓reduceIte] using hx.1 i hi)
  · intro i hi e
    rcases le_or_gt i k with h|h
    · exact (done i hi h).mono (by decide)
    by_cases one : i = 1
    · exact (first i hi one h).mono (by decide)
    have last := hx.2 i hi e (by omega)
    unfold bound at last ⊢
    unfold len at last
    rw [mixed_right h,add_mul]
    rw [add_mul] at last
    have := (g.table i hi true).row (mix (leftTarget A x) x k (i-1)) (x (i-1)) (x i) (x (i+1))
    omega

/-- Direct left-to-right traversal. The source test is made before
the corresponding site is installed, so the threshold H−20.5 is
available even though the rightmost image is allowed to move. -/
theorem left_walk (g : Good A n) {c : ℤ} (hc : c ≤ n-41) (hx : LeftInput A n x) :
    ReflTransGen (Edge A c (Guard A n 62)) x (leftTarget A x) := by
  have out := fun i hi => (left_out A x i hi).symm
  let z := mix (leftTarget A x) x
  suffices aux : ∀ k, k ≤ A.length → ReflTransGen (Edge A c (Guard A n 62)) x (z k) by
    simpa only [z,mix_last out] using aux _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [show z 0 = x from mix_zero out]
  | succ j ih =>
    intro hj
    have hl : live A (j+1) := ⟨Nat.succ_pos _,hj⟩
    have now : z j (j+1) = x (j+1) := by simp [z,mix]
    have after : z (j+1) (j+1) = leftTarget A x (j+1) := by simp [z,mix]
    have update : z (j+1) = Function.update (z j) (j+1) (leftTarget A x (j+1)) := by
      funext i
      by_cases e : i = j+1
      · subst i; rw [Function.update_self,after]
      · rw [Function.update_of_ne e]
        simp only [z,mix,show i ≤ j+1 ↔ i ≤ j by omega]
    by_cases eq : x (j+1) = leftTarget A x (j+1)
    · rw [update,← eq,← now,Function.update_eq_self]
      exact ih (by omega)
    have ne : leftTarget A x (j+1) = !(x (j+1)) := by
      cases a : x (j+1) <;> cases b : leftTarget A x (j+1) <;> simp [a,b] at eq ⊢
    apply ReflTransGen.tail (ih (by omega))
    refine ⟨left_guard g hx j,left_guard g hx (j+1),_,hl,?_,?_⟩
    · have need : x (j+1) ≠ choose (site A (j+1) false) (leftTarget A x j) := by
        rw [left_eq x hl] at eq
        exact eq
      have big := chosen_turn (g.table _ hl false) (x (j+1+1)) _ _ need
      rw [show z j = mix (leftTarget A x) x (j+1-1) from rfl,mix_after hl.1]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)) big
    · rw [now,← ne]; exact update

theorem extend_left (g : Good A n) (hn : 229 ≤ n) (hx : LeftInput A n x) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 22 (Guard A n 62)) x y :=
  ⟨leftTarget A x,left_core g x,to_eqv (left_walk g (by omega) hx)⟩

end Burnside253.Sweep

