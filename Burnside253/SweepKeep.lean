-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Sweep

/-!
# A sweep with a higher source threshold

Keep the current bit whenever its worst possible length already lies
strictly below μ. If we do switch, the old length exceeds μ−21 =
H−0.5. This refinement does not require the two sweeps from different
starting states to end at the same bit vector.
-/
namespace Burnside253.Sweep
open Descending Adaptive Relation
variable {A : Chain} {t : Site} {n c r : ℤ} {x : State} {i k : ℕ} {P : State → Prop}

def keep (t : Site) (n : ℤ) (s b : Bool) : Bool :=
  if 2 * worst t s b < (n+41) * (t.p : ℤ) then s else choose t b

theorem keep_bound (g : t.Good n) (l s b : Bool) :
    2 * t.F l (keep t n s b) b < (n+41) * (t.p : ℤ) := by
  unfold keep
  split
  · have := le_worst t l s b
    omega
  · exact chosen_bound g l b

theorem keep_turn (g : t.Good n) (l s b : Bool) (ne : s ≠ keep t n s b) :
    (n-1)*(t.p : ℤ) < 2 * t.F l s b := by
  have low : (n+41)*(t.p : ℤ) ≤ 2 * worst t s b := by
    by_contra! bad
    exact ne (by simp [keep,bad])
  have := worst_le g l s b
  rw [add_mul] at low
  rw [sub_mul,one_mul]
  omega

def keepPlan (A : Chain) (n : ℤ) (x : State) : ℕ → Bool
  | 0 => x (A.length+1)
  | k+1 => keep (site A (A.length-k) true) n (x (A.length-k)) (keepPlan A n x k)

def keepTarget (A : Chain) (n : ℤ) (x : State) : State := fun i =>
  if live A i then keepPlan A n x (A.length+1-i) else x i

theorem keep_out (A : Chain) (n : ℤ) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = keepTarget A n x i := by simp [keepTarget,hi]

theorem keep_eq (n : ℤ) (x : State) (hi : live A i) :
    keepTarget A n x i = keep (site A i true) n (x i) (keepTarget A n x (i+1)) := by
  obtain ⟨pos,le⟩ := hi
  have succ : keepTarget A n x (i+1) = keepPlan A n x (A.length-i) := by
    by_cases eq : i = A.length
    · subst i
      rw [← keep_out A n x _ (by unfold live; omega),Nat.sub_self,keepPlan]
    · simp [keepTarget,show live A (i+1) from ⟨by omega,by omega⟩]
  rw [succ,keepTarget,ite_eq_left (show live A i from ⟨pos,le⟩),
    show A.length+1-i = A.length-i+1 by omega,keepPlan,show A.length-(A.length-i) = i by omega]

theorem keep_target_core (g : Good A n) (x : State) : Width A n 41 (keepTarget A n x) := by
  intro i hi
  unfold bound len
  rw [keep_eq n x hi]
  exact (keep_bound (g.table _ hi true) _ _ _).le

theorem keep_walk (g : Good A n) (hc : c ≤ n-1) (x : State)
    (safe : ∀ k, k ≤ A.length → P (mix x (keepTarget A n x) k)) :
    ReflTransGen (Edge A c P) x (keepTarget A n x) := by
  apply walk (keep_out A n x) safe
  intro i hi ne
  rw [keep_eq n x hi] at ne
  rw [mix_here]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _))
    (keep_turn (g.table _ hi true) _ _ _ ne)

/-- At n = 191 each nontrivial step still exceeds 95 periods. -/
theorem core_keep (g : Good A n) (hn : 191 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Flip A 190) x y := by
  refine ⟨keepTarget A n x,keep_target_core g x,?_⟩
  have h := keep_walk (P := fun _ => True) (c:=190) g (by omega) x (fun _ _ => trivial)
  exact ReflTransGen.mono (r := Edge A 190 (fun _ => True)) (p := Flip A 190)
    (fun _ _ e => e.2.2) _ _ h

theorem keep_guard (g : Good A n) (low : 41 ≤ r) (up : r ≤ 83)
    (hx : ∀ i, live A i → bound A n (if i = A.length then r else 41) x i)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n r (mix x (keepTarget A n x) k) := by
  have done (i : ℕ) (hi : live A i) (h : k < i) :
      bound A n 41 (mix x (keepTarget A n x) k) i := by
    unfold bound
    rw [mixed_right h,keep_eq n x hi]
    exact (keep_bound (g.table _ hi true) _ _ _).le
  have last (i : ℕ) (hi : live A i) (e : i = A.length) :
      bound A n r (mix x (keepTarget A n x) k) i := by
    rcases lt_or_eq_of_le hk with h | h
    · exact (done i hi (by omega)).mono low
    · rw [h,mix_last (keep_out A n x)]
      simpa only [e,↓reduceIte] using hx i hi
  refine ⟨?_,last⟩
  intro i hi
  by_cases e : i = A.length
  · exact (last i hi e).mono up
  · rcases le_or_gt i k with h | h
    · exact mix_left_bound g hi h (by simpa only [e,↓reduceIte] using hx i hi)
    · exact (done i hi h).mono (by decide)

theorem extend_keep (g : Good A n) (hn : 191 ≤ n)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 190 (Guard A n 61)) x y :=
  ⟨keepTarget A n x,keep_target_core g x,to_eqv (keep_walk g (by omega) x
    (keep_guard g (by decide) (by decide) hx))⟩

/-- A sweep starting at a selected word (offset 44) needs at most offset
86. More generally the unprocessed prefix can gain 21 periods. -/
theorem keep_width (g : Good A n) (lo : 41 ≤ r) (hx : Width A n r x)
    (k : ℕ) : Width A n (r+42) (mix x (keepTarget A n x) k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · have old := hx _ hi
    unfold bound at old ⊢
    unfold len at old
    rw [mixed_left h,← add_assoc,add_mul]
    have := (g.table _ hi true).col (x (i-1)) (x i)
      (mix x (keepTarget A n x) k (i+1)) (x (i+1))
    omega
  · exact (mix_right_bound g hi h (keep_target_core g x _ hi)).mono (by omega)

theorem core_keep_width (g : Good A n) (hn : 191 ≤ n) (lo : 41 ≤ r) (hx : Width A n r x) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Edge A 190 (Width A n (r+42))) x y :=
  ⟨keepTarget A n x,keep_target_core g x,
    keep_walk g (by omega) x (fun k _ => keep_width g lo hx k)⟩

end Burnside253.Sweep

