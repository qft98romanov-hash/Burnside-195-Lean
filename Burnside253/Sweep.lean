-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Descending

/-!
# A finite sweep through the tables

All width offsets and turn thresholds are doubled. A path uses actual
single-bit updates at live indices, so even the values of the state
outside the chain are preserved. No fresh occurrences are modeled by
the tables. Their bound is needed separately in the passage to words.
-/

namespace Burnside253.Sweep
open Descending Adaptive Relation

variable {A : Chain} {n q r c : ℤ} {x y : State} {i k : ℕ} {P : State → Prop}

def len (A : Chain) (x : State) (i : ℕ) : ℤ :=
  (site A i true).F (x (i-1)) (x i) (x (i+1))

def bound (A : Chain) (n q : ℤ) (x : State) (i : ℕ) : Prop :=
  2 * len A x i ≤ (n + q) * (site A i true).p

def Width (A : Chain) (n q : ℤ) (x : State) : Prop :=
  ∀ i, live A i → bound A n q x i

def Guard (A : Chain) (n r : ℤ) (x : State) : Prop :=
  Width A n 83 x ∧ ∀ i, live A i → i = A.length → bound A n r x i

def Flip (A : Chain) (c : ℤ) (x y : State) : Prop :=
  ∃ i, live A i ∧ c * (site A i true).p < 2 * len A x i ∧
    y = Function.update x i (!(x i))

def Edge (A : Chain) (c : ℤ) (P : State → Prop) (x y : State) : Prop :=
  P x ∧ P y ∧ Flip A c x y

theorem Flip.outside (h : Flip A c x y) (j : ℕ) (hj : ¬live A j) : x j = y j := by
  obtain ⟨i,hi,_,rfl⟩ := h
  rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]

theorem path_outside (h : ReflTransGen (Flip A c) x y) (j : ℕ) (hj : ¬live A j) :
    x j = y j := by
  induction h with
  | refl => rfl
  | tail _ e ih => exact ih.trans (e.outside j hj)

theorem edge_outside (h : EqvGen (Edge A c P) x y) (j : ℕ) (hj : ¬live A j) :
    x j = y j := by
  induction h with
  | rel _ _ h => exact h.2.2.outside j hj
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem bound.mono (hb : bound A n q x i) (h : q ≤ r) : bound A n r x i :=
  hb.trans (mul_le_mul_of_nonneg_right (add_le_add_right h n) (Int.natCast_nonneg _))

theorem Width.mono (hx : Width A n q x) (h : q ≤ r) : Width A n r x :=
  fun i hi => (hx i hi).mono h

/-- The first k positions still have their original values. -/
def mix (x y : State) (k : ℕ) : State := fun j => if j ≤ k then x j else y j

theorem mix_last (out : ∀ i, ¬live A i → x i = y i) :
    mix x y A.length = x := by
  funext j
  unfold mix
  split
  · rfl
  · exact (out j (by unfold live; omega)).symm

theorem mix_zero (out : ∀ i, ¬live A i → x i = y i) : mix x y 0 = y := by
  funext j
  unfold mix
  split
  · exact out j (by unfold live; omega)
  · rfl

theorem mix_update (hi : 0 < i) :
    mix x y (i-1) = Function.update (mix x y i) i (y i) := by
  funext j
  by_cases eq : j = i
  · subst j; rw [Function.update_self]; simp [mix,show ¬i ≤ i-1 by omega]
  · rw [Function.update_of_ne eq]
    simp only [mix,show j ≤ i-1 ↔ j ≤ i by omega]

theorem mix_here :
    len A (mix x y i) i = (site A i true).F (x (i-1)) (x i) (y (i+1)) := by
  simp [len,mix,show i - 1 ≤ i by omega,show ¬i+1 ≤ i by omega]

theorem mix_after (hi : 0 < i) :
    len A (mix x y (i-1)) i = (site A i true).F (x (i-1)) (y i) (y (i+1)) := by
  simp [len,mix,show ¬i ≤ i-1 by omega,show ¬i+1 ≤ i-1 by omega]

theorem walk (out : ∀ i, ¬live A i → x i = y i)
    (safe : ∀ k, k ≤ A.length → P (mix x y k))
    (turn : ∀ i, live A i → x i ≠ y i → c * (site A i true).p < 2 * len A (mix x y i) i) :
    ReflTransGen (Edge A c P) x y := by
  suffices h : ∀ k, k ≤ A.length → ReflTransGen (Edge A c P) (mix x y k) (mix x y 0) by
    simpa only [mix_last out,mix_zero out] using h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ => .refl
  | succ k ih =>
    intro hk
    have he : mix x y k = Function.update (mix x y (k+1)) (k+1) (y (k+1)) :=
      mix_update (Nat.succ_pos k)
    have hv : mix x y (k+1) (k+1) = x (k+1) := by simp [mix]
    by_cases eq : x (k+1) = y (k+1)
    · have same : mix x y k = mix x y (k+1) := by
        rw [he,← eq,← hv,Function.update_eq_self]
      exact same ▸ ih (by omega)
    · have ne : y (k+1) = !(x (k+1)) := by
        cases a : x (k+1) <;> cases b : y (k+1) <;> simp_all
      have hl : live A (k+1) := ⟨Nat.succ_pos k,hk⟩
      apply ReflTransGen.head _ (ih (by omega))
      refine ⟨safe _ hk,safe _ (by omega),_,hl,turn _ hl eq,?_⟩
      rw [hv,← ne]; exact he

theorem to_eqv (h : ReflTransGen (Edge A c P) x y) : EqvGen (Edge A c P) x y := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .trans _ _ _ ih (.rel _ _ e)


/-- Scan from the right. At a site the right neighbour b is fixed and
the left neighbour is still free to change. -/
def worst (t : Site) (s b : Bool) : ℤ := max (t.F false s b) (t.F true s b)

def choose (t : Site) (b : Bool) : Bool :=
  if worst t false b ≤ worst t true b then false else true

variable {t : Site}

theorem chosen_le (t : Site) (s b : Bool) :
    worst t (choose t b) b ≤ worst t s b := by
  unfold choose
  split <;> cases s <;> omega

theorem worst_le (g : t.Good n) (l s b : Bool) :
    worst t s b < t.F l s b + 21*t.p :=
  max_lt (g.row _ _ _ _) (g.row _ _ _ _)

theorem le_worst (t : Site) (l s b : Bool) : t.F l s b ≤ worst t s b := by
  cases l
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem chosen_bound (g : t.Good n) (l b : Bool) :
    2 * t.F l (choose t b) b < (n+41) * (t.p : ℤ) := by
  have w := chosen_le t (!(choose t b)) b
  have e := le_worst t l (choose t b) b
  have a := worst_le g l (!(choose t b)) b
  have z := (g.sum l (choose t b) b).2
  unfold Site.H at z
  rw [add_mul]
  omega

theorem chosen_turn (g : t.Good n) (l s b : Bool) (ne : s ≠ choose t b) :
    (n-41) * (t.p : ℤ) < 2 * t.F l s b := by
  have hn : (!s) = choose t b := by
    cases s <;> cases h : choose t b <;> simp_all
  have w := chosen_le t s b
  have e := le_worst t l (choose t b) b
  have a := worst_le g l s b
  have z := (g.sum l s b).1
  rw [hn] at z
  unfold Site.H at z
  rw [sub_mul]
  omega

/-- The right exterior bit is read only at the first step. -/
def plan (A : Chain) (x : State) : ℕ → Bool
  | 0 => x (A.length+1)
  | k+1 => choose (site A (A.length-k) true) (plan A x k)

def target (A : Chain) (x : State) : State := fun i =>
  if live A i then plan A x (A.length+1-i) else x i

theorem target_out (A : Chain) (x : State) (i : ℕ) (hi : ¬live A i) :
    x i = target A x i := by simp [target,hi]

theorem target_eq (x : State) (hi : live A i) :
    target A x i = choose (site A i true) (target A x (i+1)) := by
  obtain ⟨pos,le⟩ := hi
  have succ : target A x (i+1) = plan A x (A.length-i) := by
    by_cases eq : i = A.length
    · subst i
      rw [← target_out A x _ (by unfold live; omega),Nat.sub_self,plan]
    · simp [target,show live A (i+1) from ⟨by omega,by omega⟩]
  rw [succ,target,ite_eq_left (show live A i from ⟨pos,le⟩),
    show A.length+1-i = A.length-i+1 by omega,plan,show A.length-(A.length-i) = i by omega]

theorem target_core (g : Good A n) (x : State) : Width A n 41 (target A x) := by
  intro i hi
  unfold bound len
  rw [target_eq x hi]
  exact (chosen_bound (g.table _ hi true) _ _).le

theorem target_step (g : Good A n) (x : State) (i : ℕ) (hi : live A i)
    (ne : x i ≠ target A x i) :
    (n-41) * (site A i true).p < 2 * len A (mix x (target A x) i) i := by
  rw [target_eq x hi] at ne
  rw [mix_here]
  exact chosen_turn (g.table _ hi true) _ _ _ ne

theorem target_walk (g : Good A n) (hc : c ≤ n-41) (x : State)
    (safe : ∀ k, k ≤ A.length → P (mix x (target A x) k)) :
    ReflTransGen (Edge A c P) x (target A x) := by
  apply walk (target_out A x) safe
  intro i hi ne
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _))
    (target_step g x i hi ne)

theorem core (g : Good A n) (hn : 231 ≤ n) (x : State) :
    ∃ y, Width A n 41 y ∧ ReflTransGen (Flip A 190) x y := by
  refine ⟨target A x,target_core g x,?_⟩
  have h := target_walk (P := fun _ => True) (c:=190) g (by omega) x (fun _ _ => trivial)
  exact ReflTransGen.mono (r := Edge A 190 (fun _ => True)) (p := Flip A 190)
    (fun _ _ e => e.2.2) _ _ h


/-- A mixed state agrees with the first state on the left and the
second on the right. At most one neighbour is changed on either side. -/
theorem mixed_left (h : i ≤ k) :
    len A (mix x y k) i = (site A i true).F (x (i-1)) (x i) (mix x y k (i+1)) := by
  simp only [len,mix,h,show i-1 ≤ k by omega,↓reduceIte]

theorem mixed_right (h : k < i) :
    len A (mix x y k) i = (site A i true).F (mix x y k (i-1)) (y i) (y (i+1)) := by
  simp only [len,mix,show ¬i ≤ k by omega,show ¬i+1 ≤ k by omega,↓reduceIte]

theorem mix_left_bound (g : Good A n) (hi : live A i) (h : i ≤ k)
    (hx : bound A n 41 x i) : bound A n 83 (mix x y k) i := by
  unfold bound at hx ⊢
  unfold len at hx
  rw [mixed_left h,add_mul]
  rw [add_mul] at hx
  have := (g.table _ hi true).col (x (i-1)) (x i) (mix x y k (i+1)) (x (i+1))
  omega

theorem mix_right_bound (g : Good A n) (hi : live A i) (h : k < i)
    (hy : bound A n 41 y i) : bound A n 83 (mix x y k) i := by
  unfold bound at hy ⊢
  unfold len at hy
  rw [mixed_right h,add_mul]
  rw [add_mul] at hy
  have := (g.table _ hi true).row (mix x y k (i-1)) (y (i-1)) (y i) (y (i+1))
  omega

theorem mix_bound (g : Good A n) (hx : Width A n 41 x) (hy : Width A n 41 y) (k : ℕ) :
    Width A n 83 (mix x y k) := by
  intro i hi
  rcases le_or_gt i k with h | h
  · exact mix_left_bound g hi h (hx _ hi)
  · exact mix_right_bound g hi h (hy _ hi)

/-- After processing i, its bound is independent of the remaining
choices on the left. -/
theorem mix_target_bound (g : Good A n) (hi : live A i) (h : k < i) (x : State) :
    bound A n 41 (mix x (target A x) k) i := by
  unfold bound
  rw [mixed_right h,target_eq x hi]
  exact (chosen_bound (g.table _ hi true) _ _).le

theorem target_guard (g : Good A n) (low : 41 ≤ r) (up : r ≤ 83)
    (hx : ∀ i, live A i → bound A n (if i = A.length then r else 41) x i)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n r (mix x (target A x) k) := by
  have last (i : ℕ) (hi : live A i) (e : i = A.length) :
      bound A n r (mix x (target A x) k) i := by
    rcases lt_or_eq_of_le hk with h | h
    · exact (mix_target_bound g hi (by omega) x).mono low
    · rw [h,mix_last (target_out A x)]
      simpa only [e,↓reduceIte] using hx i hi
  refine ⟨?_,last⟩
  intro i hi
  by_cases e : i = A.length
  · exact (last i hi e).mono up
  · rcases le_or_gt i k with h | h
    · exact mix_left_bound g hi h (by simpa only [e,↓reduceIte] using hx i hi)
    · exact (mix_target_bound g hi h x).mono (by decide)

/-- The last position is processed first, so an initial excess of up to
ten periods at that position remains harmless throughout the sweep. -/
theorem extend (g : Good A n) (hn : 231 ≤ n)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Width A n 41 y ∧ EqvGen (Edge A 190 (Guard A n 61)) x y :=
  ⟨target A x,target_core g x,to_eqv (target_walk g (by omega) x
    (target_guard g (by decide) (by decide) hx))⟩


/-- A single orientation test suffices for the right endpoint. The
exceptional mixed value occurs at the cut just before the last site. -/
def LastOK (A : Chain) (n : ℤ) (x y : State) : Prop :=
  ∀ i, live A i → i = A.length → bound A n 41 (mix x y (i-1)) i

theorem mixed_pair (g : Good A n) (hi : live A i)
    (hx : bound A n 41 x i) (out : x (i+1) = y (i+1)) :
    bound A n 41 (mix x y (i-1)) i ∨ bound A n 41 (mix y x (i-1)) i := by
  unfold bound at hx ⊢
  unfold len at hx
  rw [mix_after hi.1,mix_after hi.1,← out]
  by_cases e : x i = y i
  · left; rwa [← e]
  · have ne : y i = !(x i) := by cases a : x i <;> cases b : y i <;> simp_all
    rw [ne,add_mul]
    have h := (g.table i hi true).sum (x (i-1)) (x i) (x (i+1))
    have z := (g.table i hi true).row (y (i-1)) (x (i-1)) (x i) (x (i+1))
    unfold Site.H at h
    omega

theorem orient (g : Good A n) (hx : Width A n 41 x)
    (out : ∀ i, ¬live A i → x i = y i) : LastOK A n x y ∨ LastOK A n y x := by
  by_cases h : live A A.length
  · rcases mixed_pair g h (hx _ h) (out (A.length+1) (by unfold live; omega)) with he|he
    · exact .inl (by rintro _ _ rfl; exact he)
    · exact .inr (by rintro _ _ rfl; exact he)
  · exact .inl (by rintro _ hi rfl; contradiction)

theorem mixed_guard (g : Good A n) (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) (last : LastOK A n x y)
    (k : ℕ) (hk : k ≤ A.length) : Guard A n 41 (mix x y k) := by
  refine ⟨mix_bound g hx hy k,?_⟩
  intro i hi e
  rcases lt_or_eq_of_le hk with h | h
  · by_cases hc : k = i-1
    · rw [hc]; exact last i hi e
    · unfold bound
      rw [mixed_right (show k < i by omega)]
      have he : mix x y k (i-1) = y (i-1) := by simp [mix,show ¬i-1 ≤ k by omega]
      rw [he]; exact hy i hi
  · rw [h,mix_last out]; exact hx i hi

/-- On each actual flip, the width of the new state controls the size
of the old bit by the complementary-length inequality. -/
theorem old_large (g : Good A n) (hi : live A i) (ne : x i ≠ y i)
    (h : bound A n q (mix x y (i-1)) i) :
    (n-40-q)*(site A i true).p < 2 * len A (mix x y i) i := by
  have e : y i = !(x i) := by cases a : x i <;> cases b : y i <;> simp_all
  unfold bound at h
  rw [mix_after hi.1,e,add_mul] at h
  rw [mix_here,sub_mul,sub_mul]
  have hsum := ((g.table _ hi true).sum (x (i-1)) (x i) (y (i+1))).1
  unfold Site.H at hsum
  omega

theorem oriented_walk (g : Good A n) (hc : c ≤ n-123)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) (last : LastOK A n x y) :
    ReflTransGen (Edge A c (Guard A n 41)) x y := by
  apply walk out (mixed_guard g hx hy out last)
  intro i hi ne
  have h := old_large g hi ne (mix_bound g hx hy (i-1) i hi)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega : c ≤ n-40-83)
    (Int.natCast_nonneg _)) h

/-- Either change the suffix first or reverse such a walk from y to x.
The rightmost site stays in the core even when its neighbour changes. -/
theorem connect (g : Good A n) (hn : 145 ≤ n)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    EqvGen (Edge A 22 (Guard A n 41)) x y := by
  rcases orient g hx out with h|h
  · exact to_eqv (oriented_walk g (by omega) hx hy out h)
  · exact .symm _ _ (to_eqv (oriented_walk g (by omega) hy hx
      (fun i he => (out i he).symm) h))


/-- Tables do not read the labels outside the actual chain. -/
theorem len_congr (g : Good A n) (hi : live A i) (eq : ∀ j, live A j → x j = y j) :
    len A x i = len A y i := by
  have left (z b : Bool) :
      (site A i true).F (x (i-1)) z b = (site A i true).F (y (i-1)) z b := by
    by_cases h : live A (i-1)
    · rw [eq _ h]
    · have same : (site A i true).F false z b = (site A i true).F true z b :=
        g.endpoint i hi false h b z
      cases x (i-1) <;> cases y (i-1) <;> first | rfl | exact same | exact same.symm
  unfold len
  rw [eq i hi,left]
  by_cases h : live A (i+1)
  · rw [eq _ h]
  · have same := g.endpoint i hi true h (y (i-1)) (y i)
    cases x (i+1) <;> cases y (i+1) <;> first | rfl | exact same | exact same.symm

theorem connect_live (g : Good A n) (hn : 145 ≤ n)
    (hx : Width A n 41 x) (hy : Width A n 41 y) :
    ∃ z, (∀ i, live A i → z i = y i) ∧ EqvGen (Edge A 22 (Guard A n 41)) x z := by
  let z := fun i => if live A i then y i else x i
  have eq : ∀ i, live A i → z i = y i := fun _ hi => by simp [z,hi]
  have hz : Width A n 41 z := by
    intro i hi
    unfold bound
    rw [len_congr g hi eq]
    exact hy i hi
  exact ⟨z,eq,connect g hn hx hz (fun _ hi => by simp [z,hi])⟩

/-- The target is independent of every initial bit on the chain. -/
theorem target_eq_of_out (out : ∀ i, ¬live A i → x i = y i) :
    target A x = target A y := by
  have hp (k : ℕ) : plan A x k = plan A y k := by
    induction k with
    | zero => exact out (A.length+1) (by unfold live; omega)
    | succ k ih => rw [plan,plan,ih]
  funext i
  unfold target
  split
  · exact hp _
  · exact out i (by assumption)

/-- Unlike direct interpolation, a sweep from each endpoint to the
common target always rotates a bit whose current length exceeds
H−20.5. This bound is directional. -/
theorem common_target (g : Good A n) (hc : c ≤ n-41)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    ∃ z, Width A n 41 z ∧ ReflTransGen (Edge A c (Guard A n 41)) x z ∧
      ReflTransGen (Edge A c (Guard A n 41)) y z := by
  have go (u : State) (hu : Width A n 41 u) :
      ReflTransGen (Edge A c (Guard A n 41)) u (target A u) := by
    apply target_walk g hc
    exact target_guard g le_rfl (by decide) (by simpa [Width] using hu)
  refine ⟨target A x,target_core g x,go x hx,?_⟩
  rw [target_eq_of_out out]
  exact go y hy

theorem via_target (g : Good A n) (hc : c ≤ n-41)
    (hx : Width A n 41 x) (hy : Width A n 41 y)
    (out : ∀ i, ¬live A i → x i = y i) :
    EqvGen (Edge A c (Guard A n 41)) x y := by
  obtain ⟨z,_,px,py⟩ := common_target g hc hx hy out
  exact .trans _ z _ (to_eqv px) (.symm _ _ (to_eqv py))

end Burnside253.Sweep

