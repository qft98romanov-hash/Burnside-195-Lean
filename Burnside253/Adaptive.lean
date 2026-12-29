-- SPDX-License-Identifier: GPL-3.0-only
import BurnsideOdd.Threshold
import Mathlib.Algebra.Order.Ring.Int

/-!
# Directional queries with a variable Thue–Morse index

Lengths are in letters. R and both thresholds are doubled. In the direction of
a query, p is the period of this site, q that of the next. At the boundary
duplicate the unique column. The right-to-left rule uses transposed tables.
-/

namespace Burnside253.Adaptive
open BurnsideOdd

structure Site where
  p : ℕ
  q : ℕ
  F : Bool → Bool → Bool → ℤ

namespace Site
variable (t : Site)
def H (n : ℤ) := n * (t.p : ℤ)
def R (n : ℤ) (l s b : Bool) := t.H n + t.F l s b - t.F l (!s) b
def G (n : ℤ) (s b : Bool) := min (t.R n false s b) (t.R n true s b)
def level (n : ℤ) (v : Bool) := if v then t.H n else t.H n + 24 * t.p
def pass (n : ℤ) (v s b : Bool) := decide (t.G n s b ≤ t.level n v)
def tick : ℕ := if t.q ≤ t.p then 1 else 0

structure Good (n : ℤ) : Prop where
  pos : 0 < t.p
  sum : ∀ l s b, t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
    t.F l s b + t.F l (!s) b < t.H n + 20*t.p
  row : ∀ l l' s b, t.F l s b < t.F l' s b + 21*t.p
  col : ∀ l s b b', t.F l s b < t.F l s b' + 21*t.p
  small : t.q ≤ t.p → ∀ l s b b', t.F l s b < t.F l s b' + 12*t.p

variable {t} {n : ℤ} {s l b : Bool}

theorem G_le (l : Bool) (s b : Bool) : t.G n s b ≤ t.R n l s b := by
  cases l
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem pass_iff (v : Bool) : t.pass n v s b = true ↔ ∃ l, t.R n l s b ≤ t.level n v := by
  simp only [pass, decide_eq_true_eq, G, min_le_iff]
  exact ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),
    fun ⟨l,h⟩ => by cases l; exact .inl h; exact .inr h⟩

theorem step (h : Good t n) (hs : t.q ≤ t.p) (l s b b' : Bool) :
    t.R n l s b < t.R n l s b' + 24*t.p := by
  have := h.small hs l s b b'
  have := h.small hs l (!s) b' b
  unfold R
  omega

theorem complement (t : Site) (n : ℤ) (l s b : Bool) :
    t.R n l s b + t.R n l (!s) b = 2*t.H n := by
  simp only [R, Bool.not_not]
  omega

theorem forced (h : Good t n) (hn : 232 ≤ n)
    (short : ∀ l b, t.F l s b < 94*t.p) (v b : Bool) :
    t.pass n v s b = true ∧ t.pass n v (!s) b = false := by
  have low (l : Bool) : t.R n l s b < 208*t.p := by
    have := short l b
    have := (h.sum l s b).1
    unfold R
    omega
  have bound : 232*(t.p : ℤ) ≤ t.H n := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg _)
  have pos := h.pos
  constructor
  · apply (pass_iff _).mpr
    refine ⟨false,?_⟩
    have := low false
    unfold level; split <;> omega
  · apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨l,hl⟩ := (pass_iff _).mp bad
    have := low l
    have := complement t n l s b
    unfold level at hl; split at hl <;> omega

theorem small_cell (h : Good t n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (v c : Bool) :
    t.pass n v s c = true ∧ t.pass n v (!s) c = false := by
  apply forced h hn _ v c
  intro l' b'
  have := h.row l' l s b'
  have := h.col l s b' b
  omega

def Continues (t : Site) (n : ℤ) (v s : Bool) : Prop :=
  t.pass n v s false ≠ t.pass n v s true

theorem sides {v : Bool} (hc : t.Continues n v s) :
    (∃ b l, t.R n l s b ≤ t.level n v) ∧ (∃ b, ∀ l, t.level n v < t.R n l s b) := by
  have eq : ∃ b b', t.pass n v s b = true ∧ t.pass n v s b' = false := by
    unfold Continues at hc
    cases h0 : t.pass n v s false <;> cases h1 : t.pass n v s true
    · exact (hc (h0.trans h1.symm)).elim
    · exact ⟨true,false,h1,h0⟩
    · exact ⟨false,true,h0,h1⟩
    · exact (hc (h0.trans h1.symm)).elim
  obtain ⟨b,b',yes,no⟩ := eq
  refine ⟨⟨b,(pass_iff _).mp yes⟩, b', fun l => ?_⟩
  exact lt_of_not_ge fun bad => Bool.noConfusion (((pass_iff _).mpr ⟨l,bad⟩).symm.trans no)

/-- On a non-increasing period edge, a continuing table determines the
threshold even if the requested bits at the two visits are different. -/
theorem unique (h : Good t n) (hs : t.q ≤ t.p) {v v' s s' : Bool}
    (hc : t.Continues n v s) (hc' : t.Continues n v' s') : v = v' := by
  have aux : ∀ x y, t.Continues n false x → t.Continues n true y → False := by
    intro x y hx hy
    obtain ⟨b,hb⟩ := (sides hx).2
    have e := hb false
    simp only [level, Bool.false_eq_true, ↓reduceIte] at hb
    by_cases eq : x = y
    · subst y
      obtain ⟨c,l,hl⟩ := (sides hy).1
      have := step h hs l x b c
      have := hb l
      simp [level] at hl
      omega
    · have e' : y = !x := by cases x <;> cases y <;> simp_all
      rw [e'] at hy
      obtain ⟨c,hc⟩ := (sides hy).2
      have := step h hs false x b c
      have := hb false
      have := complement t n false x c
      have hc0 := hc false
      simp [level] at hc0
      omega
  cases v <;> cases v'
  · rfl
  · exact (aux _ _ hc hc').elim
  · exact (aux _ _ hc' hc).elim
  · rfl

end Site

def ask (n : ℤ) : List Site → ℕ → Bool → Bool
  | [], _, _ => true
  | t :: ts, j, s =>
    if t.pass n (tm j) s false = t.pass n (tm j) s true then
      t.pass n (tm j) s false
    else ask n ts (j + t.tick) (t.pass n (tm j) s true)

variable {n : ℤ} {t : Site} {ts : List Site} {s b l : Bool}

/-- At index zero, a minimizing choice is admissible. On a growing edge the
success of the *actual* column continues with exactly the same initial index. -/
theorem winner (ht : t.Good n) (hcell : t.F l s b ≤ t.F l (!s) b)
    (hb : ask n ts 0 b = true) : ask n (t :: ts) 0 s = true := by
  have hR : t.R n l s b ≤ t.H n := by unfold Site.R; omega
  have yes : t.pass n false s b = true := by
    apply (Site.pass_iff _).mpr
    refine ⟨l, ?_⟩
    simp [Site.level]; omega
  rw [ask, tm_zero]
  by_cases hs : t.q ≤ t.p
  · have both (c : Bool) : t.pass n false s c = true := by
      apply (Site.pass_iff _).mpr
      refine ⟨l, ?_⟩
      have := t.step ht hs l s c b
      simp [Site.level]; omega
    simp only [both, ↓reduceIte]
  · have tick : t.tick = 0 := by simp [Site.tick,hs]
    rw [tick, Nat.add_zero]
    cases b <;> cases h0 : t.pass n false s false <;>
      cases h1 : t.pass n false s true <;> simp_all

theorem admitted (good : ∀ t ∈ ts, Site.Good t n) : ∃ b, ask n ts 0 b = true := by
  induction ts with
  | nil => exact ⟨false,rfl⟩
  | cons t ts ih =>
    obtain ⟨b,hb⟩ := ih fun x hx => good x (by simp [hx])
    have ht := good t (by simp)
    rcases le_total (t.F false false b) (t.F false true b) with h | h
    · exact ⟨false, winner (s := false) ht h hb⟩
    · exact ⟨true, winner (s := true) ht h hb⟩

theorem forced_response (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (j : ℕ) (x : Bool) (tail : List Site) :
    ask n (t :: tail) j x = (x == s) := by
  have hf := t.small_cell ht hn short (tm j) false
  have hg := t.small_cell ht hn short (tm j) true
  rw [ask]
  cases x <;> cases s <;> simp_all

/-- Deleting a forced site has exactly the effect of fixing its predecessor's
outgoing column, even if its query would otherwise have changed index. -/
theorem forced_delete (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (a : Site) (j : ℕ) (x : Bool) (tail : List Site) :
    ask n (a :: t :: tail) j x = a.pass n (tm j) x s := by
  rw [ask, forced_response ht hn short]
  cases s <;> cases a.pass n (tm j) x false <;> cases a.pass n (tm j) x true <;> decide

theorem cell_bound (ht : t.Good n) {v : Bool} (hc : t.Continues n v s)
    (a i c : Bool) : t.H n - 128*t.p < 2*t.F a i c := by
  obtain ⟨⟨b',l',h'⟩,b'',h''⟩ := Site.sides hc
  by_cases hs : i = s
  · subst i
    have := h'' a
    have := (ht.sum a s b'').1
    have := ht.col a s b'' c
    unfold Site.level Site.R at *
    split at * <;> omega
  · have he : i = !s := by cases i <;> cases s <;> simp_all
    subst i
    have := (ht.sum l' s b').1
    have := ht.col l' (!s) b' c
    have := ht.row l' a (!s) c
    unfold Site.level Site.R at h'
    split at h' <;> omega

end Burnside253.Adaptive
