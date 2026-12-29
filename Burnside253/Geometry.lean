/-
Periodic readings and endpoint repair. All intervals are half-open in letter
positions. "Line" fixes the phase relative to the ambient word. No quotient
group or rank construction is assumed in the combinatorial lemmas.
-/
import Std

namespace Burnside253.Geometry

variable {α : Type}

structure Line (α : Type) where
  letter : Nat → α
  p : Nat
  pos : 0 < p
  periodic : ∀ i, letter (i+p) = letter i
  least : ∀ q, 0 < q → (∀ i, letter (i+q) = letter i) → p ≤ q

def Match (x y : Line α) (s n : Nat) : Prop :=
  ∀ i, s ≤ i → i < s+n → x.letter i = y.letter i

theorem Match.symm {x y : Line α} {s n} (h : Match x y s n) : Match y x s n :=
  fun i hi he => (h i hi he).symm

theorem Match.inside {x y : Line α} {s n a m} (h : Match x y s n)
    (ha : s ≤ a) (hb : a+m ≤ s+n) : Match x y a m :=
  fun i hi he => h i (by omega) (by omega)

theorem Line.ext {x y : Line α} (h : ∀ i, x.letter i = y.letter i) : x = y := by
  have hs : x.p ≤ y.p := x.least _ y.pos fun i => by
    rw [h, y.periodic, h]
  have ht : y.p ≤ x.p := y.least _ x.pos fun i => by
    rw [← h, x.periodic, ← h]
  have hp : x.p = y.p := by omega
  have hh := funext h
  cases x
  cases y
  simp_all

/-- Propagate equality on an infinite tail backwards, without an lcm. -/
theorem eq_of_tail {x y : Line α} {s : Nat}
    (h : ∀ i, s ≤ i → x.letter i = y.letter i) : x = y := by
  apply Line.ext
  have hp := x.pos
  have hq := y.pos
  suffices aux : ∀ d i : Nat, s-i ≤ d → x.letter i = y.letter i from
    fun i => aux (s-i) i (by omega)
  intro d
  induction d with
  | zero => exact fun i hi => h i (by omega)
  | succ d ih =>
    intro i hi
    calc
      x.letter i = x.letter (i+x.p) := (x.periodic i).symm
      _ = y.letter (i+x.p) := ih _ (by omega)
      _ = y.letter (i+x.p+y.p) := (y.periodic _).symm
      _ = x.letter (i+x.p+y.p) := (ih _ (by omega)).symm
      _ = x.letter (i+y.p) := by rw [Nat.add_right_comm, x.periodic]
      _ = y.letter (i+y.p) := ih _ (by omega)
      _ = y.letter i := y.periodic _

/-- Elementary p+q periodicity lemma for primitive, phased streams.
No hypothesis on the rank of the roots is used. -/
theorem eq_of_sum {x y : Line α} {s n} (h : Match x y s n)
    (hlen : x.p+y.p ≤ n) : x = y := by
  apply eq_of_tail (s := s)
  have hp := x.pos
  have hq := y.pos
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hsmall : i < s+n
    · exact h i hi hsmall
    let k := i-x.p-y.p
    have eq : k+x.p+y.p = i := by unfold k; omega
    have eq' : k+y.p+x.p = i := by omega
    have hk : s ≤ k := by unfold k; omega
    calc
      x.letter i = x.letter (k+y.p) := by rw [← eq', x.periodic]
      _ = y.letter (k+y.p) := ih _ (by omega) (by omega)
      _ = y.letter k := y.periodic _
      _ = x.letter k := (ih _ (by omega) hk).symm
      _ = x.letter (k+x.p) := (x.periodic k).symm
      _ = y.letter (k+x.p) := ih _ (by omega) (by omega)
      _ = y.letter i := by rw [← eq, y.periodic]

theorem eq_of_one {x y : Line α} {s n} (h : Match x y s n)
    (heq : x.p = y.p) (hlen : x.p ≤ n) : x = y := by
  apply eq_of_tail (s := s)
  have hp := x.pos
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    by_cases hsmall : i < s+n
    · exact h i hi hsmall
    let k := i-x.p
    have eq : k+x.p = i := by unfold k; omega
    rw [← eq, x.periodic, ih k (by omega) (by omega), heq, y.periodic]

/-- Current roots, closed under phase shifts in the sense that the
exclusion holds starting at any letter in either line. This is the
single-rank consequence of conditions 1 and 3 on root selection. -/
structure Family (α : Type) where
  current : Line α → Prop
  exclude : ∀ {x y}, current x → current y → 10*x.p ≤ y.p →
    ∀ s t, ¬ (∀ j, j < 10*x.p → x.letter (s+j) = y.letter (t+j))

variable {x y z : Line α} {S : Family α}

theorem overlap (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {s n} (h : Match x y s n) :
    n < 11*x.p ∧ n < x.p + y.p ∧ (x.p = y.p → n < x.p) := by
  have hsum : n < x.p + y.p := by
    apply Nat.lt_of_not_ge
    exact fun hle => hne (eq_of_sum h hle)
  refine ⟨?_, hsum, fun e => Nat.lt_of_not_ge fun hle => hne (eq_of_one h e hle)⟩
  apply Nat.lt_of_not_ge
  intro hle
  apply S.exclude hx hy (by omega) s s
  exact fun j hj => h _ (by omega) (by omega)

/-- The presence of ten copies of x on y recurs in every window
of length y.p + 10*x.p - 1. The phase of x need not be aligned to y. -/
theorem recur_block {s} (h : Match x y s (10*x.p)) (a : Nat) :
    ∃ r, a ≤ r ∧ r < a+y.p ∧ ∀ j, j < 10*x.p → x.letter (s+j) = y.letter (r+j) := by
  have hp := y.pos
  induction a with
  | zero =>
    let ok := fun r => ∀ j, j < 10*x.p → x.letter (s+j) = y.letter (r+j)
    have hs : ok s := fun j hj => h _ (by omega) (by omega)
    suffices aux : ∀ b, ok b → ∃ r, 0 ≤ r ∧ r < 0+y.p ∧ ok r from aux s hs
    intro b
    induction b using Nat.strongRecOn with
    | ind b ih =>
      intro hb
      by_cases hsmall : b < y.p
      · exact ⟨b, by omega, by omega, hb⟩
      apply ih (b-y.p) (by omega)
      intro j hj
      rw [hb j hj, ← y.periodic (b-y.p+j)]
      congr 1
      omega
  | succ a ih =>
    obtain ⟨r, ha, hr, he⟩ := ih
    by_cases hnext : a < r
    · exact ⟨r, by omega, by omega, he⟩
    refine ⟨r+y.p, by omega, by omega, fun j hj => ?_⟩
    rw [he j hj, Nat.add_right_comm r y.p j, y.periodic]

theorem special_period (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {s} (h : Match x y s (10*x.p)) :
    9*x.p < y.p ∧ y.p < 10*x.p ∧ 9*(y.p+10*x.p) < 19*y.p := by
  have hs := (overlap hx hy hne h).2.1
  have hq : y.p < 10*x.p := Nat.lt_of_not_ge fun bad =>
    S.exclude hx hy bad s s (fun j hj => h _ (by omega) (by omega))
  omega

/-- Border case for 251. Compared with the manuscript this saves one
letter even when y.p and z.p are different. -/
theorem special_overlap (hx : S.current x) (hz : S.current z) (hne : y ≠ z)
    {s a n} (h : Match x y s (10*x.p)) (h' : Match y z a n) :
    n+1 < y.p + 10*x.p := by
  apply Nat.lt_of_not_ge
  intro hlen
  obtain ⟨r,hr,hr',hcopy⟩ := recur_block h a
  have hz' : z.p < 10*x.p := by
    apply Nat.lt_of_not_ge
    intro hz'
    apply S.exclude hx hz hz' s r
    exact fun j hj => (hcopy j hj).trans (h' _ (by omega) (by omega))
  exact hne (eq_of_sum h' (by omega))

/-- Reflection on one period. Its first floor(t/2)+1 letters cannot
agree with the inverse reflected stream. Any phase is represented by
a reflection t ∈ [0,p) relative to the start s. For j>t the reflection
would wrap around, but the contradiction is already before that. -/
theorem opposite {inv : α → α} (hnofix : ∀ c, inv c ≠ c)
    (hred : ∀ i, inv (x.letter i) ≠ x.letter (i+1))
    {s n t : Nat} (ht : t < x.p)
    (h : ∀ j, j < n → j ≤ t → inv (x.letter (s+j)) = x.letter (s+(t-j))) :
    2*n < x.p := by
  by_cases hs : 2*n < x.p
  · exact hs
  let j := t / 2
  have hj : j < n := by unfold j; omega
  have hj' : j ≤ t := by unfold j; omega
  have eq := h j hj hj'
  by_cases he : t-j = j
  · rw [he] at eq
    exact (hnofix _ eq).elim
  · have he' : s+(t-j) = s+j+1 := by unfold j at *; omega
    rw [he'] at eq
    exact (hred _ eq).elim

/-- A literal reading on a finite word, including the absolute phase. -/
structure Reads (w : List α) (x : Line α) (s e : Nat) : Prop where
  order : s ≤ e
  bound : e ≤ w.length
  at_pos : ∀ i, s ≤ i → i < e → w[i]? = some (x.letter i)

/-- Every current stream, in every phase, is forbidden on the side
for ten of its own periods. The side occupies [s,e) in the word. -/
def Side (S : Family α) (w : List α) (s e : Nat) : Prop :=
  ∀ x, S.current x → ∀ a t, s ≤ a → a+10*x.p ≤ e →
    ¬ (∀ j, j < 10*x.p → w[a+j]? = some (x.letter (t+j)))

variable {w v : List α} {s e a b : Nat}

theorem Reads.restrict (h : Reads w x s e) (left : s ≤ a)
    (ord : a ≤ b) (right : b ≤ e) : Reads w x a b :=
  ⟨ord, by have := h.bound; omega, fun _ hi hj => h.at_pos _ (by omega) (by omega)⟩

theorem Reads.common (h : Reads w x s e) (h' : Reads w y a b)
    {l r : Nat} (hs : s ≤ l) (ha : a ≤ l) (he : r ≤ e) (hb : r ≤ b) :
    Match x y l (r-l) := by
  intro i hi hj
  exact Option.some.inj ((h.at_pos i (by omega) (by omega)).symm.trans
    (h'.at_pos i (by omega) (by omega)))

theorem Side.bound (h : Side S w s e) (hx : S.current x) (h' : Reads w x a b)
    (hs : s ≤ a) (he : b ≤ e) : b < a+10*x.p := by
  apply Nat.lt_of_not_ge
  intro hle
  apply h x hx a a hs (by omega)
  exact fun j hj => h'.at_pos _ (by omega) (by omega)

theorem Side.special (h : Side S w s e) (hx : S.current x) (h' : Reads w y a b)
    {t} (hmatch : Match x y t (10*x.p)) (hs : s ≤ a) (he : b ≤ e) :
    b+1 < a+y.p+10*x.p := by
  apply Nat.lt_of_not_ge
  intro hle
  obtain ⟨r,hr,hr',hcopy⟩ := recur_block hmatch a
  apply h x hx r t (by omega) (by omega)
  intro j hj
  rw [hcopy j hj]
  exact h'.at_pos _ (by omega) (by omega)

/-- No extension on the given line. This is intentionally weaker than
maximality among all periods for lengths between 10p and 11p. -/
structure Run (w : List α) (x : Line α) (s e : Nat) : Prop extends Reads w x s e where
  left : ∀ i, i+1 = s → w[i]? ≠ some (x.letter i)
  right : w[e]? ≠ some (x.letter e)

def SamePrefix (w v : List α) (l : Nat) : Prop :=
  ∀ i, i < l → w[i]? = v[i]?

theorem Reads.copy (h : Reads w x s e) {l} (hp : SamePrefix w v l) (hb : e ≤ l)
    (hv : l ≤ v.length) : Reads v x s e :=
  ⟨h.order, by omega, fun i hi hj => (hp i (by omega)).symm.trans (h.at_pos i hi hj)⟩

theorem Run.copy (h : Run w x s e) {l} (hp : SamePrefix w v l) (hb : e < l)
    (hv : l ≤ v.length) : Run v x s e := by
  have := h.order
  refine ⟨h.toReads.copy hp (by omega) hv, ?_, ?_⟩
  · intro i hi
    rw [← hp i (by omega)]
    exact h.left _ hi
  · rw [← hp e hb]
    exact h.right

/-- Extend a nonempty left-blocked reading by actually testing letters. -/
theorem extend_right {e : Nat} (h : Reads w x s e)
    (hl : ∀ i, i+1 = s → w[i]? ≠ some (x.letter i)) :
    ∃ r, e ≤ r ∧ Run w x s r := by
  by_cases hr : w[e]? = some (x.letter e)
  · have he : e < w.length := by
      by_cases hlt : e < w.length
      · exact hlt
      rw [List.getElem?_eq_none (by omega)] at hr
      contradiction
    have hs := h.order
    have h' : Reads w x s (e+1) := by
      refine ⟨by omega, by omega, ?_⟩
      intro i hi hj
      by_cases hlast : i = e
      · subst i; exact hr
      exact h.at_pos _ hi (by omega)
    obtain ⟨r,hr',hnew⟩ := extend_right h' hl
    exact ⟨r, by omega, hnew⟩
  · exact ⟨e, Nat.le_refl _, h, hl, hr⟩
termination_by w.length-e
decreasing_by omega

theorem Run.distinct (h : Run w x s e) (h' : Run w y a b)
    (_hs : s < a) (he : e < b) (ha : a ≤ e) : x ≠ y := by
  intro eq
  subst y
  exact h.right (h'.at_pos e ha he)

theorem Run.ordered_overlap (h : Run w x s e) (h' : Run w y a b)
    (hx : S.current x) (hy : S.current y) (hs : s < a) (he : e < b) :
    e < a+11*x.p ∧ e < a+11*y.p ∧ e < a+x.p+y.p ∧ (x.p = y.p → e < a+x.p) := by
  have hp := x.pos
  have hq := y.pos
  by_cases ha : a ≤ e
  · have hn := h.distinct h' hs he ha
    have hm : Match x y a (e-a) := h.common h'.toReads (by omega) (by omega) (by omega) (by omega)
    obtain ⟨h1,h2,h3⟩ := overlap hx hy hn hm
    have h4 := (overlap hy hx (Ne.symm hn) hm.symm).1
    omega
  · omega

/-- A type-2 change as seen from the left. [l,a) is the old D₁ side,
[l,c) is the new D₃ side, [c,d) is the new residual. The bound on its
leftward extension is exactly the input of the extension lemma (B4).
Root lengths of the old and new central readings are equal. -/
structure LeftChange (S : Family α) (w v : List α) (y z : Line α)
    (a b l c d : Nat) : Prop where
  old : Run w y a b
  newRead : Reads v z c d
  oldCurrent : S.current y
  newCurrent : S.current z
  lengthEq : y.p = z.p
  oldCut : l ≤ a
  newCut : l ≤ c
  same : SamePrefix w v l
  oldSide : Side S w l a
  newSide : Side S v l c
  residual : c+11*z.p ≤ d
  limited : ∀ t, t+10*z.p ≤ c → ¬ Reads v z t d

variable {l c d : Nat}

theorem LeftChange.old_cost_aux {r : Nat} (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+r*x.p+21*x.p ≤ e) : s+r*x.p < l ∧ e < l+21*x.p := by
  have hp := x.pos
  have h1 := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
  have hl := h.oldCut
  by_cases hempty : e ≤ l
  · omega
  have side := h.oldSide.bound hx
    (g.restrict (a := max s l) (b := min e a) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  omega

theorem LeftChange.old_cost (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) : s+11*x.p < l ∧ e < l+21*x.p := by
  exact h.old_cost_aux (r:=11) g hx hs he (by omega)

theorem LeftChange.new_cost (h : LeftChange S w v y z a b l c d)
    (g : Run v x s e) (hx : S.current x)
    (hl : s+10*x.p < l) (he : l ≤ e) : e < d ∧ e < l+21*x.p := by
  have hp := x.pos
  have hq := z.pos
  have hc := h.newCut
  have hd := h.residual
  have side := h.newSide.bound hx
    (g.restrict (a := l) (b := min e c) (by omega) (by omega) (by omega))
    (by omega) (by omega)
  by_cases hstop : e ≤ c
  · omega
  by_cases hn : x = z
  · subst z
    by_cases hreach : d ≤ e
    · exact (h.limited s (by omega)
        (g.restrict (by omega) (by omega) hreach)).elim
    exact (g.right (h.newRead.at_pos e (by omega) (by omega))).elim
  have hm : Match x z c (min e d - c) :=
    g.common h.newRead (by omega) (by omega) (by omega) (by omega)
  have h1 := (overlap hx h.newCurrent hn hm).1
  have h2 := (overlap h.newCurrent hx (Ne.symm hn) hm.symm).1
  omega

/-- For a single neighbour, retaining more than ten periods suffices.
The stronger eleven-period conclusion is available with r = 11. -/
theorem one_end_aux {r : Nat} (hr : 10 ≤ r) (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+r*x.p+21*x.p ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+r*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) := by
  have bound := Nat.mul_le_mul_right x.p hr
  have hp := x.pos
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  obtain ⟨hpart,hcost⟩ := h.old_cost_aux (r:=r) g hx hs he hlen
  by_cases early : e < l
  · exact ⟨e, g.copy h.same early (by omega), by omega, by omega, by omega,
      by omega, by omega, fun _ => rfl⟩
  have keep := (g.restrict (a := s) (b := l) (by omega) (by omega)
    (by omega)).copy h.same (by omega) (by omega)
  have hleft : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left _ hi
  obtain ⟨r,hr,g'⟩ := extend_right keep hleft
  obtain ⟨hstop,hnew⟩ := h.new_cost g' hx (by omega) hr
  exact ⟨r, g', hstop, by omega, by omega, by omega, by omega, by omega⟩

theorem one_end_paid (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+31*x.p ≤ e ∨ s+20*x.p+(e-a) ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+10*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) := by
  have hp := x.pos
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  have paid : s+10*x.p < min e l ∧ e < min e l + 21*x.p := by
    rcases hlen with z|z
    · have := h.old_cost_aux (r:=10) g hx hs he (by omega)
      omega
    by_cases early : e < l
    · omega
    have := h.oldCut
    have := (g.ordered_overlap h.old hx h.oldCurrent hs he).1
    have side := h.oldSide.bound hx
      (g.restrict (a:=max s l) (b:=min e a) (by omega) (by omega) (by omega))
      (by omega) (by omega)
    omega
  obtain ⟨hpart,hcost⟩ := paid
  by_cases early : e < l
  · exact ⟨e, g.copy h.same early (by omega), by omega, by omega, by omega,
      by omega, by omega, fun _ => rfl⟩
  have keep := (g.restrict (a := s) (b := l) (by omega) (by omega)
    (by omega)).copy h.same (by omega) (by omega)
  have hleft : ∀ i, i+1 = s → v[i]? ≠ some (x.letter i) := by
    intro i hi
    rw [← h.same i (by omega)]
    exact g.left _ hi
  obtain ⟨r,hr,g'⟩ := extend_right keep hleft
  obtain ⟨hstop,hnew⟩ := h.new_cost g' hx (by omega) hr
  exact ⟨r, g', hstop, by omega, by omega, by omega, by omega, by omega⟩

/-- The one-sided repair lemma. Both deletion and addition are <21p,
the unchanged part is >11p, the right endpoint stops before d, and
the original blocker remains when it was inside the retained prefix. -/
theorem one_end (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) :
    ∃ e', Run v x s e' ∧ e' < d ∧
      s+11*x.p < min e l ∧ min e l ≤ e' ∧
      e < min e l + 21*x.p ∧ e' < min e l + 21*x.p ∧
      (e < l → e' = e) :=
  one_end_aux (r:=11) (by decide) h g hx hs he (by omega)

/-- Every earlier ordered run retains its right blocker, regardless of
the period of that earlier run. -/
theorem shield {u : Line α} {i j}
    (h : LeftChange S w v y z a b l c d)
    (g : Run w x s e) (hx : S.current x) (hs : s < a) (he : e < b)
    (hlen : s+32*x.p ≤ e) (f : Run w u i j) (hu : S.current u)
    (hi : i < s) (hj : j < e) : j < l ∧ Run v u i j := by
  have hc := h.newCut
  have hd := h.newRead.bound
  have hcd := h.newRead.order
  have hpart := (h.old_cost g hx hs he hlen).1
  have hf := (f.ordered_overlap g hu hx hi hj).2.1
  exact ⟨by omega, f.copy h.same (by omega) (by omega)⟩

/-- Data needed from a neighbouring turned occurrence on the left
of a short image. The inequality b < s + 10p is the direction-of-loss
condition, not a general consequence of the 11p overlap estimate.
If b > s, the condition on the intervening side is vacuous. -/
def LeftGuard (S : Family α) (w : List α) (x : Line α) (s : Nat) : Prop :=
  ∃ (z : Line α) (a b : Nat), S.current z ∧ Run w z a b ∧
    a+88*x.p ≤ b ∧ b < s+10*x.p ∧ Side S w b s

def RightGuard (S : Family α) (w : List α) (x : Line α) (e : Nat) : Prop :=
  ∃ (z : Line α) (a b : Nat), S.current z ∧ Run w z a b ∧
    a+88*x.p ≤ b ∧ e < a+10*x.p ∧ Side S w e a

theorem guard_left (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {i j : Nat} (h : Match x y s (10*x.p)) (g : Reads w y i j)
    (hi : i ≤ s) (hj : s+10*x.p ≤ j) (lg : LeftGuard S w x s) :
    s+4 ≤ i+2*(y.p+10*x.p) := by
  obtain ⟨z,a,b,hz,hf,hlen,hb,hside⟩ := lg
  have hp := x.pos
  have hq := (special_period hx hy hne h).2.1
  have hgap : s + 2 ≤ max i b + (y.p+10*x.p) := by
    by_cases gap : b ≤ s
    · have := hside.special hx (g.restrict (a := max i b) (b := s)
        (by omega) (by omega) (by omega)) h (by omega) (by omega)
      omega
    · omega
  have hpart : min s b + 2 ≤ i + (y.p+10*x.p) := by
    by_cases hit : i ≤ b
    · have hn : y ≠ z := by
        intro eq
        subst z
        exact hf.right (g.at_pos _ hit (by omega))
      have hm : Match y z (max i a) (b - max i a) :=
        g.common hf.toReads (by omega) (by omega) (by omega) (by omega)
      have hbound := special_overlap hx hz hn h hm
      omega
    · omega
  omega

theorem guard_right (hx : S.current x) (hy : S.current y) (hne : x ≠ y)
    {i j : Nat} (h : Match x y s (10*x.p)) (g : Reads w y i j)
    (hi : i+10*x.p ≤ e) (hj : e ≤ j) (rg : RightGuard S w x e) :
    j+4 ≤ e+2*(y.p+10*x.p) := by
  obtain ⟨z,a,b,hz,hf,hlen,ha,hside⟩ := rg
  have hp := x.pos
  have hq := (special_period hx hy hne h).2.1
  have hgap : min a j + 2 ≤ e+(y.p+10*x.p) := by
    by_cases gap : e ≤ a
    · have := hside.special hx (g.restrict (a := e) (b := min a j)
        (by omega) (by omega) (by omega)) h (by omega) (by omega)
      omega
    · omega
  have hpart : j+2 ≤ max a e + (y.p+10*x.p) := by
    by_cases hit : a ≤ j
    · have hn : y ≠ z := by
        intro eq
        subst z
        exact hf.left (a-1) (by omega) (g.at_pos _ (by omega) (by omega))
      have hm : Match y z a (min j b - a) :=
        g.common hf.toReads (by omega) (by omega) (by omega) (by omega)
      have hbound := special_overlap hx hz hn h hm
      omega
    · omega
  omega

theorem Run.no_proper_cover (f : Run w x s e) (hpos : s < e)
    (g : Reads w x a b) (ha : a ≤ s) (hb : e ≤ b) : a = s ∧ b = e := by
  constructor
  · by_cases eq : a = s
    · exact eq
    exact (f.left (s-1) (by omega) (g.at_pos _ (by omega) (by omega))).elim
  · by_cases eq : b = e
    · exact eq
    exact (f.right (g.at_pos _ (by omega) (by omega))).elim

/-- Border order lemma for 251: a run longer than or equal to 10p,
guarded on both sides in the short case, cannot be contained in any
distinct current reading of measure at least 10. -/
theorem no_cover (hx : S.current x) (hy : S.current y)
    (f : Run w x s e) (g : Reads w y a b) (hf : s+10*x.p ≤ e)
    (hg : a+10*y.p ≤ b) (ha : a ≤ s) (hb : e ≤ b)
    (guards : e < s+11*x.p → LeftGuard S w x s ∧ RightGuard S w x e) :
    x = y ∧ a = s ∧ b = e := by
  have hp := x.pos
  by_cases heq : x = y
  · subst y
    exact ⟨rfl, f.no_proper_cover (by omega) g ha hb⟩
  have hm : Match x y s (e-s) := f.common g (by omega) ha (by omega) hb
  have hshort := (overlap hx hy heq hm).1
  have hten : Match x y s (10*x.p) := hm.inside (by omega) (by omega)
  have hq := (special_period hx hy heq hten).1
  obtain ⟨hl,hr⟩ := guards (by omega)
  have hleft := guard_left hx hy heq hten g ha (by omega) hl
  have hright := guard_right hx hy heq hten g (by omega) hb hr
  omega

/-- A nonempty overlap fixes both endpoints when a maximal extension
on the same phased line is taken. -/
theorem Run.contains (f : Run w x s e) (g : Reads w x a b)
    (ha : a < e) (hb : s < b) : s ≤ a ∧ b ≤ e := by
  constructor
  · by_cases h : s ≤ a
    · exact h
    exact (f.left (s-1) (by omega) (g.at_pos _ (by omega) (by omega))).elim
  · by_cases h : b ≤ e
    · exact h
    exact (f.right (g.at_pos _ (by omega) (by omega))).elim

theorem Run.coincide (f : Run w x s e) (g : Run w x a b)
    (ha : a < e) (hb : s < b) : a = s ∧ b = e := by
  have := f.contains g.toReads ha hb
  have := g.contains f.toReads hb ha
  omega

variable {G : Type}

/-- Vertices are values of actual prefixes. The instance for the canonical
map of a rank is proved in First/Vertices.lean using IH 8 and IH 9. -/
def Simple (eval : List α → G) (w : List α) : Prop :=
  ∀ i j, i ≤ w.length → j ≤ w.length → eval (w.take i) = eval (w.take j) → i = j

/-- A placed reading in positive orientation on the axis (γ,lab):
the coordinate at position a is t. Vertices include the terminal cut. -/
structure Placed (eval : List α → G) (w : List α) (γ : Int → G) (lab : Int → α)
    (a b : Nat) (t : Int) : Prop where
  ord : a ≤ b
  bound : b ≤ w.length
  vertex : ∀ i, a ≤ i → i ≤ b → eval (w.take i) = γ (t + (i : Int) - a)
  letter : ∀ i, a ≤ i → i < b → w[i]? = some (lab (t + (i : Int) - a))

/-- If the coordinate intervals meet at even one vertex (possibly an end),
the placement of the second reading in the word is forced. The two copies
need not have any letter in common a priori. -/
theorem position {eval : List α → G} {γ : Int → G} {lab : Int → α} {t : Int}
    (hw : Simple eval w) (h : Placed eval w γ lab s e 0)
    (h' : Placed eval w γ lab a b t) (ha : t ≤ (e : Int)-s) (hb : 0 ≤ t+(b : Int)-a) :
    (a : Int) = (s : Int) + t := by
  have he := h.ord
  have he' := h.bound
  have hab := h'.ord
  have hab' := h'.bound
  let i := ((s : Int) + max 0 t).toNat
  let j := ((a : Int) + max 0 t - t).toNat
  have hi : (i : Int) = s + max 0 t := by unfold i; omega
  have hj : (j : Int) = a + max 0 t - t := by unfold j; omega
  have hij : i = j := by
    apply hw i j (by omega) (by omega)
    rw [h.vertex i (by omega) (by omega), h'.vertex j (by omega) (by omega)]
    congr 1
    omega
  omega

/-- Positional part of the reverse-turn lemma, conditional only on the
axis and vertex data for the two readings in the returned word. The
displacement inequality is q' ≤ n-20 in letter units. -/
theorem reverse_place {eval : List α → G} {γ : Int → G} {lab : Int → α}
    {dl dr u v : Int} (hw : Simple eval w) (f : Run w x s e)
    (axis : ∀ i : Nat, x.letter i = lab ((i : Int)-s))
    (old : Placed eval w γ lab s e 0) (back : Placed eval w γ lab a b (dl+u))
    (finish : dl+u+(b : Int)-a = (e : Int)-s-dr-v)
    (hdl : -10*(x.p : Int) < dl) (hdr : -10*(x.p : Int) < dr)
    (hc : dl+dr ≤ (e : Int)-s-20*x.p)
    (hu : u < 10*(x.p : Int)) (hv : v < 10*(x.p : Int)) :
    (a : Int) = (s : Int)+dl+u ∧ s ≤ a ∧ a < b ∧ b ≤ e ∧ Reads w x a b ∧
    ∀ i j, Run w x i j → i ≤ a → b ≤ j → i = s ∧ j = e := by
  have hp := x.pos
  have hab : a < b := by omega
  have pos := position hw old back (by omega) (by omega)
  have read : Reads w x a b := by
    refine ⟨by omega, back.bound, ?_⟩
    intro i hi hj
    rw [back.letter i hi hj, axis]
    have hcoord : dl+u+(i : Int)-a = (i : Int)-s := by omega
    rw [hcoord]
  obtain ⟨h1,h2⟩ := f.contains read (by omega) (by omega)
  refine ⟨by omega,h1,hab,h2,read,?_⟩
  intro i j g hi hj
  exact f.coincide g (by omega) (by omega)

end Burnside253.Geometry
