-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Descending233
import Burnside253.Query
import Burnside253.Payment

/-! On a small incoming edge we use the mean of the two signed prices.
Doubling the period and adding the two rows implements this exactly over
integers. In the notation a=|R₀−R₁|/2 for the (already doubled) prices,
the two comparisons of min R amount to levels H+24p−a and H−a.
For a larger incoming period the test still uses min R and level H. -/
namespace Burnside253.Incoming
open BurnsideOdd Adaptive

structure Cell where
  t : Site
  a : ℕ

def phase (c : Cell) (j : ℕ) : Bool := if c.a ≤ c.t.p then tm j else true
def tick (c : Cell) : ℕ := if c.a ≤ c.t.p ∧ c.t.q ≤ c.t.p then 1 else 0

def mixed (u : Site) : Site :=
  ⟨u.p+u.p,u.q+u.q,fun _ s b => u.F false s b + u.F true s b⟩

def Cell.calc (c : Cell) : Site := if c.a ≤ c.t.p then mixed c.t else c.t

def Cheap (c : Cell) : Prop := c.a ≤ c.t.p →
  ∀ l l' s b, c.t.F l s b < c.t.F l' s b + 12*c.t.p

def request (n : ℤ) : List Cell → ℕ → Bool → Bool
  | [], _, _ => true
  | c :: cs, j, s =>
    if c.calc.pass n (phase c j) s false = c.calc.pass n (phase c j) s true then
      c.calc.pass n (phase c j) s false
    else request n cs (j + tick c) (c.calc.pass n (phase c j) s true)

variable {n : ℤ} {c : Cell} {cs : List Cell} {l s b : Bool}

theorem mixed_H (u : Site) (n : ℤ) : (mixed u).H n = u.H n + u.H n := by
  simp only [Site.H,mixed,Nat.cast_add,mul_add]

theorem mixed_R (u : Site) (n : ℤ) (l s b : Bool) :
    (mixed u).R n l s b = u.R n false s b + u.R n true s b := by
  simp only [Site.R,mixed_H]
  change u.H n+u.H n+(u.F false s b+u.F true s b)-
    (u.F false (!s) b+u.F true (!s) b) = _
  omega

theorem mixed_good {u : Site} (h : u.Good n) : (mixed u).Good n := by
  constructor
  · exact Nat.add_pos_left h.pos _
  · intro _ z r
    have := h.sum false z r
    have := h.sum true z r
    rw [mixed_H]
    simp only [mixed,Nat.cast_add]
    omega
  · intro _ _ _ _
    have := h.pos
    simp only [mixed,Nat.cast_add]
    omega
  · intro _ i x y
    have := h.col false i x y
    have := h.col true i x y
    simp only [mixed,Nat.cast_add]
    omega
  · intro sm _ i x y
    have sm' : u.q ≤ u.p := by simp only [mixed] at sm; omega
    have := h.small sm' false i x y
    have := h.small sm' true i x y
    simp only [mixed,Nat.cast_add]
    omega

theorem good_calc (ht : c.t.Good n) : c.calc.Good n := by
  unfold Cell.calc
  split
  · exact mixed_good ht
  · exact ht

theorem small_calc (h : c.t.q ≤ c.t.p) : c.calc.q ≤ c.calc.p := by
  unfold Cell.calc
  split
  · exact Nat.add_le_add h h
  · exact h

theorem pass_cons {j : ℕ} (yes : c.calc.pass n (phase c j) s b = true)
    (hb : request n cs (j+tick c) b = true) : request n (c::cs) j s = true := by
  rw [request]
  cases b <;> cases h0 : c.calc.pass n (phase c j) s false <;>
    cases h1 : c.calc.pass n (phase c j) s true <;> simp_all

theorem pass_two {j : ℕ} (both : ∀ z, c.calc.pass n (phase c j) s z = true) :
    request n (c::cs) j s = true := by
  simp only [request,both,↓reduceIte]

theorem pass_opposite {u : Site} {v : Bool} (fail : u.pass n v (!s) b = false)
    (v' : Bool) : u.pass n v' s b = true := by
  apply (Site.pass_iff _).mpr
  have no : u.level n v < u.R n false (!s) b := by
    apply lt_of_not_ge
    intro e
    exact Bool.noConfusion (((Site.pass_iff _).mpr ⟨false,e⟩).symm.trans fail)
  have := Site.complement u n false s b
  refine ⟨false,?_⟩
  unfold Site.level at *
  split_ifs at * <;> omega

/-- A unique initial answer survives all changes of the clock. -/
theorem sole (good : ∀ c ∈ cs, c.t.Good n)
    (bad : request n cs 0 (!s) = false) (j : ℕ) : request n cs j s = true := by
  induction cs generalizing s j with
  | nil => contradiction
  | cons c cs ih =>
    have g := good_calc (good c (by simp))
    have tail : ∀ x ∈ cs, x.t.Good n := fun x hx => good x (by simp [hx])
    rw [request] at bad
    by_cases h : c.a ≤ c.t.p ∧ c.t.q ≤ c.t.p
    · obtain ⟨b,fail⟩ : ∃ b, c.calc.pass n (phase c 0) (!s) b = false := by
        by_contra! no
        simp [Bool.eq_true_of_not_eq_false (no false),
          Bool.eq_true_of_not_eq_false (no true)] at bad
      have no : c.calc.level n (phase c 0) < c.calc.R n false (!s) b := by
        apply lt_of_not_ge
        intro e
        exact Bool.noConfusion (((Site.pass_iff _).mpr ⟨false,e⟩).symm.trans fail)
      apply pass_two
      intro z
      have := Site.step g (small_calc h.2) false s z b
      have := Site.complement c.calc n false s b
      apply (Site.pass_iff _).mpr
      refine ⟨false,?_⟩
      simp only [phase,h.1,tm_zero,Site.level,Bool.false_eq_true,↓reduceIte] at no ⊢
      split <;> omega
    · rw [show tick c = 0 by simp [tick,h],Nat.add_zero] at bad
      split at bad
      · next eq =>
        apply pass_two
        intro z
        exact pass_opposite (b:=z) (by cases z; exact bad; exact eq.symm.trans bad) _
      · next ne =>
        have inv : c.calc.pass n (phase c 0) (!s)
            (!(c.calc.pass n (phase c 0) (!s) true)) = false := by
          cases e : c.calc.pass n (phase c 0) (!s) true <;>
            simp [e] at ne ⊢ ; simp_all
        apply pass_cons (pass_opposite inv _)
        rw [show tick c = 0 by simp [tick,h],Nat.add_zero]
        apply ih tail
        rw [Bool.not_not]
        exact bad

theorem admitted (good : ∀ c ∈ cs, c.t.Good n) : ∃ b, request n cs 0 b = true := by
  cases e : request n cs 0 true
  · exact ⟨false,sole (s:=false) good e 0⟩
  · exact ⟨true,e⟩

theorem winner_large (big : c.t.p < c.a) (hcell : c.t.F l s b ≤ c.t.F l (!s) b)
    (hb : request n cs 0 b = true) : request n (c::cs) 0 s = true := by
  apply pass_cons (b:=b)
  · rw [Cell.calc,ite_eq_right big.not_ge]
    apply (Site.pass_iff _).mpr
    refine ⟨l,?_⟩
    unfold Site.R Site.level
    split <;> omega
  · simpa [tick,big.not_ge] using hb

theorem mixed_yes {z : Bool} (ht : c.t.Good n) (cheap : Cheap c) (sm : c.a ≤ c.t.p)
    (hcell : c.t.F l s b ≤ c.t.F l (!s) z)
    (low : z ≠ b → c.t.q ≤ c.t.p) :
    c.calc.pass n (phase c 0) s z = true := by
  rw [Cell.calc,ite_eq_left sm]
  apply (Site.pass_iff _).mpr
  refine ⟨false,?_⟩
  simp only [phase,sm,↓reduceIte,tm_zero,Site.level,Bool.false_eq_true,mixed_R,mixed_H]
  change _ ≤ _ + 24*((c.t.p+c.t.p:ℕ):ℤ)
  rw [Nat.cast_add]
  have h : c.t.F l s z < c.t.F l (!s) z + 12*c.t.p := by
    by_cases eq : z = b
    · subst z
      have := ht.pos
      omega
    · have := ht.small (low eq) l s z b
      omega
  have := cheap sm (!l) l s z
  have := cheap sm l (!l) (!s) z
  unfold Site.R
  cases l <;> simp only [Bool.not_false,Bool.not_true] at * <;> omega

theorem winner (ht : c.t.Good n) (cheap : Cheap c)
    (good : ∀ c ∈ cs, c.t.Good n) (hcell : c.t.F l s b ≤ c.t.F l (!s) b)
    (hb : request n cs 0 b = true)
    (other : c.t.q ≤ c.t.p → request n cs 0 (!b) = true → c.t.F l s b ≤ c.t.F l (!s) (!b)) :
    request n (c::cs) 0 s = true := by
  rcases le_or_gt c.a c.t.p with sm|big
  swap
  · exact winner_large big hcell hb
  have p := mixed_yes (l:=l) (z:=b) ht cheap sm hcell (fun no => (no rfl).elim)
  by_cases marked : c.t.q ≤ c.t.p
  · cases e : request n cs 0 (!b)
    · exact pass_cons p (sole good e _)
    · have p' := mixed_yes (l:=l) (z:=!b) ht cheap sm (other marked e) (fun _ => marked)
      apply pass_two
      intro z
      cases b <;> cases z <;> first | exact p | exact p'
  · exact pass_cons p (by simpa [tick,marked] using hb)

/-- A column is decided if either the ordinary comparison or the averaged
comparison has enough room. Only one cheap incoming row need be bounded
in the second disjunct of applications. -/
theorem force_column (ht : c.t.Good n) (j : ℕ) (x : Bool)
    (cheap : c.a ≤ c.t.p →
     c.t.F false s b + c.t.F true s b ≤ (n-44)*c.t.p)
    (other : c.t.p < c.a → ∀ l, 2*c.t.F l s b ≤ (n-20)*c.t.p) :
    c.calc.pass n (phase c j) x b = (x == s) := by
  have low (l : Bool) : c.calc.R n l s b + c.calc.level n (phase c j) < 2*c.calc.H n := by
    rcases le_or_gt c.a c.t.p with le|gt
    · have u := cheap le
      rw [sub_mul] at u
      have := (ht.sum false s b).1
      have := (ht.sum true s b).1
      have := ht.pos
      rw [Cell.calc,ite_eq_left le,mixed_R,Site.level,mixed_H]
      simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add,Site.R,Site.H] at *
      split <;> omega
    · have u := other gt l
      rw [sub_mul] at u
      have v := (ht.sum l s b).1
      simp only [phase,Cell.calc,gt.not_ge,Site.level,Site.R,Site.H,↓reduceIte] at v ⊢
      omega
  by_cases e : x = s
  · subst x
    rw [beq_self_eq_true]
    apply (Site.pass_iff _).mpr
    refine ⟨false,?_⟩
    have h := low false
    unfold Site.level at *
    split at * <;> omega
  · have other : x = !s := by cases x <;> cases s <;> simp_all
    have no : (x == s) = false := by simp [e]
    rw [no,other]
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,ha⟩ := (Site.pass_iff _).mp yes
    have := low a
    have := Site.complement c.calc n a s b
    omega

theorem force_one (ht : c.t.Good n) (cheap : Cheap c) (hn : 204 ≤ n)
    (small : c.a ≤ c.t.p → ∃ l, c.t.F l s b ≤ 74*c.t.p)
    (large : c.t.p < c.a → ∀ l, 2*c.t.F l s b ≤ (n-20)*c.t.p)
    (j : ℕ) (x : Bool) : c.calc.pass n (phase c j) x b = (x == s) := by
  apply force_column ht j x _ large
  intro le
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  obtain ⟨l,hl⟩ := small le
  have p := cheap le (!l) l s b
  rw [sub_mul]
  cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega

theorem force53 (ht : c.t.Good n) (cheap : Cheap c) (hn : 210 ≤ n)
    (short : c.t.F l s b < 52*c.t.p) (j : ℕ) (x : Bool) (tail : List Cell) :
    request n (c::tail) j x = (x == s) := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg c.t.p)
  have ok (z : Bool) : c.calc.pass n (phase c j) x z = (x == s) := by
    have := ht.col l s z b
    apply force_one ht cheap (by omega) (fun _ => ⟨l,by omega⟩) _ j x
    intro _ a
    have := ht.row a l s z
    rw [sub_mul]
    omega
  rw [request,ok,ok];simp

theorem calc_same {a : Cell} {z v : Bool} (p : c.t.p = a.t.p)
    (prev : c.a = a.a) (e : ∀ l s, c.t.F l s b = a.t.F l s z) :
    c.calc.pass n v s b = a.calc.pass n v s z := by
  apply Bool.eq_iff_iff.mpr
  rw [Site.pass_iff,Site.pass_iff]
  simp only [Cell.calc,prev,p]
  split <;>
    simp only [Site.level,Site.R,Site.H,mixed,p,e]

theorem calc_flat (h : Descending.flat c.t) (v s : Bool) :
    c.calc.pass n v s false = c.calc.pass n v s true :=
  calc_same rfl rfl h

theorem calc_to_row {v : Bool} (h : c.calc.pass n v s b = true) :
    ∃ l, c.t.R n l s b ≤ c.t.level n v := by
  obtain ⟨l,hl⟩ := (Site.pass_iff _).mp h
  unfold Cell.calc at hl
  split at hl
  · rw [mixed_R,Site.level,mixed_H] at hl
    simp only [show (mixed c.t).p=c.t.p+c.t.p from rfl,Nat.cast_add] at hl
    rcases le_total (c.t.R n false s b) (c.t.R n true s b) with p|p
    · refine ⟨false,?_⟩
      unfold Site.level
      split_ifs at * <;> omega
    · refine ⟨true,?_⟩
      unfold Site.level
      split_ifs at * <;> omega
  · exact ⟨l,hl⟩
theorem erase (ht : c.t.Good n) (cheap : Cheap c) (hn : 210 ≤ n)
    (short : c.t.F l s b < 52*c.t.p) (v : Cell) (q : ℕ) (pre tail tail' : List Cell)
    (j : ℕ) (x : Bool) :
    request n (pre ++ v :: c :: tail) j x =
    request n (pre ++ ⟨fixCol v.t s q,v.a⟩ :: tail') j x := by
  induction pre generalizing j x with
  | nil =>
    simp only [List.nil_append]
    rw [request,force53 ht cheap hn short,request]
    have e : phase ⟨fixCol v.t s q,v.a⟩ j = phase v j := rfl
    rw [e]
    have f (z : Bool) : (Cell.mk (fixCol v.t s q) v.a).calc.pass n (phase v j) x z =
        v.calc.pass n (phase v j) x s := calc_same rfl rfl (fun _ _ => rfl)
    rw [f,f,ite_eq_left rfl]
    cases s <;> cases v.calc.pass n (phase v j) x false <;>
      cases v.calc.pass n (phase v j) x true <;> decide
  | cons a pre ih =>
    simp only [List.cons_append,request]
    split
    · rfl
    · apply ih

open Descending in
def atSite (A : Chain) (i : ℕ) (d : Bool) : Cell :=
  ⟨paySite A i d,(entry A (next i (!d))).p⟩

open Descending in
theorem cheap_at {A : Chain} {i : ℕ} (h : Good A n) (hi : live A i) (d : Bool) :
    Cheap (atSite A i d) := by
  intro le l l' z u
  rw [show (atSite A i d).t = paySite A i d from rfl, pay_flip A i d l,pay_flip A i d l']
  exact (pay_good h hi (!d)).small le u z l l'

end Burnside253.Incoming
