-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Geometry
import BurnsideOdd.Periodic

/-! Two overlaps on the *same* primitive periodic stream. When both
neighbours have periods just below 10p they impose two small periods.
A long enough intersection propagates the first period backwards over
a complete copy of the central period. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l r a b s t u v d e j : ℕ}

/-- To test a shift of a periodic stream, one full period in any phase
suffices. -/
theorem Line.shift_bound (x : Line α) (hd : 0 < d)
    (agree : ∀ i, r ≤ i → i < r+x.p → x.letter (i+d) = x.letter i) : x.p ≤ d := by
  have tail : ∀ i, r ≤ i → x.letter (i+d) = x.letter i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases small : i < r+x.p
      · exact agree i hi small
      have := x.pos
      let k := i-x.p
      have eq : i = k+x.p := by unfold k;omega
      rw [eq,Nat.add_right_comm,x.periodic,x.periodic]
      exact ih k (by omega) (by omega)
  apply x.least _ hd
  intro i
  have h := tail (i+r*x.p) (by have := Nat.le_mul_of_pos_right r x.pos;omega)
  rw [Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic] at h
  exact h

/-- If the d-periodic interval to the right extends far enough across
the e-periodic one, slide every missing d-comparison forwards by e.
The two intervals are specified by the ranges of their comparisons. -/
theorem Line.two_shifts (x : Line α) (hd : 0 < d) (he : 0 < e)
    (first : ∀ i, l ≤ i → i < a → x.letter (i+d) = x.letter i)
    (second : ∀ i, r ≤ i → i < b → x.letter (i+e) = x.letter i)
    (meet : l+d ≤ b) (room : l+e ≤ a) (full : r+x.p ≤ a) : x.p ≤ d := by
  have extend (k : ℕ) : ∀ i, l-i ≤ k → r ≤ i → i < a → x.letter (i+d) = x.letter i := by
    induction k with
    | zero => exact fun i hi _ ha => first i (by omega) ha
    | succ k ih =>
      intro i hi hr ha
      by_cases hi' : l ≤ i
      · exact first i hi' ha
      calc
        _ = x.letter (i+d+e) := (second _ (by omega) (by omega)).symm
        _ = x.letter (i+e) := by
          rw [Nat.add_right_comm]
          exact ih _ (by omega) (by omega) (by omega)
        _ = _ := second _ hr (by omega)
  exact x.shift_bound (r:=r) hd (fun i lo hi => extend l i (by omega) lo (by omega))

/-- On a common reading, the neighbour period y.p provides the much
smaller shift 10p−y.p on x. The resulting comparison interval can be
moved forward by any number j of full periods. -/
theorem Match.short_shift (h : Match x y s u) (j : ℕ) (hd : y.p+d = 10*x.p) :
    ∀ i, s+j*x.p+y.p ≤ i → i < s+j*x.p+u → x.letter (i+d) = x.letter i := by
  intro i lo hi
  let k := i-j*x.p-y.p
  have eq : i = k+y.p+j*x.p := by unfold k; omega
  rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic,
    Nat.add_assoc,hd,periodic_add_mul x.periodic]
  rw [h k (by omega) (by omega),h (k+y.p) (by omega) (by omega),y.periodic]

/-- Joint overlap estimate. For a central width W measured from s to
t+v, put B=(j+10)p. If W ≥ B, the sum u+v is strictly below W−B+21p.
This is stronger than adding two independent bounds of 11p. -/
theorem two_ends (hx : S.current x) (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x ≠ z) (h : Match x y s u) (g : Match x z t v)
    (wide : s+j*x.p+10*x.p ≤ t+v) :
    s+j*x.p+u < t+11*x.p := by
  by_contra! bad
  obtain ⟨u₁,u₂,_⟩ := overlap hx hy xy h
  obtain ⟨v₁,v₂,_⟩ := overlap hx hz xz g
  have ly : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hi => h _ (by omega) (by omega))
  have lz : z.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hz le t t (fun i hi => g _ (by omega) (by omega))
  let d := 10*x.p-y.p
  let e := 10*x.p-z.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = 10*x.p := Nat.add_sub_of_le lz.le
  have first := h.short_shift j hd
  have second := g.short_shift 0 he
  rw [zero_mul,Nat.add_zero] at second
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry
