-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerOverlap
import Burnside253.CornerMixed

/-! Terminal coverage of cyclic marks. Arithmetic on relative phases
is carried out on the actual phased lines, including a full-width mark. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y V : Line α} {s w : ℕ} {S : Family α}

theorem Line.no_divisor (hit : Match V y s V.p) (lt : y.p < V.p) : V.p%y.p ≠ 0 := by
  intro bad
  have mult := Nat.mod_add_div' V.p y.p
  rw [bad,zero_add] at mult
  have loop (i) : y.letter (i+V.p) = y.letter i := by
    conv => lhs;rw [←mult]
    exact periodic_add_mul y.periodic _ _
  have e : V = y := by
    apply eq_of_tail (s:=s)
    intro i hi
    have h := Nat.mod_add_div' (i-s) V.p
    have sm := Nat.mod_lt (i-s) V.pos
    rw [show i = (s+(i-s)%V.p)+(i-s)/V.p*V.p by omega,
      periodic_add_mul V.periodic,periodic_add_mul loop]
    exact hit _ (by omega) (by omega)
  rw [e] at lt
  exact lt_irrefl _ lt

/-- A line covering a whole mark and two periods of the next
would either violate the preceding blocker, or give a smaller
period of the mark. Here 's' is the start of the first mark. -/
theorem terminal_forward (hx : S.current x) (hy : S.current y)
    (mark : Match V x s w) (wide : 10*x.p ≤ w) (fit : w ≤ V.p)
    (block : w < V.p → V.letter (s+V.p-1) ≠ x.letter (s+x.p-1))
    (full : Match V y s (V.p+2*x.p)) : False := by
  have pos := x.pos
  have small : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s fun i hi =>
      (mark _ (by omega) (by omega)).symm.trans (full _ (by omega) (by omega))
  have diff : V ≠ y := fun h => (by have := congrArg Line.p h; omega)
  have large : 2*x.p < y.p := by
    by_contra! bad
    exact diff (eq_of_sum full (by omega))
  have agree : Match x y s w := fun i lo hi =>
    (mark i lo hi).symm.trans (full i lo (by omega))
  have gap : w < x.p + y.p := by
    by_contra! bad
    have := congrArg Line.p (eq_of_sum agree bad)
    omega
  let r := V.p%y.p
  have rp : 0 < r := Nat.pos_of_ne_zero (Line.no_divisor
    (full.inside (a:=s) le_rfl (by omega)) (by omega))
  have lt : r < y.p := Nat.mod_lt _ y.pos
  have split : r+V.p/y.p*y.p = V.p := Nat.mod_add_div' _ _
  have pad : y.p ≤ V.p/y.p*y.p := by
    have : 0 < V.p/y.p := Nat.div_pos (by omega) y.pos
    exact Nat.le_mul_of_pos_left _ this
  have shift (i : ℕ) (lo : s ≤ i) (hi : i < s+2*x.p) :
      y.letter (i+r) = x.letter i := by
    rw [←periodic_add_mul y.periodic (i+r) (V.p/y.p),Nat.add_assoc,split,
      ←full _ (by omega) (by omega),V.periodic,mark _ lo (by omega)]
  by_cases fits : r+x.p ≤ w
  · have h (i : ℕ) (lo : s ≤ i) (hi : i < s+x.p) : x.letter (i+r) = x.letter i := by
      rw [agree _ (by omega) (by omega),shift _ lo (by omega)]
    have ge := x.shift_bound rp h
    apply block (by omega)
    rw [full _ (by omega) (by omega),show s+V.p-1=s+r-1+V.p/y.p*y.p by omega,
      periodic_add_mul y.periodic,←agree _ (by omega) (by omega),
      ←x.periodic (s+r-1),show s+r-1+x.p=s+x.p-1+r by omega,h _ (by omega) (by omega)]
  · have ge := x.shift_bound (r:=s) (show 0 < y.p-r by omega) (by
      intro i lo hi
      rw [←shift (i+(y.p-r)) (by omega) (by omega),show i+(y.p-r)+r=i+y.p by omega,
        y.periodic,←agree i lo (by omega)])
    omega

end Burnside253.Geometry

