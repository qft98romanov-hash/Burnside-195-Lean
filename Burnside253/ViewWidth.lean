-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewPath
import Burnside253.ExtraForce

/-! Uniform lower bounds for the images of all visited sites. -/
namespace Burnside253.Incoming
open Descending Adaptive
open Paths (zero)
variable {A B C : Chain} {n : ℤ} {i j t u a b r : ℕ}

theorem width_from_pay (v : Valid A n) (hi : live A i) {l s b : Bool}
    (lb : (n-104)*((entry A i).p:ℤ) < 2*(paySite A i true).F l s b) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l s b := by
  have := ((v.table _ hi true).sum l s b).1
  have := pay_band A i true l s b
  simp only [Site.H,site,↓reduceIte] at *
  rw [sub_mul] at lb ⊢
  omega

theorem opposite_width (v : Valid A n) (hi : live A i) (l b : Bool) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l (!solve A n i) b := by
  obtain ⟨x,y,w⟩ := v.best hi
  have eq := w.low x w.left y w.right (!solve A n i)
  apply width_from_pay v hi
  have g := pay_good v.toGood hi true
  have s := (g.sum x (solve A n i) y).1
  have r := g.row x l (!solve A n i) y
  have c := g.col l (!solve A n i) y b
  simp only [Site.H] at s
  change (n-104)*((paySite A i true).p:ℤ) < _
  rw [sub_mul]
  omega

namespace PrefixMatch
variable (h : PrefixMatch A B u)
include h

theorem seen_width (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lo : 0 < i) (hi : i < u) (ch : Seen A B n i) (l b : Bool) :
    (n-104)*((entry A i).p:ℤ) < 2*(entry A i).F l (solve A n i) b := by
  rcases ch with head|test
  · have key := opposite_width w (h.liveB lo hi.le) l b
    rw [zero_iff.mpr fixed] at key
    rw [h.read hi,head.1]
    unfold zero at key
    simpa only [Bool.not_false] using
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show n-104 ≤ n-104 by omega)
        (Int.natCast_nonneg _)) key
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    have ha := h.liveA lo hi.le
    apply width_from_pay v ha
    have lb := long_cell (pay_good v.toGood ha true) (cheap_at v.toGood ha true) c l (solve A n i) b
    simp only [Site.H,atSite] at lb
    change (n-104)*((paySite A i true).p:ℤ) < _
    rw [sub_mul]
    by_cases c₀ : (entry A (next i (!true))).p ≤ (paySite A i true).p <;>
      simp only [c₀,↓reduceIte] at lb <;> omega

/-- A request that continues through a shared entry or a change
of its decision rules out every short reading on the resulting side. -/
theorem seen_spread (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 195 ≤ n) (sp : Spread A i) (lo : 0 < i) (hi : i < u)
    (ch : Seen A B n i) (l b : Bool) :
    47*((entry A i).p:ℤ) < (entry A i).F l (solve A n i) b := by
  rcases ch with head|test
  · rw [head.1,h.read hi]
    rw [Spread,h.read hi,h.paidAt hi] at sp
    by_contra! bad
    have eq := (w.forced208 (h.liveB lo hi.le) lb sp bad).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    exact v.long208 (h.liveA lo hi.le) lb sp c l (solve A n i) b

theorem seen_long (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 195 ≤ n) (sp : Spread A i) (lo : 0 < i) (hi : i < u) (ch : Seen A B n i) :
    47*((entry A i).p:ℤ) < Sweep.len A (solve A n) i :=
  h.seen_spread v w fixed lb sp lo hi ch (solve A n (i-1)) (solve A n (i+1))

theorem seen_bound (v : Valid A n) (w : Valid B n) (fixed : ZeroTest B n)
    (lb : 195 ≤ n) (lo : 0 < i) (hi : i < u)
    (ch : Seen A B n i) (l b : Bool)
    (small : (entry A i).F l (solve A n i) b ≤ 48*(entry A i).p)
    (low : ∀ a r, (paySite A i true).F a (solve A n i) r <
      (paySite A i true).F a (!solve A n i) r) : False := by
  rcases ch with head|test
  · rw [head.1,h.paidAt hi] at low
    rw [head.1,h.read hi] at small
    have eq := (w.forced92 (h.liveB lo hi.le) lb small low).1
    rw [zero_iff.mpr fixed] at eq
    contradiction
  · obtain ⟨⟨k,s,c⟩,_⟩ := h.test_more lo hi test
    have key := v.force92 (h.liveA lo hi.le) lb (d:=true) (l:=l) (s:=solve A n i)
      (b:=b) small low k s
    exact c ((key false).trans (key true).symm)

end PrefixMatch
end Burnside253.Incoming
