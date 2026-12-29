-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Payment

namespace Burnside253.Descending.Mirror
open Adaptive Incoming
variable {A B : Chain} {f : ℕ → ℕ} {x : State} {m d s : Bool} {i : ℕ} {n : ℤ}

theorem prop_words (h : Mirror A B f x m) (hi : live B i) (d l s b : Bool) :
    (proposed B i d).F l s b = (proposed A (f i) (swap m d)).F
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b) := by
  have ep : (site B i d).p = (site A (f i) (swap m d)).p := h.periods _
  simp only [proposed,h.boost _ hi,h.words _ hi,h.tags _ hi,swap_not,ep]

theorem eligible_iff (h : Mirror A B f x m) (hi : live B i) :
    eligible B i ↔ eligible A (f i) := by
  have ep (d) : (proposed B i d).p = (proposed A (f i) (swap m d)).p := h.periods _
  have eq (d) : (proposed B i d).q = (proposed A (f i) (swap m d)).q := by
    change (entry B (next i d)).p = (entry A (next (f i) (swap m d))).p
    rw [h.periods,h.order _ hi]
  constructor
  · intro valid d l s a b
    let w := swap m d
    have ok := valid w (swap (x (next i (!w))) l) (swap (x i) s)
      (swap (x (next i w)) a) (swap (x (next i w)) b)
    simp only [h.prop_words hi,h.words _ hi,swap_swap,swap_not,ep,eq] at ok
    simpa only [w,swap_swap] using ok
  · intro valid d l s a b
    simp only [h.prop_words hi,h.words _ hi,swap_not,ep,eq]
    exact valid _ _ _ _ _

theorem pay_words (h : Mirror A B f x m) (hi : live B i) (d l s b : Bool) :
    (paySite B i d).F l s b = (paySite A (f i) (swap m d)).F
      (swap (x (next i (!d))) l) (swap (x i) s) (swap (x (next i d)) b) := by
  by_cases ok : eligible B i
  · rw [pay_as ok,pay_as ((h.eligible_iff hi).mp ok),h.prop_words hi]
  rw [pay_plain ok,pay_plain (mt (h.eligible_iff hi).mpr ok),h.words _ hi]

theorem pay_costs (h : Mirror A B f x m) (hi : live B i) (g : Good B n) (d l z b : Bool) :
    (paySite B i d).F l z b = (paySite A (f i) (swap m d)).F
      (swap (mask B x i (!d)) l) (swap (x i) z) (swap (mask B x i d) b) := by
  have adjust (d b : Bool) (l : Bool) :
      (paySite B i d).F l z b =
        (paySite B i d).F l z (swap (x (next i d)) (swap (mask B x i d) b)) := by
    by_cases hs : silent B i d
    · exact pay_quiet g hi hs _ _ _ _
    · simp [mask,hs]
  rw [adjust d b l,pay_flip B i d,adjust (!d) l,← pay_flip B i d,
    h.pay_words hi,swap_swap,swap_swap]

theorem pay_pass (h : Mirror A B f x m) (hi : live B i) (d : Bool) (n : ℤ) (v s b : Bool) :
    (paySite B i d).pass n v s b =
    (paySite A (f i) (swap m d)).pass n v (swap (x i) s) (swap (x (next i d)) b) := by
  have ep : (paySite B i d).p = (paySite A (f i) (swap m d)).p := h.periods i
  apply Bool.eq_iff_iff.mpr
  rw [Site.pass_iff,Site.pass_iff]
  simp only [Site.R,Site.H,Site.level,ep,h.pay_words hi,swap_not]
  constructor
  · rintro ⟨a,le⟩
    exact ⟨_,le⟩
  · rintro ⟨a,le⟩
    exact ⟨swap (x (next i (!d))) a,by simpa only [swap_swap]⟩

end Burnside253.Descending.Mirror
