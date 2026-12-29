-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftQuery
import Burnside253.PairedEdges

/-! A periodic obstruction may use the last shared site as its
endpoint. Its own entry is never queried: the last observed cell
uses that site's period, which is still common. -/
namespace Burnside253.Incoming.PrefixMatch
open Descending Adaptive
variable {A B C : Chain} {n : ℤ} {i j t u a b c r d : ℕ}
    {R : ℕ → ℕ → Prop}
variable (h : PrefixMatch A B u)
include h

variable (fixed : ZeroTest B n) (head : HeadChange A n i) (lo : 0 < i)
    (p : Paired (relabel A (solve A n)) C R) (ord : OrderedPairs R)
    (full : ∀ j, i ≤ j → j ≤ u → ∃ t, R j t)
    (sound : ∀ j, i ≤ j → j < u → ¬ silent A j true)
include p ord full sound

omit h in
theorem follow_closed (start : i ≤ t) (hit : R t a) (ok : t+d ≤ u) :
    R (t+d) (a+d) := by
  induction d with
  | zero => exact hit
  | succ d ih =>
    have before := ih (by omega)
    have snd := sound (t+d) (by omega) ok
    obtain ⟨v,hv⟩ := full (t+d+1) (by omega) ok
    by_contra bad
    exact snd (((relabel_mirror A (solve A n)).silent_iff
      (p.places _ _ before).1 true).mp (p.silent_gap (d:=true) ord before hv bad))

omit h in
theorem range_closed (start : i ≤ t) (hit : R t a) (last : R b c) (stop : b ≤ u) (le : a ≤ c) :
    t+(c-a) = b := by
  have tb : t ≤ b := le_of_not_gt fun gt => le.not_gt ((ord _ _ _ _ last hit).mp gt)
  have pair := follow_closed p ord full sound start hit (show t+(b-t) ≤ u by omega)
  rw [Nat.add_sub_of_le tb] at pair
  have := (p.unique _ _ _ _ pair last).mp rfl
  omega

end Burnside253.Incoming.PrefixMatch
