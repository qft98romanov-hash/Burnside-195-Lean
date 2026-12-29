-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriceForce

namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n : ℤ} {i : ℕ} {s d : Bool}

theorem Valid.force72 (h : Valid A n) (hi : live A i) (hn : 188 ≤ n)
    (small : ∀ a b, (site A i d).F a s b ≤ 72*(site A i d).p)
    (j : ℕ) (y z : Bool) :
    (atSite A i d).calc.pass n (phase (atSite A i d) j) y z = (y == s) := by
  have ht := pay_good h.toGood hi d
  have paid (a : Bool) : (paySite A i d).F a s z ≤ 72*(paySite A i d).p := by
    change _ ≤ (72:ℤ)*(site A i d).p
    have := pay_band A i d a s z
    dsimp only at this
    have := small a z
    omega
  have cst := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (paySite A i d).p)
  apply paid_column ht j y
  · intro _
    simp only [atSite,sub_mul]
    have := paid true
    have := paid false
    omega
  · intro _ a
    have low := (ht.sum a s z).1
    have pos := ht.pos
    unfold Site.H at low
    have := paid a
    simp only [atSite]
    omega

theorem Valid.forced72 (h : Valid A n) (hi : live A i) (hn : 188 ≤ n)
    (small : ∀ a b, (entry A i).F a s b ≤ 72*(entry A i).p) :
    solve A n i = s ∧ ∀ d j z, request n (walk A i d) j z = (z == s) := by
  have all (d : Bool) (j : ℕ) (z : Bool) : request n (walk A i d) j z = (z == s) := by
    have eq (a : Bool) : (atSite A i d).calc.pass n (phase (atSite A i d) j) z a =
        (z == s) := by
      cases d
      · exact h.force72 hi hn (d:=false) (s:=s) (fun u v => small v u) j z a
      · exact h.force72 hi hn (d:=true) (s:=s) small j z a
    rw [walk_eq hi d,request,eq,eq];simp
  have yes := h.accepted hi true
  rw [all] at yes
  exact ⟨beq_iff_eq.mp yes,all⟩

#print axioms Valid.forced72
end Burnside253.Incoming
