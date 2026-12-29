-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubPriorityGoal

/-! The fixed point test for a list has no recursive calls to the
decisions at larger neighbours. Their bits are simply set to false.
Ordinary requests at smaller or equal neighbours still explore a ray. -/
namespace Burnside253.Incoming
open Descending
open Paths (zero)
variable {A B : Chain} {n : ℤ} {i j : ℕ}

def ZeroTest (A : Chain) (n : ℤ) : Prop := ∀ i, live A i → step A n zero i = false

theorem zero_iff : solve A n = zero ↔ ZeroTest A n := by
  constructor
  · intro e i _
    rw [← e,← solve_eq,e]
    rfl
  · intro h
    symm
    apply unique
    intro i
    by_cases hi : live A i
    · exact (h _ hi).symm
    simp [step,hi,zero]

theorem allow_zero (A : Chain) (n : ℤ) (i : ℕ) (d b : Bool) :
    allow A n zero i d b =
      if silent A i d then !b else
      if (entry A i).p < (entry A (next i d)).p then !b else
        request n (walk A (next i d) d) 0 b := by
  cases b <;> rfl

/-- Comparison at a single head uses the allowed sets computed with
zero data. Priorities need only coincide for the two actual sets. -/
structure EqualHead (A B : Chain) (n : ℤ) (i j : ℕ) : Prop where
  liveL : live A i
  liveR : live B j
  allow : ∀ d, Incoming.allow A n zero i d = Incoming.allow B n zero j d
  lengths : (entry A i).F = (entry B j).F
  paid : (paySite A i true).F = (paySite B j true).F
  tie : (entry A i).tie (Incoming.allow A n zero i false) (Incoming.allow A n zero i true) =
    (entry B j).tie (Incoming.allow B n zero j false) (Incoming.allow B n zero j true)

theorem EqualHead.same (e : EqualHead A B n i j) :
    step A n zero i = step B n zero j := by
  have t := e.tie
  rw [e.allow,e.allow] at t
  simp only [step,e.liveL,e.liveR,↓reduceIte,e.allow,t,basis,pick,optimal,site,e.lengths,e.paid]

theorem ZeroTest.transfer (h : ZeroTest A n)
    (matchesHead : ∀ j, live B j → ∃ i, EqualHead A B n i j) : ZeroTest B n := by
  intro j hj
  obtain ⟨i,e⟩ := matchesHead j hj
  exact e.same.symm.trans (h i e.liveL)

end Burnside253.Incoming
