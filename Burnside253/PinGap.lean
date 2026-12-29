-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice

/-! # Freezing consecutive unmatched sites

A falling threshold at a site depends on its incoming period. The
outgoing cell of an unmatched neighbour can be frozen to false by
induction along the query ray. -/
namespace Burnside253.Incoming
open Adaptive Descending
variable {A : Chain} {n w : ℤ} {E : ℕ → Prop}

namespace Valid

/-- Exact local test. Only a false outgoing bit is tested if the
outgoing neighbour also belongs to the gap. -/
theorem pin_pass (h : Valid A n) (liveE : ∀ i, E i → live A i)
    (pass : ∀ i, E i → ∀ d k b r, (E (next i d) → r = false) →
      (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  have along (d : Bool) (i : ℕ) (e : E i) (k : ℕ) (b : Bool) :
      request n (walk A i d) k b = !b := by
    induction i using WellFounded.induction (measure (fun i => room A i d)).wf generalizing k b with
    | h i ih =>
      have hi := liveE _ e
      rw [walk_eq hi d,request]
      have z := pass i e d k b false (fun _ => rfl)
      by_cases nextE : E (next i d)
      · have lt : room A (next i d) d < room A i d := by
          unfold live at hi
          cases d <;> simp [room,next] <;> omega
        have tail := ih (next i d) lt nextE
        rw [z]
        split
        · rfl
        · next ne =>
          rw [tail]
          cases b <;> cases v : (atSite A i d).calc.pass n (phase (atSite A i d) k) _ true <;>
            simp_all
      · have o := pass i e d k b true (fun a => (nextE a).elim)
        rw [z,o,ite_eq_left rfl]
  intro i e
  have chosen := h.accepted (liveE i e) true
  rw [along _ _ e] at chosen
  exact ⟨by simpa using chosen,fun d => along d i e⟩

private theorem small_paid (h : Valid A n) (hn : 2*w+44 ≤ n) {i : ℕ} {d l r : Bool}
    (hi : live A i) (small : (site A i d).F l false r ≤ w*(entry A i).p) :
    (paySite A i d).F l false r ≤ w*(entry A i).p := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  rw [add_mul,mul_assoc] at bound
  have := (h.table _ hi d).sum l false r
  have := pay_band A i d l false r
  have ep : (site A i d).p = (entry A i).p := rfl
  simp only [Site.H,ep] at *
  omega

theorem pass_outgoing (h : Valid A n) (hn : 2*w + 44 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∀ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (entry A i).p)
  rw [add_mul,mul_assoc] at bound
  rw [force_column (s:=false) (pay_good h.toGood hi d)]
  · cases b <;> rfl
  · intro _
    have := h.small_paid hn hi (small false)
    have := h.small_paid hn hi (small true)
    change (paySite A i d).F _ _ _ + (paySite A i d).F _ _ _ ≤ (n-44)*(entry A i).p
    rw [sub_mul]
    omega
  · intro _ l
    have := h.small_paid hn hi (small l)
    change 2*(paySite A i d).F _ _ _ ≤ (n-20)*(entry A i).p
    rw [sub_mul]
    omega

theorem pin_outgoing_at (h : Valid A n) (hn : 2*w + 44 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d l r, (E (next i d) → r = false) →
      (site A i d).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k b r hr
  exact h.pass_outgoing hn (liveE _ e) (fun l => small i e d l r hr)

theorem pin_outgoing (h : Valid A n) (hn : 234 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d l r, (E (next i d) → r = false) →
      (site A i d).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_outgoing_at (w:=95) (by omega) liveE small

theorem pass_row62 (h : Valid A n) (hn : 2*w + 62 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b := by
  have bound := mul_le_mul_of_nonneg_right hn (Int.natCast_nonneg (site A i d).p)
  rw [add_mul,mul_assoc] at bound
  obtain ⟨l,s⟩ := small
  have t := h.small_paid (w:=w) (by omega) hi s
  have ep : (paySite A i d).p = (site A i d).p := rfl
  change (paySite A i d).F l false r ≤ w*(paySite A i d).p at t
  rw [←ep] at bound
  rw [force_column (s:=false) (pay_good h.toGood hi d)]
  · cases b <;> rfl
  · intro le
    have e : (paySite A i d).F (!l) false r < (paySite A i d).F l false r + 12*(paySite A i d).p :=
      cheap_at h.toGood hi d le (!l) l false r
    change (paySite A i d).F _ _ _ + (paySite A i d).F _ _ _ ≤ (n-44)*(paySite A i d).p
    rw [sub_mul]
    cases l <;> simp only [Bool.not_true,Bool.not_false] at * <;> omega
  · intro _ a
    have e := (pay_good h.toGood hi d).row a l false r
    change 2*(paySite A i d).F _ _ _ ≤ (n-20)*(paySite A i d).p
    rw [sub_mul]
    omega

theorem pass_row (h : Valid A n) (hn : 2*w + 68 ≤ n)
    {i k : ℕ} {d b r : Bool} (hi : live A i)
    (small : ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    (atSite A i d).calc.pass n (phase (atSite A i d) k) b r = !b :=
  h.pass_row62 (w:=w) (by omega) hi small

/-- Existence of a single short incoming row suffices. The larger
incoming period uses the central level, the smaller one pays only 12. -/
theorem pin_row_at (h : Valid A n) (hn : 2*w + 68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ d r, (E (next i d) → r = false) →
      ∃ l, (site A i d).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k b r hr
  exact h.pass_row hn (liveE _ e) (small i e d r hr)

theorem pin_gap_at (h : Valid A n) (hn : 2*w + 68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ w*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_row_at hn liveE
  intro i e d r hr
  refine ⟨false,?_⟩
  cases d
  · exact small i e r false hr (fun _ => rfl)
  · exact small i e false r (fun _ => rfl) hr

theorem pin_gap (h : Valid A n) (hn : 258 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_gap_at (w:=95) (by omega) liveE small

/-- On a side with an unmatched incoming neighbour only its false
row is known. This is the only side that needs the smaller bound r. -/
theorem pin_mixed_at {r : ℤ} (h : Valid A n) (hn : 2*w+44 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ w*(entry A i).p)
    (tight : ∀ i, E i → ∀ d b, E (next i (!d)) → (E (next i d) → b = false) →
      (site A i d).F false false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_pass liveE
  intro i e d k s b hb
  by_cases prev : E (next i (!d))
  · exact h.pass_row hr (liveE _ e) ⟨false,tight i e d b prev hb⟩
  apply h.pass_outgoing hn (liveE _ e)
  intro l
  cases d
  · exact small i e b l hb (fun a => (prev a).elim)
  · exact small i e l b (fun a => (prev a).elim) hb

theorem pin_mixed {r : ℤ} (h : Valid A n) (hn : 234 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ 95*(entry A i).p)
    (tight : ∀ i, E i → ∀ d b, E (next i (!d)) → (E (next i d) → b = false) →
      (site A i d).F false false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b :=
  h.pin_mixed_at (w:=95) (by omega) hr liveE small tight

/-- Undirected spelling: at an isolated index use 95, elsewhere r.
The matched side of a pair is allowed to be true. -/
theorem pin_mixed_lr {r : ℤ} (h : Valid A n) (hn : 234 ≤ n) (hr : 2*r+68 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (small : ∀ i, E i → ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ 95*(entry A i).p)
    (tight : ∀ i, E i → (E (i-1) ∨ E (i+1)) →
      ∀ l b, (E (i-1) → l = false) → (E (i+1) → b = false) →
      (entry A i).F l false b ≤ r*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_mixed hn hr liveE small
  intro i e d b prev out
  cases d
  · exact tight i e (.inr prev) b false out (fun _ => rfl)
  · exact tight i e (.inl prev) false b (fun _ => rfl) out

theorem pin_isolated (h : Valid A n) (hn : 234 ≤ n)
    (liveE : ∀ i, E i → live A i)
    (isolated : ∀ i, E i → ¬ E (i+1))
    (small : ∀ i, E i → ∀ l r, (E (i-1) → l = false) → (E (i+1) → r = false) →
      (entry A i).F l false r ≤ 95*(entry A i).p) :
    ∀ i, E i → solve A n i = false ∧ ∀ d k b, request n (walk A i d) k b = !b := by
  apply h.pin_outgoing hn liveE
  intro i e d l r _
  have right := isolated i e
  have left : ¬ E (i-1) := by
    intro a
    apply isolated _ a
    rw [Nat.sub_add_cancel (liveE _ e).1]
    exact e
  cases d
  · exact small i e r l (fun h => (left h).elim) (fun h => (right h).elim)
  · exact small i e l r (fun h => (left h).elim) (fun h => (right h).elim)

end Valid

/-! The bounds for the response part are sharp under the abstract
table hypotheses alone. These examples do not assert realizability
by marked words. Both have two letters of slack in the lower sum. -/
namespace GapBoundary

def first : Entry := ⟨4,fun _ s _ => if s then 522 else 380,fun _ _ => false,fun _ _ _ => false,false⟩
def second : Entry :=
  ⟨4,fun l s _ => if s then (if l then 475 else 522)
                   else (if l then 427 else 380),fun _ _ => false,fun _ _ _ => false,false⟩

def pair : Chain := [first,second]

private theorem choices {i : ℕ} (hi : live pair i) : i = 1 ∨ i = 2 := by
  have : 1 ≤ i ∧ i ≤ 2 := hi
  omega

theorem pair_valid : Valid pair 245 := by
  refine ⟨⟨?_,?_,by intro i hi;rcases choices hi with rfl|rfl <;> decide⟩⟩
  · intro i hi d
    rcases choices hi with rfl|rfl <;> cases d <;>
      refine ⟨by decide,?_,?_,?_,?_⟩
    all_goals
      first
      | (intro (_ : _ ≤ _) l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b; cases l <;> cases s <;> cases b <;> decide)
  · intro i hi d no
    rcases choices hi with rfl|rfl <;> cases d
    · exact fun _ _ => rfl
    · exact absurd (by decide) no
    · exact absurd (by decide) no
    · exact fun _ _ => rfl

theorem pair_small (i : ℕ) (hi : live pair i) (l r : Bool)
    (left : live pair (i-1) → l = false) (_right : live pair (i+1) → r = false) :
    (entry pair i).F l false r ≤ 95*(entry pair i).p := by
  rcases choices hi with rfl|rfl
  · exact (by decide : (380:ℤ) ≤ 95*4)
  rw [left (by decide)]
  exact (by decide : (380:ℤ) ≤ 95*4)

theorem pair_obstruction : request 245 (walk pair 2 true) 0 true = true := by
  change request 245 [atSite pair 2 true] 0 true = true
  rw [request,phase]
  simp only [show (atSite pair 2 true).a ≤ (atSite pair 2 true).t.p by decide,
    ↓reduceIte,BurnsideOdd.tm_zero]
  decide

def singleton : Chain := [⟨2,fun _ s _ => if s then 238 else 190,fun _ _ => false,fun _ _ _ => false,false⟩]

theorem singleton_valid : Valid singleton 233 := by
  refine ⟨⟨?_,?_,by
      intro i hi
      obtain rfl : i = 1 := by have : 1 ≤ i ∧ i ≤ 1 := hi; omega
      decide⟩⟩
  · intro i hi d
    have : 1 ≤ i ∧ i ≤ 1 := hi
    obtain rfl : i = 1 := by omega
    cases d <;> refine ⟨by decide,?_,?_,?_,?_⟩
    all_goals
      first
      | (intro (_ : _ ≤ _) l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b c; cases l <;> cases s <;> cases b <;> cases c <;> decide)
      | (intro l s b; cases l <;> cases s <;> cases b <;> decide)
  · intro i hi d _
    have : 1 ≤ i ∧ i ≤ 1 := hi
    obtain rfl : i = 1 := by omega
    cases d <;> exact fun _ _ => rfl

theorem singleton_small (i : ℕ) (hi : live singleton i) (d l r : Bool) :
    (site singleton i d).F l false r ≤ 95*(entry singleton i).p := by
  have : 1 ≤ i ∧ i ≤ 1 := hi
  obtain rfl : i = 1 := by omega
  cases d <;> exact (by decide : (190:ℤ) ≤ 95*2)

theorem singleton_obstruction : request 233 (walk singleton 1 true) 0 true = true := by
  change request 233 [atSite singleton 1 true] 0 true = true
  rw [request,phase]
  simp only [show (atSite singleton 1 true).a ≤ (atSite singleton 1 true).t.p by decide,
    ↓reduceIte,BurnsideOdd.tm_zero]
  decide

end GapBoundary
end Burnside253.Incoming




