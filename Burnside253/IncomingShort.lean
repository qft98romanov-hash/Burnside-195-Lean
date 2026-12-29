-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingChoice

/-! # A query starting at counter zero stops within two copies

Unlike a general factor of Thue–Morse, the prefix cannot be a square.
The ordered cells of one period give a positive counter increment d.
If the query passes twice through them, the continuing tables at the
advances force a square prefix of length 2*d. -/

namespace Burnside253.Incoming
open BurnsideOdd Adaptive Descending
variable {k : ℕ} {T : ℕ → Cell} {n : ℤ}

/-- An odd period would translate the equal pair at 1 and 2 to
an even position, where consecutive values are always opposite. -/
theorem no_square_prefix (d : ℕ) (hd : 0 < d) (sq : ∀ j, j < d → tm j = tm (j+d)) :
    False := by
  induction d using Nat.strongRecOn with
  | _ d ih =>
    obtain ⟨r, rfl | rfl⟩ : ∃ r, d = 2*r ∨ d = 2*r+1 := ⟨d/2,by omega⟩
    · apply ih r (by omega) (by omega)
      intro j hj
      have eq := sq (2*j) (by omega)
      rw [← Nat.mul_add,tm_two_mul,tm_two_mul] at eq
      exact eq
    · by_cases zero : r = 0
      · subst r
        have := odd_of_tm_eq_succ (k:=0) (sq 0 (by omega))
        omega
      · have eq : tm (1+(2*r+1)) = tm (1+(2*r+1)+1) := by
          rw [show 1+(2*r+1)+1 = 2+(2*r+1) by omega,
            ← sq 1 (by omega),← sq 2 (by omega)]
          exact (tm_two_mul 1).symm
        have := odd_of_tm_eq_succ eq
        omega

private theorem first_tick {j m : ℕ} (hj : j < idx T 0 m) :
    ∃ i, i < m ∧ idx T 0 i = j ∧
      (T i).a ≤ (T i).t.p ∧ (T i).t.q ≤ (T i).t.p := by
  induction m with
  | zero => simp [idx] at hj
  | succ m ih =>
    by_cases h : j < idx T 0 m
    · obtain ⟨i,lt,eq,le⟩ := ih h
      exact ⟨i,by omega,eq,le⟩
    · refine ⟨m,by omega,?_⟩
      rw [idx,tick] at hj
      split at hj <;> omega

theorem no_two (hk : 0 < k) (same : ∀ i, i < k → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < k → (T i).t.Good n)
    (cont : ∀ i, i < 2*k → ∃ s, (T i).calc.Continues n (phase (T i) (idx T 0 i)) s) :
    False := by
  have he := same 0 hk
  rw [Nat.zero_add] at he
  have pos : 0 < idx T 0 k := advances hk he linked (J:=idx T 0) (fun _ _ => rfl)
  have shift : ∀ i, i ≤ k → idx T 0 (i+k) = idx T 0 i + idx T 0 k := by
    intro i
    induction i with
    | zero => simp [idx]
    | succ i ih =>
      intro hi
      rw [show i+1+k = i+k+1 by omega,idx,idx,same i hi,ih (by omega)]
      omega
  apply no_square_prefix _ pos
  intro j hj
  obtain ⟨i,hi,eq,ha,hq⟩ := first_tick hj
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hi,shift i hi.le] at hc'
  simp only [phase,ha,↓reduceIte,eq] at hc hc'
  exact Site.unique (good_calc (good i hi)) (small_calc hq) hc hc'

theorem independent_two (hk : 0 < k) (same : ∀ i, i < k → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < k → (T i).t.Good n)
    (left right : List Cell) (s : Bool) :
    request n (seg T 0 (2*k) ++ left) 0 s =
    request n (seg T 0 (2*k) ++ right) 0 s := by
  by_contra h
  exact no_two hk same linked good fun i hi =>
    continues_of_ne (a:=0) (j:=0) h i (Nat.zero_le i) (by omega)

theorem independent_short (hk : 0 < k) (same : ∀ i, i < 2*k-1 → T (i+k) = T i)
    (linked : Linked T k) (good : ∀ i, i < 2*k-1 → (T i).t.Good n)
    (left right : List Cell) (s : Bool) :
    request n (seg T 0 (3*k-1) ++ left) 0 s =
    request n (seg T 0 (3*k-1) ++ right) 0 s := by
  by_contra h
  apply no_two hk (fun i hi => same i (by omega)) linked (fun i hi => good i (by omega))
  exact fun i hi => continues_of_ne (a:=0) (j:=0) h i (Nat.zero_le i) (by omega)

variable {A B : Chain} {d e : Bool}

theorem segment_at (z : ℕ → ℕ) (F : ℕ → Cell) (a m : ℕ)
    (succ : ∀ t, a ≤ t → t+1 < a+m → z (t+1) = next (z t) d)
    (present : ∀ t, a ≤ t → t < a+m → live A (z t) ∧ atSite A (z t) d = F t) :
    ∃ tail, walk A (z a) d = seg F a m ++ tail := by
  induction m generalizing a with
  | zero => exact ⟨_,by rw [seg,List.nil_append]⟩
  | succ m ih =>
    obtain ⟨ha,eq⟩ := present a le_rfl (by omega)
    by_cases zero : m = 0
    · subst m
      exact ⟨walk A (next (z a) d) d,by rw [walk_eq ha,eq,seg,seg];rfl⟩
    obtain ⟨tail,h⟩ := ih (a+1) (fun t l u => succ t (by omega) (by omega))
      (fun t l u => present t (by omega) (by omega))
    exact ⟨tail,by rw [walk_eq ha,eq,← succ a le_rfl (by omega),h,seg,List.cons_append]⟩

/-- Index zero here denotes the first cell queried. Only consecutive edges
inside the two matching blocks are required. The two directions may differ. -/
theorem Valid.request_two_from (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t+1 < 2*k → z (t+1) = next (z t) d)
    (sw : ∀ t, t+1 < 2*k → w (t+1) = next (w t) e)
    (agree : ∀ t, t < 2*k → live A (z t) ∧ live B (w t) ∧ atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, t < k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (z 0) d) 0 s = request n (walk B (w 0) e) 0 s := by
  let F := fun t => atSite A (z t) d
  have linked : Linked F k := by
    intro t ht
    have step := sz t (by omega)
    have pos := (agree t (by omega)).1.1
    have back : next (z (t+1)) (!d) = z t := by
      rw [step]
      cases d <;> simp [next]
      omega
    change (entry A (next (z t) d)).p = (entry A (z (t+1))).p ∧
      (entry A (next (z (t+1)) (!d))).p = (entry A (z t)).p
    rw [back,step]
    exact ⟨rfl,rfl⟩
  have good : ∀ t, t < k → (F t).t.Good n :=
    fun t ht => pay_good h.toGood (agree t (by omega)).1 d
  obtain ⟨left,l⟩ := segment_at (A:=A) (d:=d) z F 0 (2*k)
    (fun t _ u => sz t (by omega)) (fun t _ u => ⟨(agree t (by omega)).1,rfl⟩)
  obtain ⟨right,r⟩ := segment_at (A:=B) (d:=e) w F 0 (2*k)
    (fun t _ u => sw t (by omega)) (by
      intro t _ u
      obtain ⟨_,hb,eq⟩ := agree t (by omega)
      exact ⟨hb,eq.symm⟩)
  rw [l,r]
  exact independent_two hk per linked good left right s

/-- Index zero is the head. No equality or liveness assumption on the
head itself is needed, only on cells 1 through 2*k. -/
theorem Valid.request_two (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t < 2*k → z (t+1) = next (z t) d)
    (sw : ∀ t, t < 2*k → w (t+1) = next (w t) e)
    (agree : ∀ t, 0 < t → t ≤ 2*k → live A (z t) ∧ live B (w t) ∧
      atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, 0 < t → t ≤ k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (next (z 0) d) d) 0 s = request n (walk B (next (w 0) e) e) 0 s := by
  rw [← sz 0 (by omega),← sw 0 (by omega)]
  apply h.request_two_from hk (fun t => z (t+1)) (fun t => w (t+1))
    (fun t ht => sz _ ht) (fun t ht => sw _ ht) (fun t ht => agree (t+1) (by omega) ht)
  intro t ht
  rw [show t+k+1 = t+1+k by omega]
  exact per (t+1) (by omega) ht

theorem Valid.request_short (h : Valid A n) (hk : 0 < k) (z w : ℕ → ℕ)
    (sz : ∀ t, t < 3*k-1 → z (t+1) = next (z t) d)
    (sw : ∀ t, t < 3*k-1 → w (t+1) = next (w t) e)
    (agree : ∀ t, 0 < t → t < 3*k → live A (z t) ∧ live B (w t) ∧
      atSite A (z t) d = atSite B (w t) e)
    (per : ∀ t, 0 < t → t < 2*k → atSite A (z (t+k)) d = atSite A (z t) d) (s : Bool) :
    request n (walk A (next (z 0) d) d) 0 s = request n (walk B (next (w 0) e) e) 0 s :=
  h.request_two hk z w (fun t ht => sz _ (by omega)) (fun t ht => sw _ (by omega))
    (fun t lo hi => agree _ lo (by omega)) (fun t lo hi => per _ lo (by omega)) s

end Burnside253.Incoming


