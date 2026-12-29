-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Incoming

namespace Burnside253.Incoming
open BurnsideOdd Adaptive
variable {k : ℕ} {T : ℕ → Cell} {J : ℕ → ℕ} {n : ℤ}

private theorem peak (f : ℕ → ℕ) (m : ℕ) : ∃ i, i ≤ m ∧ ∀ j, j ≤ m → f j ≤ f i := by
  induction m with
  | zero => exact ⟨0,le_rfl,fun j h => by rw [show j = 0 by omega]⟩
  | succ m ih =>
    obtain ⟨i,hi,h⟩ := ih
    by_cases big : f i ≤ f (m+1)
    · refine ⟨m+1,le_rfl,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_rfl
      · exact (h j (by omega)).trans big
    · refine ⟨i,by omega,?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl|lt
      · exact le_of_not_ge big
      · exact h j (by omega)

def Linked (T : ℕ → Cell) (k : ℕ) := ∀ i, i < k →
    (T i).t.q = (T (i+1)).t.p ∧ (T (i+1)).a = (T i).t.p

theorem advances (hk : 0 < k) (same : T k = T 0) (linked : Linked T k)
    (hj : ∀ i, i < k → J (i+1) = J i + tick (T i)) : J 0 < J k := by
  obtain ⟨i,hi,large⟩ := peak (fun i => (T i).t.p) (k-1)
  have left : (T i).a ≤ (T i).t.p := by
    cases i with
    | zero =>
      have e := (linked (k-1) (by omega)).2
      rw [show k-1+1=k by omega,same] at e
      rw [e]; exact large _ le_rfl
    | succ j =>
      rw [(linked j (by omega)).2]
      exact large j (by omega)
  have right : (T i).t.q ≤ (T i).t.p := by
    rw [(linked i (by omega)).1]
    by_cases e : i+1=k
    · rw [e,same]; exact large _ (by omega)
    · exact large _ (by omega)
  have one := hj i (by omega)
  rw [show tick (T i) = 1 by simp [tick,left,right]] at one
  have mono (a b : ℕ) (le : a ≤ b) (end' : b ≤ k) : J a ≤ J b := by
    induction b with
    | zero => rw [show a=0 by omega]
    | succ b ih =>
      by_cases eq : a=b+1
      · rw [eq]
      · have := ih (by omega) (by omega)
        rw [hj b (by omega)]
        omega
  have := mono 0 i (by omega) (by omega)
  have := mono (i+1) k (by omega) le_rfl
  omega

private theorem first {a m : ℕ}
    (hj : ∀ i, i < m → J (i+1) = J i + tick (T i))
    (lo : J 0 ≤ a) (hi : a < J m) : ∃ i, i < m ∧ J i = a ∧
      (T i).a ≤ (T i).t.p ∧ (T i).t.q ≤ (T i).t.p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : a < J m
    · obtain ⟨i,hi',e,h⟩ := ih (fun i h => hj i (by omega)) hm
      exact ⟨i,by omega,e,h⟩
    · have he := hj m (Nat.lt_succ_self _)
      unfold tick at he
      refine ⟨m,by omega,?_⟩
      split at he <;> omega

theorem no_three (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : Linked T k)
    (hj : ∀ i, i < 3*k → J (i+1) = J i + tick (T i))
    (good : ∀ i, i < 2*k → (T i).t.Good n)
    (cont : ∀ i, i < 3*k → ∃ s, (T i).calc.Continues n (phase (T i) (J i)) s) : False := by
  have he := same 0 (by omega)
  rw [Nat.zero_add] at he
  have lt := advances hk he linked (J := J) (fun i hi => hj i (by omega))
  let d := J k - J 0
  have hd : 0 < d := by unfold d; omega
  have shift : ∀ i, i ≤ 2*k → J (i+k) = J i + d := by
    intro i
    induction i with
    | zero => rw [Nat.zero_add]; unfold d; omega
    | succ i ih =>
      intro h
      rw [show i+1+k = i+k+1 by omega, hj (i+k) (by omega), hj i (by omega),
        same i h, ih (by omega)]
      omega
  have hi := shift k (by omega)
  rw [show k+k = 2*k by omega] at hi
  apply tm_overlapFree d (J 0)
  refine ⟨hd,?_⟩
  intro j hj'
  obtain ⟨i,hip,eq,ha,hq⟩ := first (m := 2*k) (J := J) (T := T) (a := J 0+j)
    (fun i hi => hj i (by omega)) (by omega) (by unfold d at *; omega)
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hip, shift i (by omega)] at hc'
  simp only [phase,ha,↓reduceIte] at hc hc'
  rw [← eq]
  exact Site.unique (good_calc (good i hip)) (small_calc hq) hc hc'

def seg (T : ℕ → Cell) : ℕ → ℕ → List Cell
  | _, 0 => []
  | i, m+1 => T i :: seg T (i+1) m

def idx (T : ℕ → Cell) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => idx T j i + tick (T i)

variable {n : ℤ} {T : ℕ → Cell} {j a m k : ℕ} {left right : List Cell} {s : Bool}

theorem continues_of_ne
    (h : request n (seg T a m ++ left) (idx T j a) s ≠
         request n (seg T a m ++ right) (idx T j a) s) :
    ∀ i, a ≤ i → i < a+m → ∃ b, (T i).calc.Continues n (phase (T i) (idx T j i)) b := by
  induction m generalizing a s with
  | zero => intros; omega
  | succ m ih =>
    intro i lo hi
    have hc : (T a).calc.Continues n (phase (T a) (idx T j a)) s := by
      intro he
      apply h
      simp only [seg, List.cons_append, request, he, ↓reduceIte]
    by_cases e : i = a
    · subst i; exact ⟨s,hc⟩
    · unfold Site.Continues at hc
      simp only [seg, List.cons_append, request, hc, ↓reduceIte] at h
      exact ih (a := a+1) h i (by omega) (by omega)

theorem independent (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : Linked T k)
    (good : ∀ i, i < 2*k → (T i).t.Good n)
    (left right : List Cell) (j : ℕ) (s : Bool) :
    request n (seg T 0 (3*k) ++ left) j s = request n (seg T 0 (3*k) ++ right) j s := by
  by_contra h
  exact no_three (J := idx T j) hk same linked (fun _ _ => rfl) good
    (fun i hi => continues_of_ne (a := 0) (j := j) h i (Nat.zero_le i) (by omega))

end Burnside253.Incoming
