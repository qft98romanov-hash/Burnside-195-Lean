-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Adaptive

namespace Burnside253.Adaptive
open BurnsideOdd
variable {k : ℕ} {T : ℕ → Site} {J : ℕ → ℕ} {n : ℤ}

theorem tick_cycle (hk : 0 < k) (same : T k = T 0)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (hj : ∀ i, i < k → J (i+1) = J i + (T i).tick) :
    J 0 < J k := by
  have aux : ∀ i, i ≤ k → J 0 ≤ J i ∧
      (J i = J 0 → (T 0).p + i ≤ (T i).p) := by
    intro i
    induction i with
    | zero => intro; simp
    | succ i ih =>
      intro hi
      obtain ⟨h1,h2⟩ := ih (by omega)
      have he := hj i hi
      unfold Site.tick at he
      have hl := linked i hi
      split at he <;> omega
  obtain ⟨h,h'⟩ := aux k le_rfl
  rw [same] at h'
  omega

theorem first_tick {a m : ℕ}
    (hj : ∀ i, i < m → J (i+1) = J i + (T i).tick)
    (lo : J 0 ≤ a) (hi : a < J m) : ∃ i, i < m ∧ J i = a ∧ (T i).q ≤ (T i).p := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : a < J m
    · obtain ⟨i,hi',e,h⟩ := ih (fun i h => hj i (by omega)) hm
      exact ⟨i,by omega,e,h⟩
    · have he := hj m (Nat.lt_succ_self _)
      unfold Site.tick at he
      refine ⟨m,by omega,?_⟩
      split at he <;> omega

/-- A query cannot continue on three full repeats of linked tables.
The queried bits can be arbitrary, as can the starting index. -/
theorem no_three_blocks (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (hj : ∀ i, i < 3*k → J (i+1) = J i + (T i).tick)
    (good : ∀ i, i < 2*k → (T i).Good n)
    (cont : ∀ i, i < 3*k → ∃ s, (T i).Continues n (tm (J i)) s) : False := by
  have he := same 0 (by omega)
  rw [Nat.zero_add] at he
  have lt := tick_cycle hk he linked (J := J) (fun i hi => hj i (by omega))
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
  obtain ⟨i,hip,eq,hq⟩ := first_tick (m := 2*k) (J := J) (T := T) (a := J 0+j)
    (fun i hi => hj i (by omega)) (by omega) (by unfold d at *; omega)
  obtain ⟨s,hc⟩ := cont i (by omega)
  obtain ⟨s',hc'⟩ := cont (i+k) (by omega)
  rw [same i hip, shift i (by omega)] at hc'
  rw [← eq]
  exact Site.unique (good i hip) hq hc hc'

theorem four_free {N L R : ℕ} (hk : 2 ≤ k) (hn : 9*k ≤ N)
    (hl : L ≤ 3*k+1) (hr : R ≤ 3*k+1) : L + R + 4 ≤ N := by omega

end Burnside253.Adaptive
