-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Sweep
import Burnside253.IncomingChoice

/-! Rigidity of small configurations on matching tables. The two chains
may have different boundaries, lengths and tie functions. Only the first
chain is required to satisfy the cost bounds. -/
namespace Burnside253.Incoming
open Descending Sweep
variable {A B : Chain} {n : ℤ} {x y : State} {i j l r m t : ℕ}

/-- A match ignores priorities, and it need not identify the neighbouring periods. -/
structure MatchAt (A B : Chain) (j l : ℕ) : Prop where
  first : live A j
  second : live B l
  per : (entry A j).p = (entry B l).p
  tab : ∀ a s b, (entry A j).F a s b = (entry B l).F a s b

def Peak (A : Chain) (j : ℕ) : Prop :=
  (entry A (j-1)).p ≤ (entry A j).p ∧ (entry A (j+1)).p ≤ (entry A j).p

/-- Opposite bits at matching small sites would require a length change
strictly greater than 24 periods. -/
theorem Valid.small_gap (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (ne : x j ≠ y l) :
    (entry A j).F (y (l-1)) (y l) (y (l+1)) + 24*(entry A j).p <
      (entry A j).F (x (j-1)) (y l) (x (j+1)) := by
  have left := hx j e.first
  have right := hy l e.second
  have sum := ((h.table j e.first true).sum (x (j-1)) (x j) (x (j+1))).1
  have eq : (!x j) = y l := by cases a : x j <;> cases b : y l <;> simp_all
  simp only [bound,len,site,↓reduceIte,Adaptive.Site.H,add_mul] at left right sum
  rw [← e.tab,← e.per] at right
  rw [eq] at sum
  omega

theorem Valid.small_neighbors (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (ne : x j ≠ y l) :
    x (j-1) ≠ y (l-1) ∧ x (j+1) ≠ y (l+1) := by
  have gap := h.small_gap hx hy e ne
  have table := h.table j e.first true
  constructor
  · intro eq
    rw [eq] at gap
    have v := table.col (y (l-1)) (y l) (x (j+1)) (y (l+1))
    simp only [site,↓reduceIte] at v
    omega
  · intro eq
    rw [eq] at gap
    have v := table.row (x (j-1)) (y (l-1)) (y l) (y (l+1))
    simp only [site,↓reduceIte] at v
    omega

theorem Valid.small_peak (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (e : MatchAt A B j l) (peak : Peak A j) :
    x j = y l := by
  by_contra ne
  have gap := h.small_gap hx hy e ne
  have a := (h.table j e.first false).small peak.1 (x (j+1)) (y l) (x (j-1)) (y (l-1))
  have b := (h.table j e.first true).small peak.2 (y (l-1)) (y l) (x (j+1)) (y (l+1))
  simp only [site,Bool.false_eq_true,↓reduceIte] at a b
  omega

/-- Agreement at any one interior point propagates in both directions. -/
theorem Valid.small_propagate (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (left : i < m) (right : m < t) (hit : x m = y (m+r))
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  suffices aux : ∀ k z, i < z → z < t → z ≤ m+k → m ≤ z+k → x z = y (z+r) from
    aux (j+m) j lo hi (by omega) (by omega)
  intro k
  induction k with
  | zero =>
    intro z _ _ a b
    rwa [show z = m by omega]
  | succ k ih =>
    intro z iz zt a b
    by_contra ne
    obtain ⟨l,u⟩ := h.small_neighbors hx hy (matchesAt z iz zt) ne
    rcases lt_trichotomy z m with lt|eq|gt
    · apply u
      rw [show z+r+1 = z+1+r by omega]
      exact ih _ (by omega) (by omega) (by omega) (by omega)
    · exact ne (eq.symm ▸ hit)
    · apply l
      rw [show z+r-1 = z-1+r by omega]
      exact ih _ (by omega) (by omega) (by omega) (by omega)

theorem Valid.small_block (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (peak : ∃ z, i < z ∧ z < t ∧ Peak A z)
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  obtain ⟨z,l,u,p⟩ := peak
  exact h.small_propagate hx hy matchesAt l u (h.small_peak hx hy (matchesAt z l u) p) lo hi

private theorem peak_between (A : Chain) (i r : ℕ) (hr : 0 < r)
    (start : (entry A i).p = (entry A (i+r)).p)
    (stop : (entry A (i+1)).p = (entry A (i+1+r)).p) :
    ∃ z, i < z ∧ z ≤ i+r ∧ Peak A z := by
  suffices aux : ∀ d, 0 < d → ∃ z, i < z ∧ z ≤ i+d ∧
      ∀ v, i < v → v ≤ i+d → (entry A v).p ≤ (entry A z).p by
    obtain ⟨z,l,u,best⟩ := aux r hr
    refine ⟨z,l,u,?_,?_⟩
    · by_cases eq : z-1 = i
      · rw [eq,start]
        exact best _ (by omega) le_rfl
      · exact best _ (by omega) (by omega)
    · by_cases eq : z = i+r
      · rw [eq,show i+r+1 = i+1+r by omega,← stop,← eq]
        exact best _ (by omega) (by omega)
      · exact best _ (by omega) (by omega)
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro _
    by_cases zero : d = 0
    · refine ⟨i+1,by omega,by omega,fun v l u => ?_⟩
      rw [show v=i+1 by omega]
    obtain ⟨z,l,u,best⟩ := ih (by omega)
    rcases le_total (entry A (i+(d+1))).p (entry A z).p with old|new
    · refine ⟨z,l,by omega,fun v a b => ?_⟩
      by_cases eq : v=i+(d+1)
      · exact eq.symm ▸ old
      · exact best _ a (by omega)
    · refine ⟨i+(d+1),by omega,le_rfl,fun v a b => ?_⟩
      by_cases eq : v=i+(d+1)
      · rw [eq]
      · exact (best _ a (by omega)).trans new

/-- Two translates suffice. Only the period of the boundary site is needed,
not its table or any rule for ties. -/
theorem Valid.small_periodic (h : Valid A n) (hx : Width A n (-44) x)
    (hy : Width B n (-44) y) (hr : 0 < r) (length : i+r < t)
    (start : (entry A i).p = (entry A (i+r)).p)
    (stop : (entry A (i+1)).p = (entry A (i+1+r)).p)
    (matchesAt : ∀ z, i < z → z < t → MatchAt A B z (z+r))
    (lo : i < j) (hi : j < t) : x j = y (j+r) := by
  obtain ⟨z,l,u,p⟩ := peak_between A i r hr start stop
  exact h.small_block hx hy matchesAt ⟨z,l,by omega,p⟩ lo hi

end Burnside253.Incoming
