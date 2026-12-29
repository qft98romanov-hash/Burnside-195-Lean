-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Clock

namespace Burnside253.Adaptive
open BurnsideOdd

def seg (T : ℕ → Site) : ℕ → ℕ → List Site
  | _, 0 => []
  | i, m+1 => T i :: seg T (i+1) m

def idx (T : ℕ → Site) (j : ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => idx T j i + (T i).tick

variable {n : ℤ} {T : ℕ → Site} {j a m k : ℕ} {left right : List Site} {s : Bool}

theorem continues_of_ne
    (h : ask n (seg T a m ++ left) (idx T j a) s ≠
         ask n (seg T a m ++ right) (idx T j a) s) :
    ∀ i, a ≤ i → i < a+m → ∃ b, (T i).Continues n (tm (idx T j i)) b := by
  induction m generalizing a s with
  | zero => intros; omega
  | succ m ih =>
    intro i lo hi
    have hc : (T a).Continues n (tm (idx T j a)) s := by
      intro he
      apply h
      simp only [seg, List.cons_append, ask, he, ↓reduceIte]
    by_cases e : i = a
    · subst i; exact ⟨s,hc⟩
    · unfold Site.Continues at hc
      simp only [seg, List.cons_append, ask, hc, ↓reduceIte] at h
      exact ih (a := a+1) h i (by omega) (by omega)

theorem independent (hk : 0 < k)
    (same : ∀ i, i < 2*k → T (i+k) = T i)
    (linked : ∀ i, i < k → (T i).q = (T (i+1)).p)
    (good : ∀ i, i < 2*k → (T i).Good n)
    (left right : List Site) (j : ℕ) (s : Bool) :
    ask n (seg T 0 (3*k) ++ left) j s = ask n (seg T 0 (3*k) ++ right) j s := by
  by_contra h
  exact no_three_blocks (J := idx T j) hk same linked (fun _ _ => rfl) good
    (fun i hi => continues_of_ne (a := 0) (j := j) h i (Nat.zero_le i) (by omega))

theorem congr_prefix
    (eq : ∀ j s, ask n left j s = ask n right j s)
    (pre : List Site) (j : ℕ) (x : Bool) :
    ask n (pre ++ left) j x = ask n (pre ++ right) j x := by
  induction pre generalizing j x with
  | nil => exact eq j x
  | cons a pre ih =>
    simp only [List.cons_append, ask]
    split
    · rfl
    · apply ih

def fixCol (a : Site) (b : Bool) (q : ℕ) : Site :=
  {a with q := q, F := fun l s _ => a.F l s b}

theorem erase {t : Site} {l b : Bool} (ht : t.Good n) (hn : 232 ≤ n)
    (short : t.F l s b < 52*t.p) (u : Site) (q : ℕ) (pre tail tail' : List Site)
    (j : ℕ) (x : Bool) :
    ask n (pre ++ u :: t :: tail) j x = ask n (pre ++ fixCol u s q :: tail') j x := by
  apply congr_prefix
  intro i y
  rw [forced_delete ht hn short, ask]
  exact (ite_eq_left (rfl : (fixCol u s q).pass n (tm i) y false =
    (fixCol u s q).pass n (tm i) y true)).symm

/-- The table from the last page of the 251 note. Units are single letters. -/
def example249 : Site where
  p := 20
  q := 21
  F l s b :=
    let f := 1877 - 419 * ((if l then 1 else 0 : ℤ) + (if b then 1 else 0))
    if s then 4581 - f else f

set_option maxRecDepth 4000 in
theorem example_good : example249.Good 249 := by
  constructor
  · decide
  · intro l s b; cases l <;> cases s <;> cases b <;> decide
  · intro l l' s b; cases l <;> cases l' <;> cases s <;> cases b <;> decide
  · intro l s b b'; cases l <;> cases s <;> cases b <;> cases b' <;> decide
  · intro bad; exact absurd bad (by decide)

theorem example_result :
    example249.F true false true = 1039 ∧
    example249.G 249 true false = 5807 ∧
    example249.G 249 true false ≤ 5820 ∧
    ∀ j tail, ask 249 (example249 :: tail) j true = false ∧
      ask 249 (example249 :: tail) j false = true := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro j tail
  have d := forced_response (s := false) (l := true) (b := true)
    example_good (by decide) (by decide) j
  exact ⟨d true tail,d false tail⟩

end Burnside253.Adaptive
