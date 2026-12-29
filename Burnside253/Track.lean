-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Two
import Burnside253.AnchorWidth
import Burnside253.FirstCreditBase
import Burnside253.Extend
import Mathlib.Data.Finset.SDiff

def Burnside253.Paths.Square.Span.contact (I J : Burnside253.Paths.Square.Span) : ℕ := I.stop-J.start

/-! Ordered images of a finite list. The outside coordinates
of each image are measured in the current word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k : ℕ}

def On (N i : ℕ) : Prop := 0 < i ∧ i ≤ N
instance (N i : ℕ) : Decidable (On N i) := by unfold On;infer_instance

structure Config (m : ℕ) where
  w : Wd m
  s : ℕ → Span

structure Ordered (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (A : Config m) : Prop where
  bar : ∀ i, On N i → Bar F A.w (p i) (A.s i)
  lt : ∀ i j, On N i → On N j → i < j → (A.s i).start < (A.s j).start
  off : ∀ i, ¬On N i → A.s i = ⟨0,0⟩

def Marked (F : Roots (Fin m × Bool)) (A : Wd m) (p : ℕ) (I : Span) (j : ℕ) : Prop :=
  ∃ x, F.family.current x ∧ x.p = p ∧ Run A x I.start I.stop ∧
    ∃ a, I.start ≤ a ∧ a+j*p ≤ I.stop ∧ x.clean a

def unpaid (s : Finset ℕ) (j : ℕ) :=
  if j-1 ∉ s ∧ j+1 ∉ s then 47 else if j-1 ∈ s ∧ j+1 ∈ s then 10 else 27

/-- For i < j, the largest loss at i on turning j. -/
def cost (i j p : ℕ) : ℕ := if i+1 = j then 21*p else 0

structure Front (p d : ℕ) (A B : Wd m) (I J : Span) : Prop where
  same : I.start = J.start
  loss : I.width ≤ J.width+d
  gain : J.width ≤ I.width+d
  keep : A.take (I.stop-d) = B.take (I.stop-d)
  full : A.take (I.start+10*p) = B.take (J.start+10*p)

def Back (p d : ℕ) (A B : Wd m) (I J : Span) : Prop :=
  Front p d (invRev A) (invRev B) (I.reflect A.length) (J.reflect B.length)

structure Step (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (A B : Config m) : Prop where
  side : Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ j, On N j → j < i → Front (p j) (cost j i (p j)) A.w B.w (A.s j) (B.s j)
  right : ∀ j, On N j → i < j → Back (p j) (cost i j (p j)) A.w B.w (A.s j) (B.s j)
  near : ∀ j, On N j → j+1 = i ∨ i+1 = j →
    Neighbors T D hn (p j) (p i) (A.s j).width (B.s j).width

def debt (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 21*q else 0) + (if j+1 ∈ s then 21*q else 0)

section
variable {N i j : ℕ} {s : Finset ℕ}
theorem debt_charge (no : i ∉ s) (pos : 0 < j) (q : ℕ) :
    debt (insert i s) j q = debt s j q + cost j i q + cost i j q := by
  have eq : j-1 = i ↔ i+1 = j := by omega
  unfold debt cost
  by_cases l : j-1 = i
  · have r : j+1 ≠ i := by omega
    simp only [Finset.mem_insert,l,eq.mp l,r,no,true_or,false_or,
      ite_true,ite_false]
    omega
  · by_cases r : j+1 = i
    · simp [Finset.mem_insert,r,l,mt eq.mpr l,no]
    · simp [Finset.mem_insert,r,l,mt eq.mpr l]

end

/-- Actual intersection at the seam between j and j+1, zero if
either endpoint is absent. -/
def touch (N : ℕ) (A : Config m) (j : ℕ) : ℕ :=
  if On N j ∧ On N (j+1) then (A.s j).contact (A.s (j+1)) else 0

/-- Only one of the two contacts must be small. Once that side has
been turned, the ordinary clean-cut bound is restored. -/
def Discount (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : Prop :=
  (j-1 ∉ s ∧ touch N A (j-1) ≤ 2*q) ∨ (j+1 ∉ s ∧ touch N A j ≤ 2*q)

instance (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : Decidable (Discount N A s j q) := by
  unfold Discount;infer_instance

def charge (q t : ℕ) := if t ≤ 2*q then 7*q else max (10*q) t

theorem charge_ge (q t : ℕ) : t ≤ charge q t ∧ 7*q ≤ charge q t := by
  unfold charge;split <;> omega

theorem charge_le (q t : ℕ) : charge q t ≤ max (10*q) t := by
  unfold charge;split <;> omega

def due (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) :=
  if Discount N A s j q then unpaid s j else
  10 + (if j-1 ∈ s then 0 else 20) + (if j+1 ∈ s then 0 else 20)

theorem due_low (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : unpaid s j ≤ due N A s j q := by
  unfold due unpaid
  by_cases l : j-1 ∈ s <;> by_cases r : j+1 ∈ s <;> by_cases c : Discount N A s j q <;> simp [l,r,c]

def SafeSeed (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (A : Config m) : Prop :=
  ∀ j, On N j → Marked F A.w (p j) (A.s j) 50 ∨ Discount N A ∅ j (p j)

def spent (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 10*q+touch N A (j-1) else 0) +
  (if j+1 ∈ s then 10*q+touch N A j else 0)

def remaining (N : ℕ) (A : Config m) (s : Finset ℕ) (j q : ℕ) : ℕ :=
  (if j-1 ∈ s then 0 else 10*q+(if j ∈ s then touch N A (j-1) else charge q (touch N A (j-1)))) +
  (if j+1 ∈ s then 0 else 10*q+(if j ∈ s then touch N A j else charge q (touch N A j)))

/-- At an endpoint the missing neighbor never changes the reading.
Its ten-period budget can be used already in the initial word. -/
def edgeCredit (N i q : ℕ) : ℕ :=
  (if On N (i-1) then 0 else 10*q) + (if On N (i+1) then 0 else 10*q)

def HasSmall (N : ℕ) (p : ℕ → ℕ) (j : ℕ) : Prop :=
  (On N (j-1) ∧ p (j-1) ≤ p j) ∨ (On N (j+1) ∧ p (j+1) ≤ p j)

instance (N : ℕ) (p : ℕ → ℕ) (j : ℕ) : Decidable (HasSmall N p j) := by
  unfold HasSmall
  infer_instance

def allowance (N : ℕ) (p : ℕ → ℕ) (j : ℕ) :=
  max (edgeCredit N j (p j)) (if HasSmall N p j then 7*p j else 0)

/-- A one-turn test propagated by comparing the two exterior bars of a square. -/
def Future (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ) (p : ℕ → ℕ)
    (s : Finset ℕ) (A : Config m) (c : ℕ → ℕ) : Prop :=
  ∀ {D : RankData m}, D.Rel = Selection.nextRel T k → ∀ {j B}, On N j → j ∉ s →
    Step T D hn N p j A B → Ordered (nextRoots T hn) N p B →
    51*p j + 2 ≤ (B.s j).width + debt s j (p j) + c j

def edge (N : ℕ) (p : ℕ → ℕ) (j : ℕ) := edgeCredit N j (p j)

/-- An upper bound for unturned bars and a lower bound for all bars.
A turned bar may have only 52 periods before paying for its neighbours. -/
structure Reserve (n N : ℕ) (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop where
  low : ∀ j, On N j → (if j ∈ s then 51*p j else 47*p j) ≤
    (A.s j).width + debt s j (p j) + (if j ∈ s then edgeCredit N j (p j) else 0)
  high : ∀ j, On N j → j ∉ s →
    (A.s j).width + 72*p j ≤ n*p j + spent N A s j (p j) + allowance N p j
  keep : ∀ j, On N j → (if j ∈ s then 11*p j else 10*p j) + remaining N A s j (p j) ≤ (A.s j).width
  stamp : ∀ j, On N j → j ∉ s → ∀ F, Ordered F N p A →
    Marked F A.w (p j) (A.s j) (due N A s j (p j))
  inside : ∀ i ∈ s, On N i

open Burnside253.Step (withRoots)

def Permit (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) (p : ℕ) (I : Span) : Prop :=
  I.width+65*p ≤ n*p ∧ HasShortGate T ∧ PriorSmall (nextRoots T hn) X p I.start ∧
    FirstCredit T (withRoots T) X p I.start (I.width+72*p-n*p+2)

def Qualified (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) (p : ℕ) (I : Span) : Prop :=
  I.width+72*p ≤ n*p ∨ Permit T hn X p I ∨ Permit T hn (invRev X) p (I.reflect X.length)

def Flexible (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (X : Wd m) : Prop :=
  X ∈ T.Can k ∧ ∀ {p I}, Bar (nextRoots T hn) X p I → 52*p ≤ I.width → Qualified T hn X p I

structure Valid (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  low : ∀ j, On N j → 47*p j ≤ (A.s j).width + debt s j (p j)
  turned : ∀ j, On N j → j ∈ s → 51*p j ≤ (A.s j).width + debt s j (p j)
  high : ∀ j, On N j → j ∉ s → (A.s j).width + 65*p j ≤ n*p j + debt s j (p j)
  high_long : ∀ j, On N j → j ∉ s → ¬ HasShortGate T →
    (A.s j).width + 72*p j ≤ n*p j + debt s j (p j)
  future : Future T hn N p s A (fun _ => 0)
  origin : s = ∅ → ∀ j, On N j → Qualified T hn A.w (p j) (A.s j)

  reserve : Reserve n N p s A

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n} {N i j : ℕ} {A : Config m}
    {p : ℕ → ℕ} {s : Finset ℕ}

theorem Reserve.clean (h : Reserve n N p s A) (j : ℕ) (hj : On N j)
    (own : j ∉ s) (F : Roots (Fin m × Bool)) (ord : Ordered F N p A) :
    Marked F A.w (p j) (A.s j) (unpaid s j) := by
  obtain ⟨x,c,p,r,a,l,u,cl⟩ := h.stamp j hj own F ord
  exact ⟨x,c,p,r,a,l,(Nat.add_le_add_left (Nat.mul_le_mul_right _ (due_low ..)) _).trans u,cl⟩

theorem Reserve.fresh_beside (h : Reserve n N p s A) (hj : On N j)
    (own : j ∉ s) (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) :
    27*p j ≤ (A.s j).width := by
  have keep := h.keep j hj
  simp only [remaining,ite_eq_right own] at keep
  have := charge_ge (p j) (touch N A (j-1))
  have := charge_ge (p j) (touch N A j)
  have := charge_ge (p j) (touch N A i)
  rcases near with l|r
  · rw [l,ite_eq_right no] at keep
    omega
  rw [show j-1=i by omega,ite_eq_right no] at keep
  omega

theorem Valid.beside (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (near : j+1 = i ∨ i+1 = j) : 27*p j ≤ (A.s j).width := by
  by_cases own : j ∈ s
  · have low := h.turned j hj own
    unfold debt at low
    rcases near with l|r
    · rw [l,ite_eq_right no] at low
      split at low <;> omega
    · rw [show j-1 = i by omega,ite_eq_right no] at low
      split at low <;> omega
  exact h.reserve.fresh_beside hj own no near

end Burnside253.Paths.Track
