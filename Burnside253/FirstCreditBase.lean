-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AnchorPosition

/-! A quantitative form of independent correction at the left end. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)

variable {m n k : ℕ}

/-- Every possible right extension with this prefix has the indicated saving. -/
def FirstCredit (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (A : Wd m) (p i e : ℕ) : Prop :=
  ∀ {B Y I I'}, Square.Side T D p B Y I I' → I.start = i →
    B.take (i+11*p) = A.take (i+11*p) → n*p+e ≤ I.width+I'.width+21*p

/-- A clean occurrence of fifty periods. -/
def Clean50 (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (K : Span) : Prop :=
  ∃ x, F.family.current x ∧ x.p = u ∧ Run X x K.start K.stop ∧
    ∃ a, K.start ≤ a ∧ a+50*u ≤ K.stop ∧ x.clean a

/-- A neighbour used to obtain the credit has to be present in all
registrations. The upper test only looks as far as the next start. -/
def PriorGuard (F : Roots (Fin m × Bool)) (X : Wd m) (u : ℕ) (K : Span) (i : ℕ) : Prop :=
  Clean50 F X u K ∨ (K.stop < i+2*u ∧
    ∀ r J, Bar F X r J → Square.Rich F X r J → J.start < K.start → J.stop < K.start+2*u)

def PriorSmall (F : Roots (Fin m × Bool)) (X : Wd m) (p i : ℕ) : Prop :=
  ∃ u K, Bar F X u K ∧ Square.Rich F X u K ∧ u ≤ p ∧ K.start < i ∧
    PriorGuard F X u K i ∧
    ∀ r J, Bar F X r J → Square.Rich F X r J → K.start < J.start → J.start < i → False

variable {p i e : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B L U R a S X G Y : Wd m} {I J : Span}

theorem FirstCredit.mono (h : FirstCredit T D A p i e) {d} (sm : d ≤ e) :
    FirstCredit T D A p i d := by
  intro V W H K side start eq
  have := h side start eq
  omega

theorem FirstCredit.change (h : FirstCredit T D A p i e)
    (eq : B.take (i+11*p) = A.take (i+11*p)) : FirstCredit T D B p i e := by
  intro V W H K side start keep
  exact h side start (keep.trans eq)

end Burnside253.Paths.Track
