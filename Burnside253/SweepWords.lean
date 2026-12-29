-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SweepKeep
import Burnside253.WordStep

/-! A finite table path induces a guarded path between the corresponding
words. The realization assumptions concern individual states and turns
only. In particular no path or extension is assumed in ChartWords. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain State live)
open Sweep (Width Guard Flip bound)

variable {m n k : ℕ}

/-- Geometry of a chain of images in one word family. The final
condition is directional, matching the source-length test on flips. -/
structure ChartWords (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (A : Chain) (w : State → Wd m) (hn : 229 ≤ n) : Prop where
  good : Descending.Good A n
  same : ∀ x y, (∀ i, live A i → x i = y i) → w x = w y
  fit : ∀ x (q : ℕ), 41 ≤ q → Width A n (q:ℤ) x → Strip T D q (w x)
  last : ∀ x, Guard A n 61 x → Last (nextRoots T (by omega)).family n (w x)
  turn : ∀ x y, Width A n n x → Flip A 22 x y → FullTurn T D (n-22) (w x) (w y)

variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Chain} {w : State → Wd m} {hn : 229 ≤ n} {x y : State} {Z : Wd m}

namespace ChartWords

theorem flip_mono {c : ℤ} (hc : 22 ≤ c) (e : Flip A c x y) : Flip A 22 x y := by
  obtain ⟨i,hi,hb,he⟩ := e
  exact ⟨i,hi,lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg _)) hb,he⟩

theorem guard_mono {r : ℤ} (hr : r ≤ 61) (e : Guard A n r x) : Guard A n 61 x :=
  ⟨e.1,fun i hi he => (e.2 i hi he).mono hr⟩

theorem link (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Sweep.Edge A c (Guard A n r) x y) : Link T D (w x) (w y) :=
  link_of_last (by omega) sel
    ⟨h.fit x 83 (by decide) e.1.1,h.fit y 83 (by decide) e.2.1.1,
      h.turn x y (e.1.1.mono (by omega)) (flip_mono hc e.2.2)⟩
    (h.last x (guard_mono hr e.1)) (h.last y (guard_mono hr e.2.1))

theorem travel (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    {c r : ℤ} (hc : 22 ≤ c) (hr : r ≤ 61)
    (e : Relation.EqvGen (Sweep.Edge A c (Guard A n r)) x y) : Travel T D (w x) (w y) := by
  induction e with
  | rel _ _ e => exact .rel _ _ (h.link sel hc hr e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

theorem core (h : ChartWords T D A w hn) (x : State) :
    ∃ y, Core T D (w y) ∧ Relation.ReflTransGen (Flip A 190) x y := by
  obtain ⟨y,hy,path⟩ := Sweep.core_keep h.good (by omega) x
  exact ⟨y,h.fit y 41 le_rfl hy,path⟩

theorem connect (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : Width A n 41 x) (hy : Width A n 41 y) : Travel T D (w x) (w y) := by
  obtain ⟨z,hz,p⟩ := Sweep.connect_live h.good (by omega) hx hy
  rw [← h.same z y hz]
  exact h.travel sel (by decide) (by decide) p

theorem extend (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i) :
    ∃ y, Core T D (w y) ∧ Travel T D (w x) (w y) := by
  obtain ⟨y,hy,path⟩ := Sweep.extend_keep h.good (by omega) hx
  exact ⟨y,h.fit y 41 le_rfl hy,h.travel sel (by decide) (by decide) path⟩

theorem safe (h : ChartWords T D A w hn) (sel : D.Rel = Selection.nextRel T k)
    (hx : ∀ i, live A i → bound A n (if i = A.length then 61 else 41) x i)
    (eq : T.can k Z = w x) : Safe T D Z := by
  obtain ⟨y,hy,path⟩ := h.extend sel hx
  unfold Safe
  rw [eq]
  refine ⟨h.fit _ 61 (by decide) ?_,_,hy,path⟩
  intro i hi
  exact (hx i hi).mono (by split <;> decide)

end ChartWords
end Burnside253.Paths

