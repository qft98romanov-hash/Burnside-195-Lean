-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SweepWords
import Burnside253.SweepKeep

/-!
# A common representative from three charts

Two families have a shared word. Sweep from this word in its own
chart, and lift the successive long turns to both initial families.
Only the resulting core word is used for guarded travel.
-/
namespace Burnside253.Paths.ChartWords
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Relation
open Descending (Chain State site live)
open Sweep (Width Flip bound len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C : Chain} {u v w : State → Wd m} {hn : 229 ≤ n}
    {x y z z' : State}

/-- Only one inequality is needed for the length of each image. An
image can be shorter than its containing maximal reading. -/
def Reads (D : RankData m) (n : ℕ) (A : Chain) (u : State → Wd m) : Prop :=
  ∀ x i, live A i → ∃ a ∈ roots D n, ∃ U, U <:+: u x ∧ FracPower a U ∧
    (site A i true).p = a.length ∧ len A x i ≤ (U.length : ℤ)

theorem Reads.width (h : Reads D n A u) {q : ℕ} (hx : Strip T D q (u x)) :
    Width A n q x := by
  intro i hi
  obtain ⟨a,ha,U,sub,frac,per,le⟩ := h x i hi
  have b := hx.2 a ha U sub frac
  unfold bound
  rw [per]
  have hc : 2 * (U.length : ℤ) ≤ ((n:ℤ) + (q:ℤ)) * (a.length : ℤ) := by exact_mod_cast b
  omega

theorem Reads.core (h : Reads D n A u) (hx : Core T D (u x)) :
    Width A n 41 x := h.width (q:=41) hx

/-- One-step closure. A shared word stays in the initial family after
one long turn of the auxiliary chart. Only the width used by the
auxiliary sweep occurs here. No path lifting is assumed. -/
def Lift (n : ℕ) (C : Chain) (w u : State → Wd m) : Prop :=
  ∀ x z z', u x = w z → Width C n 86 z → Flip C 190 z z' → ∃ x', u x' = w z'

theorem Lift.walk (h : Lift n C w u) (eq : u x = w z)
    (p : ReflTransGen (Sweep.Edge C 190 (Width C n 86)) z z') :
    ∃ a, u a = w z' := by
  induction p with
  | refl => exact ⟨x,eq⟩
  | tail _ e ih =>
    obtain ⟨a,ha⟩ := ih
    exact h a _ _ ha e.1 e.2.2

/-- A strict long turn. Strictness is useful when coverage of fresh
marks is given only for lengths greater than 95 periods. -/
def LongTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X Y : Wd m) : Prop :=
  ∃ L U R a S : Wd m, X = L++U++R ∧ Selection.Root T k a ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
    95*a.length < U.length ∧ T.can k (L++FreeGroup.invRev S++R) = Y

theorem Lift.of_long
    (src : ∀ z z', Width C n 86 z → Flip C 190 z z' → LongTurn T D (w z) (w z'))
    (dest : ∀ x Y, Strip T D 86 (u x) → LongTurn T D (u x) Y → ∃ x', u x' = Y)
    (h : ChartWords T D C w hn) : Lift n C w u := by
  intro a b c eq hb e
  apply dest a
  · rw [eq]; exact h.fit b 86 (by decide) hb
  · rw [eq]; exact src b c hb e

/-- Source-level common-state lemma. The auxiliary sweep starts at the
shared state of width H+22 and may pass through width H+43. Neither
guarded travel nor invariance of the selector is required there. -/
theorem common (hu : ChartWords T D A u hn) (hv : ChartWords T D B v hn)
    (hw : ChartWords T D C w hn) (sel : D.Rel = Selection.nextRel T k)
    (ru : Reads D n A u) (rv : Reads D n B v)
    (lu : Lift n C w u) (lv : Lift n C w v)
    (hx : Core T D (u x)) (hy : Core T D (v y)) (hz : Width C n 44 z)
    (xu : ∃ a, u a = w z) (yv : ∃ b, v b = w z) : Travel T D (u x) (v y) := by
  obtain ⟨a,ha⟩ := xu
  obtain ⟨b,hb⟩ := yv
  obtain ⟨s,hs,path⟩ := Sweep.core_keep_width hw.good (by omega) (by decide) hz
  obtain ⟨a',ea⟩ := lu.walk ha path
  obtain ⟨b',eb⟩ := lv.walk hb path
  have bound_s : Core T D (w s) := hw.fit s 41 le_rfl hs
  have p := hu.connect sel (ru.core hx) (ru.core (x:=a') (by rwa [ea]))
  have q := hv.connect sel (rv.core hy) (rv.core (x:=b') (by rwa [eb]))
  rw [ea] at p
  rw [eb] at q
  exact .trans _ _ _ p (.symm _ _ q)

end Burnside253.Paths.ChartWords

