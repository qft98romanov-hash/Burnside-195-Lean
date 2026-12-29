-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackSheet
import Burnside253.TrackInitial

/-! A realization for every word in the required strip. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
open Descending (State live entry SetB)
open Marks (chain Frame)
variable {O : Config m} {W : Wd m}

abbrev Priorities := ℕ → SetB → SetB → Bool

theorem Cube.frames {hn : 1 ≤ n} (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (ties : Priorities) :
    ∃ A : Descending.Chain, Records g A ∧
      ∀ i, live A i → (entry A i).tie = ties i := by
  classical
  let value : ℕ → Descending.Entry := fun i =>
    ⟨p i,fun l b r => (g.w (Cube.patch i l b r) i : ℤ),ties i,
      fun l b r => decide (g.mark (Cube.patch i l b r) i 87),decide (n=195)⟩
  let A : Descending.Chain := List.ofFn (fun k : Fin N => value (k.val+1))
  have len : A.length = N := by simp [A]
  have atI (i) (hi : live A i) : entry A i = value i := by
    rw [entry,dite_eq_left hi]
    simp only [A,List.getElem_ofFn,Nat.sub_add_cancel hi.1]
  refine ⟨A,⟨len,?_,?_,?_,?_⟩,?_⟩
  · intro i hi; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi]
  · intro i hi l b r; rw [atI i hi];exact decide_eq_true_iff
  · intro i hi; rw [atI i hi]
  · intro i hi; rw [atI i hi]

structure FamilyAt (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (lb : 229 ≤ n) (W : Wd m) (ties : Priorities) where
  frame : Descending.Chain
  w : State → Wd m
  start : State → ℕ → ℕ
  sheet : Sheet T D frame w start lb
  base : W = w zero
  priority : ∀ i, live frame i →
    (entry frame i).tie = ties i

theorem build_all (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : Nonempty (FamilyAt T D lb W ties) := by
  obtain ⟨N,p,O,rfl,valid,cover,ix⟩ := initial lb sel hx
  let g := Cube.make (rules sel) valid
  obtain ⟨f,records,pri⟩ := g.frames ix ties
  exact ⟨⟨f,fun x => (g.v x).w,fun x i => ((g.v x).s i).start, records.sheet lb (widen hx (by decide)) cover,by rw [g.start],pri⟩⟩

noncomputable def family (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : FamilyAt T D lb W ties :=
  Classical.choice (build_all lb sel hx ties)

namespace FamilyAt
variable {lb : 229 ≤ n} {ties : Priorities} (g : FamilyAt T D lb W ties)

noncomputable def answer : Wd m :=
  g.w (Incoming.solve g.frame n)

theorem orbit : Orbit T D lb W g.answer :=
  ⟨_,_,_,g.sheet,g.base,rfl⟩

theorem output : Strip T D 44 g.answer :=
  ⟨g.sheet.can _,g.sheet.models.output (by omega)⟩

theorem path : Connected T D (n-40) W g.answer := by
  conv => lhs;rw [g.base]
  exact g.sheet.trajectory

theorem invariant :
    (setData T D).toTower.cls (k+1) g.answer = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ g.answer ≠ []) :=
  Paths.invariant g.sheet.selected (by omega) g.path

theorem models : Models (roots D n) n W g.answer := by
  conv => arg 3;rw [g.base]
  exact g.sheet.models

theorem small (fit : Fits (roots D n) (n-44) W) : g.answer = W :=
  g.models.small (by omega) fit

end FamilyAt

theorem all_output (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ B, Orbit T D lb W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B ∧
      (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ B ≠ []) := by
  let g := family lb sel hx (fun _ _ _ => false)
  exact ⟨_,g.orbit,g.output,g.path,g.invariant⟩

end Burnside253.Paths.Track
