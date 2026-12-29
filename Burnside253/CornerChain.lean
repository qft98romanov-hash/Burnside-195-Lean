-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerCube
import Burnside253.CornerOrbit
import Burnside253.TrackAll

/-! The realized chain excludes the numerical obstruction of Room227
for every live site, every direction and every pair of neighbour bits. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}
section records
variable {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube227 T D hn N p O} {Z : Chain}

structure Records227 (g : Cube227 T D hn N p O) (Z : Chain) : Prop where
  length : Z.length = N
  period : ∀ i, live Z i → (entry Z i).p = p i
  reading : ∀ i, live Z i → ∀ l b r,
    (entry Z i).F l b r = (g.w (patch i l b r) i : ℤ)

  tags : ∀ i, live Z i → ∀ l b r,
    (entry Z i).tag l b r = true ↔ g.mark (patch i l b r) i 87
  boost : ∀ i, live Z i → (entry Z i).bonus = decide (n = 195)

namespace Records227
variable (h : Records227 g Z)
include h

theorem isOn : live Z i ↔ On N i := by unfold live On;rw [h.length]

theorem length_at (hi : live Z i) (x : State) :
    Sweep.len Z x i = (((g.v x).s i).width : ℤ) := by
  unfold Sweep.len
  change (entry Z i).F (x (i-1)) (x i) (x (i+1)) = (g.w x i : ℤ)
  rw [h.reading i hi,← g.reduce (h.isOn.mp hi)]

theorem ends (hi : live Z i) (d : Bool) (off : ¬ live Z (Descending.next i d)) :
    Descending.flat (site Z i d) := by
  intro a b
  rw [h.isOn] at off
  cases d
  · change (entry Z i).F false b a = (entry Z i).F true b a
    rw [h.reading _ hi,h.reading _ hi,Cube227.w,Cube227.w,g.flatL off]
  · change (entry Z i).F a b false = (entry Z i).F a b true
    rw [h.reading _ hi,h.reading _ hi,Cube227.w,Cube227.w,g.flatR off]

theorem edit (hi : live Z i) (d l b : Bool) :
    let t := site Z i d
    Neighbors T D hn t.p t.q (t.F l b false) (t.F l b true) := by
  by_cases hj : live Z (Descending.next i d)
  swap
  · exact .inl (h.ends hi d hj l b)
  have oi := h.isOn.mp hi
  have big := oi.1
  have oj := h.isOn.mp hj
  cases d
  · have e := (g.pair oj (patch i false b l)).near i oi (.inr (show i-1+1=i by omega))
    change On N (i-1) at oj
    simp only [Descending.next,Bool.false_eq_true,↓reduceIte,Cube.updL oi] at e
    simp only [site,Descending.next,Bool.false_eq_true,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e
  · have e := (g.pair oj (patch i l b false)).near i oi (.inl rfl)
    simp only [Descending.next,↓reduceIte,Cube.updR] at e
    simp only [site,Descending.next,↓reduceIte] at hj ⊢
    rw [h.period i hi,h.period _ hj,h.reading i hi,h.reading i hi]
    exact e


theorem strict_room (hi : live Z i) (l r : Bool) :
    (entry Z i).F l false r + 31*(entry Z i).p < (n:ℤ)*(entry Z i).p := by
  rw [h.reading _ hi,h.period _ hi]
  exact_mod_cast g.turn_room (patch i l false r) (h.isOn.mp hi) (by simp [patch])

theorem fits (hi : live Z i) (d : Bool) : Room.Fits (site Z i d) n := by
  intro l r
  have a := h.strict_room hi l r
  have b := h.strict_room hi r l
  cases d <;> simp only [site,Bool.false_eq_true,↓reduceIte] <;> omega

theorem no_corner (eq : n = 227) (hi : live Z i) (d : Bool) :
    site Z i d ≠ Room227.exampleSite := by
  intro bad
  have q := h.fits hi d
  rw [bad,eq] at q
  exact Room227.arithmetic_obstruction.2.2.2.2 q

theorem at_eleven (eq : n = 227) (hi : live Z i) (per : (entry Z i).p = 11)
    (l r : Bool) : (entry Z i).F l false r ≤ 2155 := by
  have a := h.strict_room hi l r
  rw [per,eq] at a
  norm_num at a
  omega

theorem sheet (lb : 227 ≤ n) (hw : Strip T D 83 O.w)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet227 T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
  refine ⟨g.rules.selected,by rw [g.start];exact hw,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have low := (g.valid zero).reserve.low i (h.isOn.mp hi)
    simp only [active_zero,debt,Finset.notMem_empty,↓reduceIte,Nat.add_zero] at low
    rw [h.length_at hi]
    change 47 * ((entry Z i).p:ℤ) ≤ _
    rw [h.period i hi]
    exact_mod_cast low
  · intro x y a
    rw [g.agree (x:=x) (y:=y) (fun i hi => a i (h.isOn.mpr hi))]
  · intro x i hi
    obtain ⟨L,U,R,a,S,X,G,Y,t,c,e,a₁,a₂,s₁,s₂,w₁,w₂⟩ := (g.pair (h.isOn.mp hi) x).side
    exact ⟨L,U,R,a,S,X,G,Y,t,c,(h.period i hi).trans e,a₁,a₂,s₁,s₂,
      (h.length_at hi _).trans (congrArg Nat.cast w₁),
      (h.length_at hi _).trans (congrArg Nat.cast w₂)⟩
  · intro i hi d l b r r'
    cases r <;> cases r'
    · exact Or.inl rfl
    · exact h.edit hi d l b
    · exact (h.edit hi d l b).symm
    · exact Or.inl rfl
  · intro i hi;rw [h.boost _ hi];simp;omega
  · exact fun _ hi => h.ends hi
  · intro x i hi
    by_cases e : i = Z.length
    · rw [e]
    · have fin : live Z Z.length := ⟨hi.1.trans_le hi.2,le_rfl⟩
      exact ((g.valid x).lt _ _ (h.isOn.mp hi) (h.isOn.mp fin) (lt_of_le_of_ne hi.2 e)).le
  · intro x u hu lg
    obtain ⟨i,oi,e,per⟩ := ((g.reach x).coverage g.rules.selected initial).final
      (g.valid x).toOrdered u hu lg
    have hi := h.isOn.mpr oi
    exact ⟨i,hi,by rw [e];rfl,(h.period i hi).trans per,
      by rw [h.length_at hi,e];rfl⟩

end Records227

end records
open Descending (State live entry SetB site)
open Marks (chain Frame)
variable {O : Config m} {W : Wd m}

theorem Cube227.frames {hn : 1 ≤ n} (g : Cube227 T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (ties : Priorities) :
    ∃ A : Descending.Chain, Records227 g A ∧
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

structure FamilyAt227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (lb : 227 ≤ n) (W : Wd m) (ties : Priorities) where
  frame : Descending.Chain
  w : State → Wd m
  start : State → ℕ → ℕ
  sheet : Sheet227 T D frame w start lb
  room : ∀ i, live frame i → ∀ d,
    Room.Fits (site frame i d) n
  base : W = w zero
  priority : ∀ i, live frame i →
    (entry frame i).tie = ties i

theorem build_all227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : Nonempty (FamilyAt227 T D lb W ties) := by
  obtain ⟨N,p,O,rfl,valid,cover,ix⟩ := initial227 lb sel hx
  let g := Cube227.make (rules227 sel) valid
  obtain ⟨f,records,pri⟩ := g.frames ix ties
  exact ⟨⟨f,fun x => (g.v x).w,fun x i => ((g.v x).s i).start, records.sheet lb hx cover,
    fun _ hi => records.fits hi,by rw [g.start],pri⟩⟩

noncomputable def family227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) (ties : Priorities) : FamilyAt227 T D lb W ties :=
  Classical.choice (build_all227 lb sel hx ties)

namespace FamilyAt227
variable {lb : 227 ≤ n} {ties : Priorities} (g : FamilyAt227 T D lb W ties)

noncomputable def answer : Wd m :=
  g.w (Incoming.solve g.frame n)

theorem orbit : Orbit227 T D lb W g.answer :=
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

end FamilyAt227

theorem all_output227 (lb : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ B, Orbit227 T D lb W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B ∧
      (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) W ∧
      (W ≠ [] ↔ B ≠ []) := by
  let g := family227 lb sel hx (fun _ _ _ => false)
  exact ⟨_,g.orbit,g.output,g.path,g.invariant⟩

end Burnside253.Paths.Track
