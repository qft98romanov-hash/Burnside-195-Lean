-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackFrame
import Burnside253.TrackRules

/-! From ordered configurations to a sheet on an actual chain. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State Chain live site entry)
open Cube (patch)
variable {O : Config m} {g : Cube T D hn N p O} {Z : Chain}

structure Records (g : Cube T D hn N p O) (Z : Chain) : Prop where
  length : Z.length = N
  period : ∀ i, live Z i → (entry Z i).p = p i
  reading : ∀ i, live Z i → ∀ l b r,
    (entry Z i).F l b r = (g.w (patch i l b r) i : ℤ)

  tags : ∀ i, live Z i → ∀ l b r,
    (entry Z i).tag l b r = true ↔ g.mark (patch i l b r) i 87
  boost : ∀ i, live Z i → (entry Z i).bonus = decide (n = 195)

namespace Records
variable (h : Records g Z)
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
    rw [h.reading _ hi,h.reading _ hi,Cube.w,Cube.w,g.flatL off]
  · change (entry Z i).F a b false = (entry Z i).F a b true
    rw [h.reading _ hi,h.reading _ hi,Cube.w,Cube.w,g.flatR off]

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

theorem sheet (lb : 229 ≤ n) (hw : Strip T D 84 O.w)
    (initial : Coverage (nextRoots T hn) N ∅ O) :
    Sheet T D Z (fun x => (g.v x).w) (fun x i => ((g.v x).s i).start) lb := by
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

end Records
end Burnside253.Paths.Track
