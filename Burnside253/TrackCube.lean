-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackReach

/-! Realizations for every Boolean state. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State)
variable {O : Config m} {x y : State}

def active (N : ℕ) (x : State) := (Finset.range (N+1)).filter (fun i => 0 < i ∧ x i)

@[simp] theorem mem_active : i ∈ active N x ↔ On N i ∧ x i = true := by
  simp only [active,Finset.mem_filter,Finset.mem_range,On]
  grind

theorem active_zero : active N zero = ∅ := by
  ext; simp [zero]

theorem active_plus (hi : On N i) (_hx : x i = false) :
    active N (Function.update x i true) = insert i (active N x) := by
  ext j
  by_cases e : j = i
  · subst j; simp [hi]
  · simp [e]

theorem active_minus (x : State) (N i : ℕ) :
    active N (Function.update x i false) = (active N x).erase i := by
  ext j
  by_cases e : j = i
  · subst j;simp
  · simp [e]

structure Cube (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) where
  rules : Rules T D hn N p
  v : State → Config m
  reach : ∀ x, Reach T D hn N p O (active N x) (v x)

namespace Cube
variable (g : Cube T D hn N p O)

noncomputable def make (R : Rules T D hn N p) (h : Valid T hn N p ∅ O) :
    Cube T D hn N p O :=
  let ex := fun (x : State) => R.reach (s:=active N x) h (fun _ e => (mem_active.mp e).1)
  ⟨R,fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

theorem valid (x : State) : Valid T hn N p (active N x) (g.v x) := (g.reach x).valid

theorem start : g.v zero = O := by
  have h := g.reach zero
  rw [active_zero] at h
  have init {s : Finset ℕ} {A} (h : Reach T D hn N p O s A) : Valid T hn N p ∅ O := by
    induction h with
    | base b => exact b
    | turn _ _ _ _ _ ih => exact ih
  exact h.unique g.rules (.base (init h))

theorem agree (hx : ∀ i, On N i → x i = y i) : g.v x = g.v y := by
  have eq : active N x = active N y := by
    ext i
    simp only [mem_active]
    by_cases hi : On N i
    · rw [hx _ hi]
    · simp [hi]
  have h := g.reach x
  rw [eq] at h
  exact h.unique g.rules (g.reach _)

theorem next (hi : On N i) (hx : x i = false) :
    Step T D hn N p i (g.v x) (g.v (Function.update x i true)) := by
  have ni : i ∉ active N x := by simp [hx]
  obtain ⟨B,vb,e⟩ := g.rules.advance (g.valid x) hi ni
  have h := g.reach (Function.update x i true)
  rw [active_plus hi hx] at h
  have eq := h.unique g.rules (.turn (g.reach x) hi ni vb e)
  rw [eq];exact e

theorem pair (hi : On N i) (x : State) :
    Step T D hn N p i (g.v (Function.update x i false)) (g.v (Function.update x i true)) := by
  simpa only [Function.update_idem] using
    g.next (x:=Function.update x i false) hi (Function.update_self ..)

def w (x : State) (i : ℕ) : ℕ := ((g.v x).s i).width

theorem far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.w (Function.update x j false) i = g.w (Function.update x j true) i := by
  have e := g.pair hj x
  unfold w
  rcases away with lt|gt
  · have h := e.right i hi (by omega)
    have a := Front.loss h
    have b := Front.gain h
    simp only [cost,ite_eq_right (show j+1 ≠ i by omega),Span.width_reflect] at a b
    omega
  · have h := e.left i hi (by omega)
    have a := h.loss
    have b := h.gain
    simp only [cost,ite_eq_right (show i+1 ≠ j by omega)] at a b
    omega

def patch (i : ℕ) (l b r : Bool) : State :=
  fun j => if j = i then b else if j = i-1 then l else if j = i+1 then r else false

theorem reduce (hi : On N i) (x : State) :
    g.w x i = g.w (patch i (x (i-1)) (x i) (x (i+1))) i := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,reduce hi (Function.update x j false)]
    rw [Function.update_of_ne (show i-1 ≠ j by omega),Function.update_of_ne (show i ≠ j by omega),
      Function.update_of_ne (show i+1 ≠ j by omega)]
  · have same : g.v x = g.v (patch i (x (i-1)) (x i) (x (i+1))) := by
      apply g.agree
      intro j hj
      simp only [patch]
      split_ifs with e f d
      · rw [e]
      · rw [f]
      · rw [d]
      by_contra! bad
      have y : x j = true := by cases k : x j <;> simp_all
      exact h ⟨j,mem_active.mpr ⟨hj,y⟩,by omega⟩
    exact congrArg (fun v => (v.s i).width) same
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube
end Burnside253.Paths.Track
