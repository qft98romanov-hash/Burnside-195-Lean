-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerCover
import Burnside253.TrackFrame

/-! Every Boolean state of the chain is realized, independently of the
order of the turns. The unturned readings keep more than 31 periods
of complementary space. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
section vertices
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
open Descending (State)
variable {O : Config m} {x y : State}

structure Cube227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) where
  rules : Rules227 T D hn N p
  v : State → Config m
  reach : ∀ x, Reach227 T D hn N p O (active N x) (v x)

namespace Cube227
variable (g : Cube227 T D hn N p O)

noncomputable def make (R : Rules227 T D hn N p) (h : Valid227 T hn N p ∅ O) :
    Cube227 T D hn N p O :=
  let ex := fun (x : State) => R.reach (s:=active N x) h (fun _ e => (mem_active.mp e).1)
  ⟨R,fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

theorem valid (x : State) : Valid227 T hn N p (active N x) (g.v x) := (g.reach x).valid

theorem start : g.v zero = O := by
  have h := g.reach zero
  rw [active_zero] at h
  have init {s : Finset ℕ} {A} (h : Reach227 T D hn N p O s A) : Valid227 T hn N p ∅ O := by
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

open Cube (patch updL updR base_patch)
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


open Descending (SetB)
theorem flatL (off : ¬On N (i-1)) (b r : Bool) :
    g.v (patch i false b r) = g.v (patch i true b r) := by
  apply g.agree;intro j hj
  have ne : j ≠ i-1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem flatR (off : ¬On N (i+1)) (l b : Bool) :
    g.v (patch i l b false) = g.v (patch i l b true) := by
  apply g.agree;intro j hj
  have ne : j ≠ i+1 := by rintro rfl;contradiction
  simp [patch,ne]

theorem additive (hi : On N i) (b : Bool) :
    g.w (patch i true b true) i + g.w (patch i false b false) i =
    g.w (patch i true b false) i + g.w (patch i false b true) i := by
  by_cases hl : On N (i-1)
  swap
  · unfold w;rw [g.flatL hl b true,g.flatL hl b false,add_comm]
  by_cases hr : On N (i+1)
  swap
  · unfold w;rw [g.flatR hr true b,g.flatR hr false b]
  have pos := hi.1
  have left (r : Bool) : patch i false b r (i-1) = false := by simp [patch,show i-1 ≠ i by omega]
  have right (l : Bool) : patch i l b false (i+1) = false := by simp [patch,show i+1 ≠ i-1 by omega]
  have l (r : Bool) := g.next hl (left r)
  have r (l : Bool) := g.next hr (right l)
  simp only [updL hi] at l
  simp only [updR] at r
  have f := active_plus hl (left false)
  have e (u : Bool) := active_plus hr (right u)
  simp only [updL hi] at f
  simp only [updR] at e
  have vb := g.valid (patch i true b false)
  have vc := g.valid (patch i false b true)
  have ve := g.valid (patch i true b true)
  rw [f] at vb
  rw [e] at vc
  rw [e,f] at ve
  exact g.rules.cross (g.valid _) vb vc ve (l false) (r false) (r true) (l true)
    hl hr (by simp [left]) (by simp [right]) hi (by omega) (by omega)

def mark (x : State) (i j : ℕ) : Prop :=
  Marked (nextRoots T hn) (g.v x).w (p i) ((g.v x).s i) j

open Classical in
noncomputable def entryFrame (i : ℕ) (tie : SetB → SetB → Bool) : Marks.Frame where
  leftSelf := 0
  rightSelf := -(g.w (patch i false true false) i : ℤ)
  leftNeighbour b := if b then
    (g.w (patch i true b false) i : ℤ) - g.w (patch i false b false) i
    else (g.w (patch i false b false) i : ℤ) - g.w (patch i true b false) i
  rightNeighbour b := if b then -(g.w (patch i false b true) i : ℤ)
    else (g.w (patch i false b true) i : ℤ)
  tie := tie
  bonus := decide (n = 195)
  tag l b r := decide (g.mark (patch i l b r) i 87)

theorem frame_width (hi : On N i) (a : Square.Label m) (size : a.width = (O.s i).width)
    (tie : SetB → SetB → Bool) (l b r : Bool) :
    (g.entryFrame i tie).F a l b r = (g.w (patch i l b r) i : ℤ) := by
  have base : g.w (patch i false false false) i = a.width := by
    rw [base_patch,w,g.start,size]
  have u := g.additive hi false
  have v := g.additive hi true
  cases l <;> cases b <;> cases r <;>
    simp only [entryFrame,Marks.Frame.F,Marks.Frame.left,Marks.Frame.right,
      Bool.false_eq_true,↓reduceIte] <;> omega


theorem turn_room (x : State) (hi : On N i) (hx : x i = false) :
    g.w x i + 31*p i < n*p i :=
  (g.valid x).reserve.turn_room (g.valid x).toOrdered hi (by simp [hx])

theorem covered (ix : Index (nextRoots T hn) N p O) (x : State) :
    Coverage (nextRoots T hn) N (active N x) (g.v x) :=
  (g.reach x).coverage g.rules.selected ix.coverage

include g in
theorem unique (s : Finset ℕ) (on : ∀ i ∈ s, On N i) :
    ∃! A, Reach227 T D hn N p O s A := by
  have init := g.valid zero
  rw [active_zero,g.start] at init
  obtain ⟨A,h⟩ := g.rules.reach init on
  exact ⟨A,h,fun _ other => other.unique g.rules h⟩

end Cube227
end vertices

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

/-- For example, offset 81 suffices at exponent 225 for the entire
cube, including commutation and the control of untracked readings. -/
theorem geometric_band {W : Wd m} {q : ℕ} (bound : q+144 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D q W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧
      Index (nextRoots T (by omega)) N p O ∧ Nonempty (Cube227 T D (by omega) N p O) := by
  obtain ⟨N,p,O,e,v,_,ix⟩ := initial_band bound sel hx
  exact ⟨N,p,O,e,ix,⟨Cube227.make (rules227 sel) v⟩⟩

theorem geometric227 {W : Wd m} (bound : 227 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 83 W) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m), O.w = W ∧
      Index (nextRoots T (by omega)) N p O ∧ Nonempty (Cube227 T D (by omega) N p O) :=
  geometric_band (q:=83) bound sel hx

end Burnside253.Paths.Track
