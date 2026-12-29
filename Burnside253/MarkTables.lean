-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Marks
import Burnside253.Tables

/-! A chain indexed by the actual input marks. Initial lengths and periods
are fixed by geometry. The six variable endpoint positions, and a local
tie rule, are left as parameters. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (Chain Entry SetB entry live site next flat)
open Incoming (Valid solve)
variable {α : Type} {m n k i : ℕ}

/-- The six undetermined coordinates in (algebra:2). The two left
coordinates with left neighbour on are indexed by the mark's own bit.
Likewise for the right neighbour. The right coordinates already include
the displacement by minus n periods in the on state. -/
structure Frame where
  leftSelf : ℤ
  rightSelf : ℤ
  leftNeighbour : Bool → ℤ
  rightNeighbour : Bool → ℤ
  tie : SetB → SetB → Bool
  bonus : Bool := false
  tag : Bool → Bool → Bool → Bool := fun _ _ _ => false

namespace Frame
variable (t : Frame) (u : Mark α)

def left (l s : Bool) : ℤ :=
  if l then t.leftNeighbour s else if s then t.leftSelf else 0

def right (s b : Bool) : ℤ :=
  if b then t.rightNeighbour s else if s then t.rightSelf else (u.width : ℤ)

def F (l s b : Bool) : ℤ :=
  if s then t.left l s - t.right u s b else t.right u s b - t.left l s

def cell : Entry := ⟨u.line.p,t.F u,t.tie,t.tag,t.bonus⟩

@[simp] theorem initial : t.F u false false false = (u.width : ℤ) := by
  simp [F,left,right]

/-- The two single-turn endpoint bounds, in letters. -/
def Own (n : ℕ) : Prop :=
  (∀ l, t.left l true < t.left l false + 10*u.line.p ∧
    t.left l false < t.left l true + 10*u.line.p) ∧
  (∀ b, t.right u true b + (n:ℤ)*u.line.p < t.right u false b + 10*u.line.p ∧
    t.right u false b < t.right u true b + (n:ℤ)*u.line.p + 10*u.line.p)

theorem sum (h : t.Own u n) (l s b : Bool) :
    (n:ℤ)*u.line.p - 20*u.line.p < t.F u l s b + t.F u l (!s) b ∧
    t.F u l s b + t.F u l (!s) b < (n:ℤ)*u.line.p + 20*u.line.p := by
  have := h.1 l
  have := h.2 b
  cases s <;> simp only [F,Bool.not_true,Bool.not_false,↓reduceIte,Bool.false_eq_true] <;> omega

end Frame

/-- One cell per actual mark, in the same order. -/
noncomputable def chain (D : Roots α) (w : List α) (f : Mark α → Frame) : Chain :=
  (all D.family w).map fun u => (f u).cell u

variable {D : Roots α} {w : List α} {f : Mark α → Frame}

@[simp] theorem chain_length :
    (chain D w f).length = (all D.family w).length := List.length_map _

theorem live_iff :
    live (chain D w f) i ↔ 0 < i ∧ i ≤ (all D.family w).length := by
  rw [live,chain_length]

/-- The chain uses one-based indices. The list itself is zero-based. -/
noncomputable def head (hi : live (chain D w f) i) : Mark α :=
  (all D.family w)[i-1]'(by obtain ⟨_,_⟩ := live_iff.mp hi; omega)

theorem head_mem (hi : live (chain D w f) i) : head hi ∈ all D.family w :=
  List.getElem_mem _

theorem head_eq (hi : live (chain D w f) i) :
    entry (chain D w f) i = (f (head hi)).cell (head hi) := by
  rw [entry,dite_eq_left hi]
  unfold chain
  rw [List.getElem_map]
  rfl

theorem head_order {j : ℕ} (hi : live (chain D w f) i) (hj : live (chain D w f) j)
    (lt : i < j) :
    (head hi).start < (head hj).start ∧ (head hi).stop < (head hj).stop := by
  have := (live_iff.mp hi).1
  unfold head
  apply indexed
  omega

theorem head_surj (f : Mark α → Frame) {u : Mark α} (hu : u ∈ all D.family w) :
    ∃ i, ∃ hi : live (chain D w f) i, head hi = u := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hu
  refine ⟨j+1,live_iff.mpr ⟨by omega,by omega⟩,?_⟩
  exact eq

theorem head_site (hi : live (chain D w f) i) :
    (site (chain D w f) i true).p = (head hi).line.p ∧
    (site (chain D w f) i true).F = (f (head hi)).F (head hi) := by
  unfold site
  rw [head_eq hi]
  exact ⟨rfl,rfl⟩

theorem head_base (hi : live (chain D w f) i) :
    (site (chain D w f) i true).F false false false = ((head hi).width : ℤ) := by
  rw [(head_site hi).2,Frame.initial]

theorem head_long (hi : live (chain D w f) i) :
    47*((site (chain D w f) i true).p : ℤ) ≤
      (site (chain D w f) i true).F false false false := by
  rw [head_base hi,(head_site hi).1]
  exact_mod_cast (mem_iff.mp (head_mem hi)).bounds.2.2

/-- The entire input clause of Paths.Models. -/
theorem initial {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hi : live (chain D w f) i) :
    ∃ a ∈ D.set, ∃ U, U <:+: w ∧ FracPower a U ∧
      (site (chain D w f) i true).p = a.length ∧
      (site (chain D w f) i true).F false false false = (U.length : ℤ) := by
  obtain ⟨L,U,R,a,eq,_,_,wid,ha,per,frac,_⟩ := literal eqRoots (head_mem hi)
  rw [← eqRoots] at ha
  exact ⟨a,ha,U,⟨L,R,eq.symm⟩,frac,(head_site hi).1.trans per.symm,
    by rw [head_base hi,wid]⟩

/-- Converse coverage, including the lower threshold of 52. -/
theorem covers_input (f : Mark α → Frame) {a U : List α} (ha : a ∈ D.set)
    (sub : U <:+: w) (frac : FracPower a U) (long : 52*a.length ≤ U.length) :
    ∃ i, live (chain D w f) i ∧ (site (chain D w f) i true).p = a.length ∧
      (U.length : ℤ) ≤ (site (chain D w f) i true).F false false false := by
  obtain ⟨L,R,eq⟩ := sub
  obtain ⟨u,hu,per,_,_,len⟩ := cover ha frac eq.symm long
  obtain ⟨i,hi,rfl⟩ := head_surj f hu
  exact ⟨i,hi,(head_site hi).1.trans per,by rw [head_base hi]; omega⟩

/-- The endpoint data still needed for the geometric realization.
The Edit predicate is the literal before/after condition from WordCosts.
Its identity case permits an absent or unchanged neighbour. -/
structure Moves (D : Roots α) (w : List α) (f : Mark α → Frame) (n : ℕ) : Prop where
  boost : ∀ i, live (chain D w f) i → (entry (chain D w f) i).bonus = true → (n:ℤ) ≤ 195
  own : ∀ u ∈ all D.family w, (f u).Own u n
  switch : ∀ i, live (chain D w f) i → ∀ d l s b b',
    let t := site (chain D w f) i d
    Edit D.family t.p t.q (t.F l s b) (t.F l s b')

theorem Moves.sum (h : Moves D w f n) (hi : live (chain D w f) i)
    (d l s b : Bool) :
    let t := site (chain D w f) i d
    t.H n - 20*t.p < t.F l s b + t.F l (!s) b ∧
    t.F l s b + t.F l (!s) b < t.H n + 20*t.p := by
  have own := h.own _ (head_mem hi)
  unfold site
  rw [head_eq hi]
  cases d
  · exact Frame.sum _ _ own b s l
  · exact Frame.sum _ _ own l s b

/-- In the chain, a missing neighbour has period zero. No actual line
has this period, so an Edit certificate necessarily means equality. -/
theorem Moves.valid (h : Moves D w f n) : Valid (chain D w f) n := by
  refine ⟨⟨?_,?_,h.boost⟩⟩
  · intro i hi d
    apply Geometry.of_edits (S := D.family) (pLeft := (site (chain D w f) i (!d)).q)
    · unfold site
      rw [head_eq hi]
      exact (head hi).line.pos
    · exact h.sum hi d
    · intro l l' s b
      cases d
      · exact h.switch _ hi true b s l l'
      · exact h.switch _ hi false b s l l'
    · exact h.switch _ hi d
  · intro i hi d missing l s
    have zero : (site (chain D w f) i d).q = 0 := by
      change (entry (chain D w f) (next i d)).p = 0
      rw [entry,dite_eq_right missing]
      rfl
    rcases h.switch _ hi d l s false true with same | ⟨_,_,_,y,_,_,_,_,_,_,_,_,_,_,py,_⟩
    · exact same
    · have := y.pos
      omega

/-- Long *maximal* output marks must be images with the correct
period and the length in the chosen table cell. No assumption about
arbitrary output substrings is needed. -/
def Carries (D : Roots α) (B : List α) (A : Chain) (x : Descending.State) : Prop :=
  ∀ v ∈ all D.family B, 95*v.line.p < v.width →
    ∃ i, live A i ∧ (site A i true).p = v.line.p ∧
      (v.width : ℤ) = (site A i true).F (x (i-1)) (x i) (x (i+1))

theorem carries_zero (D : Roots α) (w : List α) (f : Mark α → Frame) :
    Carries D w (chain D w f) (fun _ => false) := by
  intro v hv _
  obtain ⟨i,hi,rfl⟩ := head_surj f hv
  exact ⟨i,hi,(head_site hi).1,(head_base hi).symm⟩

theorem Carries.cover {B a U : List α} {A : Chain} {x : Descending.State}
    (h : Carries D B A x) (ha : a ∈ D.set) (sub : U <:+: B)
    (frac : FracPower a U) (long : 95*a.length < U.length) :
    ∃ i, live A i ∧ (site A i true).p = a.length ∧
      (U.length : ℤ) ≤ (site A i true).F (x (i-1)) (x i) (x (i+1)) := by
  obtain ⟨L,R,eq⟩ := sub
  obtain ⟨v,hv,per,_,_,len⟩ := Marks.cover ha frac eq.symm (by omega)
  obtain ⟨i,hi,pi,e⟩ := h _ hv (by omega)
  exact ⟨i,hi,pi.trans per,by omega⟩

section Models
variable {E : Roots (Fin m × Bool)} {A B : Wd m} {g : Mark (Fin m × Bool) → Frame}

theorem models {C : RankCtx (Fin m × Bool)} (eqRoots : E.set = C.Root)
    (moves : Moves E A g n) (images : Carries E B (chain E A g) (solve (chain E A g) n))
    (stays : (∀ i, solve (chain E A g) n i = false) → B = A) :
    Models E.set n A B := by
  refine ⟨chain E A g,moves.valid,fun _ hi => initial eqRoots hi,?_,stays⟩
  intro a ha U sub frac long
  exact images.cover ha sub frac long

/-- The unmarked case is resolved without any coordinate or image data. -/
theorem models_empty (n : ℕ) (nil : all E.family A = []) : Models E.set n A A := by
  have vac : ∀ i, ¬ live [] i := by intro i; simp [live]; omega
  refine ⟨[],⟨⟨fun i hi => (vac i hi).elim,fun i hi => (vac i hi).elim,fun i hi => (vac i hi).elim⟩⟩,
    fun i hi => (vac i hi).elim,?_,fun _ => rfl⟩
  intro a ha U sub frac long
  have := empty_imp nil _ ha _ sub frac
  omega

variable (T : TowerFull m n 10 0 (k : ℕ∞)) (Z : RankData m) (hn : 1 ≤ n)
  (sel : Z.Rel = Selection.nextRel T k)

include sel in
theorem selected_initial (hi : live (chain (nextRoots T hn) A g) i) :
    ∃ a ∈ roots Z n, ∃ U, U <:+: A ∧ FracPower a U ∧
      (site (chain (nextRoots T hn) A g) i true).p = a.length ∧
      (site (chain (nextRoots T hn) A g) i true).F false false false = (U.length : ℤ) := by
  rw [← nextRoots_eq T Z hn sel]
  exact initial (nextRoots_ctx T Z hn sel) hi

include sel in
theorem selected_models (moves : Moves (nextRoots T hn) A g n)
    (images : Carries (nextRoots T hn) B (chain (nextRoots T hn) A g)
      (solve (chain (nextRoots T hn) A g) n))
    (stays : (∀ i, solve (chain (nextRoots T hn) A g) n i = false) → B = A) :
    Models (roots Z n) n A B := by
  rw [← nextRoots_eq T Z hn sel]
  exact models (nextRoots_ctx T Z hn sel) moves images stays

end Models
end Burnside253.Marks
