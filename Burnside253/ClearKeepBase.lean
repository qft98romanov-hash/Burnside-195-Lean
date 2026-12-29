-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube

/-! A segment of the output retained in the original word with its two
adjacent letters. Positions are expressed relative to the original ends
of the active sources, including the two open-ended gaps. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m : ℕ}

structure ClearCopy (O Z : Config m) (S : Finset ℕ) (j c w s : ℕ) : Prop where
  pos : 0 < c
  oldPos : 0 < s
  bound : c+w < Z.w.length
  oldBound : s+w < O.w.length
  letter : ∀ u, u ≤ w+1 → Z.w[c-1+u]? = O.w[s-1+u]?
  left : ∀ i ∈ S, i ≤ j → (O.s i).stop < s
  right : ∀ i ∈ S, j < i → s+w < (O.s i).start
  first : (∀ i ∈ S, j < i) → s = c
  last : (∀ i ∈ S, i ≤ j) → O.w.length-s = Z.w.length-c
  prefix_same : (∀ i ∈ S, j < i) → Z.w.take (c+w+1) = O.w.take (s+w+1)
  suffix_same : (∀ i ∈ S, i ≤ j) → Z.w.drop (c-1) = O.w.drop (s-1)

theorem transport_bar {F : Roots (Fin m × Bool)} {X Y : Wd m}
    {p l : ℕ} {I : Span} (h : Bar F X p I) (pre : SamePrefix X Y l)
    (strict : I.stop < l) (bd : l ≤ Y.length) : Bar F Y p I := by
  have into : l ≤ X.length := by
    by_contra! bad
    have e := pre _ bad
    rw [List.getElem?_eq_none le_rfl,List.getElem?_eq_getElem (bad.trans_le bd)] at e
    contradiction
  obtain ⟨⟨big,cl⟩,x,cx,px,r⟩ := h
  have guard : Closed F Y I.start I.stop := by
    intro z a b cz q left right
    have back : SamePrefix Y X l := fun j hj => (pre _ hj).symm
    have endp := r.bound
    have ord := r.order
    have eq := cl cz ((q.restrict (a:=a) (b:=min b (I.stop+1))
      le_rfl (by omega) (by omega)).copy back (by omega) (by omega)) left (by omega)
    omega
  exact ⟨⟨big,guard⟩,x,cx,px,r.copy pre strict bd⟩

namespace ClearCopy
variable {O Z : Config m} {S : Finset ℕ} {j c w s a B d : ℕ}
    {F : Roots (Fin m × Bool)}

theorem at_pos (h : ClearCopy O Z S j c w s) (u : ℕ) (hu : u ≤ w) :
    Z.w[c+u]? = O.w[s+u]? := by
  have cp := h.pos
  have sp := h.oldPos
  have e := h.letter (u+1) (by omega)
  rwa [show c-1+(u+1)=c+u by omega,show s-1+(u+1)=s+u by omega] at e

/-- Either endpoint may coincide with the boundary of the kept interval.
The outside letters ensure maximality even at equality. -/
theorem bar (h : ClearCopy O Z S j c w s) (hit : Bar F Z.w d ⟨a,B⟩)
    (lo : c ≤ a) (hi : a+B ≤ c+w) :
    Bar F O.w d ⟨s+(a-c),B⟩ := by
  obtain ⟨big,x,cx,per,run⟩ := hit
  change Run Z.w x a (a+B) at run
  obtain ⟨y,cy,py,align⟩ := F.translate cx (c-1) (s-1)
  have cp := h.pos
  have sp := h.oldPos
  have sb := h.oldBound
  have cl : Closed F O.w (s+(a-c)) (s+(a-c)+B) := by
    intro v l r cv read left right
    obtain ⟨u,cu,_,f⟩ := F.translate cv (s-1) (c-1)
    let b := if l < s+(a-c) then a-1 else a
    let t := if s+(a-c)+B < r then a+B+1 else a+B
    have hb : c-1 ≤ b ∧ b ≤ a ∧ l ≤ s-1+(b-(c-1)) := by unfold b;split <;> omega
    have ht : a+B ≤ t ∧ t ≤ c+w+1 ∧ s-1+(t-(c-1)) ≤ r := by unfold t;split <;> omega
    have z : Reads Z.w u b t := by
      have := h.bound
      refine ⟨by omega,by omega,?_⟩
      intro i lo' hi'
      let k := i-(c-1)
      have e := h.letter k (by unfold k;omega)
      have ik : c-1+k = i := by unfold k;omega
      rw [←ik, e,read.at_pos _ (by unfold k;omega) (by unfold k;omega),f]
    have eq := big.2 cu z hb.2.1 ht.1
    change b = a ∧ a+B=t at eq
    unfold b t at eq
    split_ifs at eq <;> omega
  refine ⟨⟨big.1,cl⟩,y,cy,py.trans per,?_⟩
  change Run O.w y (s+(a-c)) (s+(a-c)+B)
  refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
  · intro i li ri
    let u := i-(s-1)
    have iu : s-1+u = i := by unfold u;omega
    have e := h.letter u (by omega)
    rw [iu] at e
    rw [← e,run.at_pos _ (by omega) (by omega),← iu,align]
  · intro i li
    have e := h.letter (a-c) (by omega)
    have f := align (a-c)
    rw [show s-1+(a-c)=i by omega] at e f
    rw [← e,f]
    exact run.left _ (by omega)
  · have e := h.letter (a-c+B+1) (by omega)
    have f := align (a-c+B+1)
    rw [show s-1+(a-c+B+1)=s+(a-c)+B by omega,
      show c-1+(a-c+B+1)=a+B by omega] at e f
    rw [← e,f]
    exact run.right

end ClearCopy
end Burnside253.Paths.Track
