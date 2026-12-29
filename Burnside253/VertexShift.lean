-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube
import Burnside253.PairPump

/-! Transport of a marked vertex through turns to its left.  The literal
suffix from the cut to the end survives. Hence the old quotient acts on
the cut by exactly the same left multiplier as on the whole word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Square (Span)
open Descending (State)

variable {m n k N j t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O R S : Config m} {Q c : Wd m}

section Literal
variable {A B C H : Wd m} {I J K : Span} {q d e f w : ℕ}

private theorem take_shorter (eq : A.take d = B.take d) (le : e ≤ d) :
    A.take e = B.take e := by
  have h := congrArg (List.take e) eq
  simpa only [List.take_take,Nat.min_eq_left le] using h

/-- Add the two losses, measuring the retained part from the same end. -/
theorem Front.compose (u : Front q d A B I J) (v : Front q e B C J K) (room : d+e ≤ f) :
    Front q f A C I K := by
  obtain ⟨a,b,c,h,hf⟩ := u
  obtain ⟨x,y,z,g,gf⟩ := v
  refine ⟨a.trans x,by omega,by omega,?_,hf.trans gf⟩
  exact (take_shorter h (by omega)).trans (take_shorter g (by unfold Span.stop;omega))

/-- No assumption on the letters in the block is needed.  The parameter
`w` specifies which position after the cut is required to stay in the span. -/
theorem Back.shift (T : TowerFull m n 10 0 (k : ℕ∞)) (b : Back q d A B I J)
    (ia : I.stop ≤ A.length) (jb : J.stop ≤ B.length)
    (cut : Pair.Cut A H Q) (left : I.start+d ≤ Q.length) (right : Q.length+w ≤ I.stop) :
    ∃ Q', Pair.Cut B H Q' ∧ J.start ≤ Q'.length ∧ Q'.length+w ≤ J.stop ∧
      J.stop-Q'.length = I.stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k B * (T.toTower.cls k A)⁻¹ * T.toTower.cls k Q := by
  obtain ⟨U,word⟩ := cut
  have len := congrArg List.length word
  simp only [List.length_append] at len
  have sub : H++U <:+ A := ⟨Q,by rw [← List.append_assoc,← word]⟩
  have pre := prefix_invRev_of_suffix sub
  have keep := Front.keep b
  rw [Span.end_refl ia] at keep
  have pre' : invRev (H++U) <+: invRev B := by
    apply List.prefix_iff_eq_take.mpr
    exact (List.prefix_iff_eq_take.mp pre).trans (take_shorter keep (by
      rw [FreeGroup.invRev_length,List.length_append];omega))
  obtain ⟨V,hv⟩ := pre'
  have eq := congrArg invRev hv
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev,
    ← List.append_assoc] at eq
  have len' := congrArg List.length eq
  simp only [List.length_append] at len'
  have st : A.length-I.stop = B.length-J.stop := Front.same b
  have loss := Front.loss b
  simp only [Span.width_reflect] at loss
  refine ⟨invRev V,⟨U,eq.symm⟩,?_,by omega,by omega,?_⟩
  · unfold Span.stop at st ia jb right
    omega
  · rw [← eq,word]
    simp only [T.toTower.cls_append]
    group

end Literal

/-- One turn of an earlier mark can only cost the left margin. -/
theorem Step.shift (e : Step T D hn N p j R S)
    (hr : Ordered (nextRoots T hn) N p R) (hs : Ordered (nextRoots T hn) N p S)
    (ht : On N t) (lt : j < t) (cut : Pair.Cut R.w (ten c) Q)
    (left : (R.s t).start+21*p t ≤ Q.length) (right : Q.length+10*p t ≤ (R.s t).stop) :
    ∃ Q', Pair.Cut S.w (ten c) Q' ∧ (S.s t).start ≤ Q'.length ∧
      Q'.length+10*p t ≤ (S.s t).stop ∧ (S.s t).stop-Q'.length = (R.s t).stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k S.w * (T.toTower.cls k R.w)⁻¹ * T.toTower.cls k Q :=
  Back.shift T (e.right t ht lt) (hr.bar t ht).bound (hs.bar t ht).bound cut
    (by unfold cost;split <;> omega) right

namespace Cube
variable (g : Cube T D hn N p O) {x y : State}

/-- An arbitrary set of distinct turns to the left costs at most
21 periods in total. Only the immediate neighbour can spend them. -/
theorem back_left {x y : State} (ht : On N t)
    (mono : ∀ j, On N j → x j = true → y j = true)
    (fixed : ∀ j, On N j → t ≤ j → x j = y j) :
    Back (p t) (if x (t-1) = y (t-1) then 0 else 21*p t)
      (g.v x).w (g.v y).w ((g.v x).s t) ((g.v y).s t) := by
  by_cases h : ∃ j, On N j ∧ x j = false ∧ y j = true
  · obtain ⟨j,hj,low,high⟩ := h
    have lt : j < t := by
      by_contra! bad
      rw [fixed j hj bad,high] at low
      contradiction
    let z := Function.update y j false
    have lo : ∀ i, On N i → x i = true → z i = true := by
      intro i hi e
      have ne : i ≠ j := by intro eq;rw [eq,low] at e;contradiction
      rw [show z i = y i from Function.update_of_ne ne ..]
      exact mono i hi e
    have same : ∀ i, On N i → t ≤ i → x i = z i := by
      intro i hi ge
      rw [show z i = y i from Function.update_of_ne (by omega) ..]
      exact fixed i hi ge
    have last := g.pair hj y
    rw [← high,Function.update_eq_self] at last
    have prev := back_left (x:=x) (y:=z) ht lo same
    apply Front.compose prev (last.right t ht lt)
    by_cases near : j+1 = t
    · simp [cost,near,show t-1=j by omega,z,low,high]
    · simp [cost,near,z,Function.update_of_ne (show t-1 ≠ j by omega)]
  · have eq : g.v x = g.v y := by
      apply g.agree
      intro i hi
      cases a : x i with
      | true => exact (mono i hi a).symm
      | false =>
        cases b : y i with
        | false => rfl
        | true => exact (h ⟨i,hi,a,b⟩).elim
    rw [eq]
    exact ⟨rfl,Nat.le_add_right _ _,Nat.le_add_right _ _,rfl,rfl⟩
termination_by (active N y).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem (mem_active.mpr ⟨hj,high⟩)

/-- Move a retained vertex from a partial state to its completion on
the left. There is no restriction on the order of the left turns. -/
theorem shift (ht : On N t)
    (mono : ∀ j, On N j → x j = true → y j = true)
    (fixed : ∀ j, On N j → t ≤ j → x j = y j)
    (cut : Pair.Cut (g.v x).w (ten c) Q)
    (left : ((g.v x).s t).start+21*p t ≤ Q.length)
    (right : Q.length+10*p t ≤ ((g.v x).s t).stop) :
    ∃ Q', Pair.Cut (g.v y).w (ten c) Q' ∧ ((g.v y).s t).start ≤ Q'.length ∧
      Q'.length+10*p t ≤ ((g.v y).s t).stop ∧
      ((g.v y).s t).stop-Q'.length = ((g.v x).s t).stop-Q.length ∧
      T.toTower.cls k Q' = T.toTower.cls k (g.v y).w *
        (T.toTower.cls k (g.v x).w)⁻¹ * T.toTower.cls k Q :=
  Back.shift T (g.back_left ht mono fixed) ((g.valid x).bar t ht).bound
    ((g.valid y).bar t ht).bound cut (by split <;> omega) right

end Cube
end Burnside253.Paths.Track
