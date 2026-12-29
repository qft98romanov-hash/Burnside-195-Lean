-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeepLeft
import Burnside253.ClearKeepRight

/-! Between two guard readings of the output, the letters and both
blockers are identical in the original word. The interval is located
strictly between the corresponding sources. When one of the two sets
of sources is empty, we retain the entire corresponding end of the word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State)
variable {m n k N i j a b c d s w t u B : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}
    {O Z : Config m} {S : Finset ℕ} {p : ℕ → ℕ}

/-- The guards can be different periods. On a side without active sites
no guard is required. -/
theorem Reach.clear_copy (h : Reach T D hn N p O S Z) (rules : Rules T D hn N p)
    (pos : 0 < c) (bound : c+w < Z.w.length)
    (left : ∀ i ∈ S, i ≤ j →
      ∃ a, ClearGate (nextRoots T hn) Z.w a c ∧ (Z.s i).stop ≤ a)
    (right : ∀ i ∈ S, j < i →
      ∃ t, ClearGate (nextRoots T hn) Z.w (c+w) t ∧ t ≤ (Z.s i).start) :
    ∃ s, ClearCopy O Z S j c w s := by
  have early : ∀ i ∈ S, i ≤ j → (Z.s i).stop ≤ c+w := by
    intro i hi ij
    obtain ⟨_,gate,le⟩ := left _ hi ij
    have := gate.bounds.1
    omega
  obtain ⟨Y,hy,yb,pre,kl,kr,last⟩ := h.clear_right rules bound early right
  have keep : ∀ i ∈ S.filter (· ≤ j),
      ∃ a, ClearGate (nextRoots T hn) Y.w a c ∧ (Y.s i).stop ≤ a := by
    intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    obtain ⟨a,gate,lt⟩ := left i mem le
    exact ⟨a,gate.copy pre (by omega) yb,by rwa [kl i mem le]⟩
  obtain ⟨s,sp,sb,align,before,post,nil⟩ := hy.clear_left rules pos (by omega) keep
  have suffix := Reach.clear_drop Y.w O.w pos sp (by omega) sb align post
  have first (front : ∀ i ∈ S, j < i) : O = Y ∧ s = c := by
    apply nil
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hi => (front i hi.1).not_ge hi.2
  refine ⟨s,pos,sp,bound,by omega,?_,?_,?_,fun e => (first e).2,?_,?_,?_⟩
  · intro u hu
    have e := congrArg (fun W => W[u]?) suffix
    simp only [List.getElem?_drop] at e
    exact (pre _ (by omega)).trans e
  · intro i hi ij
    exact before i (Finset.mem_filter.mpr ⟨hi,ij⟩)
  · intro i hi ji
    have late := kr i hi ji
    have eq := hy.clear_site rules h.clear_old (h.on _ hi)
      (fun _ mem => (Finset.mem_filter.mp mem).2.trans_lt ji) post (by omega) (by omega)
    have e := congrArg Span.stop eq
    have by' := (hy.valid.bar _ (h.on _ hi)).bound
    have bo := (h.clear_old.bar _ (h.on _ hi)).bound
    rw [Span.end_refl bo,Span.end_refl by'] at e
    unfold Span.stop at bo by'
    omega
  · intro back
    rwa [←last back]
  · intro front
    rw [(first front).1,(first front).2]
    apply List.ext_getElem?
    intro i
    by_cases small : i < c+w+1
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,pre i small]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  · intro back
    rwa [←last back]

namespace Cube
variable (g : Cube T D hn N p O) {x : State}

/-- The first and last free bars need not be translates of one another.
Only their ends facing the active sites are used. -/
theorem clear_bars {I J : Span} {e : ℕ}
    (fst : Bar (nextRoots T hn) (g.v x).w d I)
    (lst : Bar (nextRoots T hn) (g.v x).w e J)
    (big : 31*d ≤ I.width) (big' : 31*e ≤ J.width)
    (space : I.start+21*d ≤ J.stop-21*e)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start < I.start)
    (right : ∀ i ∈ active N x, j < i → J.start < ((g.v x).s i).start) :
    ∃ s, ClearCopy O (g.v x) (active N x) j (I.start+21*d)
      (J.stop-21*e-(I.start+21*d)) s := by
  have pd := fst.pos
  have pe := lst.pos
  have lim := lst.bound
  have eq : I.start+21*d+(J.stop-21*e-(I.start+21*d)) = J.stop-21*e :=
    Nat.add_sub_of_le space
  apply (g.reach x).clear_copy g.rules (by omega) (by omega)
  · intro i hi ij
    have lt := left _ hi ij
    have bar := (g.valid x).bar i (mem_active.mp hi).1
    have en := bar.order fst lt
    refine ⟨I.start+11*d,?_,?_⟩
    · rw [show I.start+21*d=I.start+11*d+10*d by omega]
      exact ClearGate.part fst (by omega) (by unfold Span.stop; omega)
    obtain ⟨_,l,cl,_,run⟩ := bar
    obtain ⟨_,r,cr,per,rd⟩ := fst
    have := (run.ordered_overlap rd cl cr lt en).2.1
    omega
  · intro i hi ji
    have lt := right _ hi ji
    have bar := (g.valid x).bar i (mem_active.mp hi).1
    have en := lst.order bar lt
    rw [eq]
    refine ⟨J.stop-21*e+10*e,ClearGate.part lst (by unfold Span.stop;omega) (by omega),?_⟩
    obtain ⟨_,l,cl,per,run⟩ := lst
    obtain ⟨_,r,cr,_,rd⟩ := bar
    have := (run.ordered_overlap rd cl cr lt en).1
    omega

/-- Two translates in the same active gap retain the full central
slice as well as its two adjacent letters. -/
theorem clear_keep (fst : Bar (nextRoots T hn) (g.v x).w d ⟨a,B⟩)
    (lst : Bar (nextRoots T hn) (g.v x).w d ⟨b,B⟩)
    (big : 31*d ≤ B) (space : a+21*d ≤ b+B-21*d)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).start < a)
    (right : ∀ i ∈ active N x, j < i → b < ((g.v x).s i).start) :
    ∃ s, ClearCopy O (g.v x) (active N x) j (a+21*d) (b+B-21*d-(a+21*d)) s :=
  g.clear_bars fst lst big big space left right

end Cube
end Burnside253.Paths.Track
