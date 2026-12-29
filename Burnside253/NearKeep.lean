-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CubeFirst

/-! A tenth power entirely before the first switched site protects
at least its first letter, including after all later switches. -/
namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {P Q b : Wd m} {p : ℕ → ℕ} {O : Config m}

theorem near_protect (g : Cube T D hn N p O) {x : Descending.State}
    (hi : On N i) (bit : x i = true) (before : ∀ j, On N j → j < i → x j = false)
    (eq : O.w = P++ten b++Q) (hb : Selection.Root T k b)
    (le : (P++ten b).length ≤ (O.s i).start) :
    ∃ W, W <+: O.w ∧ W <+: (g.v x).w ∧ P.length < W.length := by
  let y := Function.update x i false
  have past : ∀ j ∈ active N y, i < j := by
    intro j hj
    obtain ⟨on,t⟩ := mem_active.mp hj
    rcases lt_trichotomy j i with lt|rfl|gt
    · rw [show y j = x j from Function.update_of_ne lt.ne _ _,before j on lt] at t
      contradiction
    · simp [y] at t
    · exact gt
  obtain ⟨st,_,pre⟩ := g.first32 hi y past
  have side := (g.pair hi x).side
  rw [← bit,Function.update_eq_self] at side

  change Square.Side T D (p i) (g.v y).w (g.v x).w ((g.v y).s i) ((g.v x).s i) at side
  obtain ⟨L,U,R,a,S,X,G,Y,w,f,_,old,out,start,_⟩ := side
  obtain ⟨_,_,l,_,_,_,ch,_⟩ := w.left_change g.rules.selected f
  rw [old] at pre
  have copy : SamePrefix O.w (L++U++R) (O.s i).start := by
    intro j hj
    have small : j < (O.s i).start+27*p i := by omega
    rw [← List.getElem?_take_of_lt small,← pre,List.getElem?_take_of_lt small]
  rw [List.length_append,ten,length_flatten_replicate] at le
  have safe : P.length < l := by
    by_contra! cut
    obtain ⟨u,read⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
    have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
    apply ch.oldSide _ cur P.length P.length cut (by change P.length+10*b.length ≤ L.length;omega)
    intro j hj
    change j < 10*b.length at hj
    rw [← copy _ (by omega),eq]
    exact read.at_pos _ (by omega) (by rw [ten,length_flatten_replicate];omega)
  have pos := hb.prim.length_pos
  have shared : O.w.take (P.length+1) = (g.v x).w.take (P.length+1) := by
    rw [out]
    apply List.ext_getElem?
    intro j
    by_cases hj : j < P.length+1
    · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj,
        copy _ (by omega),ch.same _ (by omega)]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  refine ⟨O.w.take (P.length+1),List.take_prefix _ _,by rw [shared];exact List.take_prefix _ _,?_⟩
  rw [List.length_take,eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  omega

end Burnside253.Paths.Track.Cube
