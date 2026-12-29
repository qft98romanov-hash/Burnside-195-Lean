-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewFirst
import Burnside253.GlueHidden

/-! The first changed mark at a failed prefix test begins before
two copies and ends before four copies of the unresolved period. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Descending (State)
open Square (Bar Span)
variable {m n k N i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {x : State}
    {P L U V F G a b X Z : Wd m} {I : Span}

/-- The two-period obstruction for any current bar, including an
image too short to belong to the complete 52-period index. -/
theorem Square.Bar.stop_in_power {h z : ℕ} (bar : Bar (nextRoots T hn) X d I)
    (ha : Hub.NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X = F++(List.replicate h a).flatten++G)
    (start : I.start ≤ F.length+z) (room : z+2*a.length ≤ h*a.length) :
    I.stop < F.length+z+2*a.length := by
  by_contra! bad
  obtain ⟨_,line,⟨b,hb,r,eq⟩,_,rd⟩ := bar
  let A := (List.replicate h a).flatten
  let W := (A.drop z).take (2*a.length)
  have len : W.length = 2*a.length := by
    unfold W A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a W :=
    ⟨h,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower b W := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hb).length_pos (ρ:=r+(F.length+z))
    intro t ht
    rw [len] at ht
    have bound : z+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold W
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,←at_middle F A G bound]
    rw [ex,eq] at rd
    unfold A
    rw [rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (Burnside253.Step.withRoots T) hn rfl] at hb
  exact (Hub.splice_overlap hn rfl ha.1 ha.2.2 old sub hb fa fb).ne len

namespace Hub.TailChart
variable (t : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
    (ex : O.w = T.can k P) (first : FirstTurn N x i) (g : Cube T D hn N p O)
include t ix ex first

/-- No tenth power of a selected root starting after the missed cut
can finish on the new free side of the first turn. -/
theorem first_ten {H R : Wd m} (w : (g.v x).w = H++ten b++R)
    (miss : ¬ReachesLeft (g.v x).w L F) (after : F.length ≤ H.length)
    (hb : Selection.Root T k b) :
    ((g.v x).s i).start < (H++ten b).length := by
  have top := (t.reach ix ex first.1).1
  obtain ⟨hi,bit,before⟩ := first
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
  obtain ⟨A,X,B,c,S,W,Y,Q,ready,corr,_,old,out,st₁,st₂,_⟩ := side
  obtain ⟨_,_,l,e,_,_,ch,_,le,_⟩ := ready.left_change_plus g.rules.selected corr
  have cut := ch.oldCut
  have small : l ≤ F.length := by
    by_contra! lost
    have len : l ≤ (O.s i).start + 27*p i := by omega
    rw [old] at pre
    have safe : (A++X++B).take l = L.take l := by
      have eq := congrArg (List.take l) pre
      rw [List.take_take,List.take_take,Nat.min_eq_left len,ex,t.target,
        List.take_append_of_le_length (show l ≤ L.length by omega)] at eq
      exact eq
    have same : (A++X++B).take l = (g.v x).w.take l := by
      rw [out]
      apply List.ext_getElem?
      intro j
      by_cases hj : j < l
      · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
        exact ch.same _ hj
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
            List.getElem?_eq_none (by rw [List.length_take];omega)]
    apply miss
    refine ⟨L.take l,by rw [←safe,same];exact List.take_prefix ..,List.take_prefix ..,?_⟩
    rw [List.length_take]
    omega
  by_contra! late
  rw [List.length_append,ten,length_flatten_replicate] at late
  obtain ⟨u,read⟩ := (frac_iff hb.prim H (ten b) R).mp ⟨10,List.infix_refl _⟩
  have cur : (nextRoots T hn).family.current (lineOf b hb.prim u) := ⟨b,hb,u,rfl⟩
  apply ch.newSide _ cur H.length H.length (by omega) (by change H.length+10*b.length ≤ e;omega)
  intro j hj
  change j < 10*b.length at hj
  rw [←out,w]
  exact read.at_pos _ (by omega) (by rw [ten,length_flatten_replicate];omega)

theorem first_start (w : (g.v x).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v x).w L F) (ha : NewFree T a) :
    ((g.v x).s i).start < F.length+2*a.length := by
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root hn (g.valid x).can ⟨F,G,w.symm⟩
  obtain ⟨A,B,C,e,pre,len,_⟩ := double_cyclic ha.1.length_pos cy
  have word : (g.v x).w = (F++A)++ten b++(B++ten b++C++(List.replicate 7 a).flatten++G) := by
    rw [w,ten,show 10 = 3+7 by decide,flatten_replicate_add,e]
    simp only [List.append_assoc]
  have short := t.first_ten ix ex first g word miss (by rw [List.length_append];omega) hb
  rw [List.length_append,List.length_append] at short
  rw [List.length_append] at len
  omega

theorem first_stop (w : (g.v x).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v x).w L F) (ha : NewFree T a) :
    ((g.v x).s i).stop < F.length+4*a.length := by
  have st := t.first_start ix ex first g w miss ha
  have b := (g.valid x).bar _ first.1
  have cap := b.stop_in_power (h:=10) (z:=2*a.length) ha (g.valid x).can ⟨F,G,w.symm⟩
    w st.le (by omega)
  omega

end Hub.TailChart
end Burnside253.Paths

