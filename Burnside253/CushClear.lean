-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushPhase
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem edge_weak [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (enough : t+2 ≤ u) (weak : ∀ j, t < j → j < u → ¬ Incoming.StrongPeak C n j) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+2 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+2 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr (ss.on j lo hi)
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  constructor
  · intro late
    by_contra! room
    have peaks := h.cush_high ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 last room
    exact weak (t+1) (by omega) (by have := ss.last.1.2;have := ss.first.1.1;exact (show t+1 < u from by omega))
      (peaks _ (by omega) (by omega)).1
  intro early
  have high : V.length < O.w.length-(O.s i).stop+42*p i := by
    by_contra! room
    have peaks := h.cush_high_right ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
      mr' ss.last.1.reverse before last room
    have on (j) (lj : t ≤ j) (uj : j ≤ u) := ss.on j lj uj
    have pMirror (j) (lj : t ≤ j) (uj : j ≤ u) :
        (entry C' (K+1-j)).p = (entry C j).p := by
      rw [hl'.period _ (hl'.isOn.mpr (on j lj uj).reverse),hl.period _ (valid j lj uj),
        base.period _ (on j lj uj)]
    apply weak (u-1) (by omega) (by omega)
    · let j := u-1
      have lj : t < j := by unfold j;omega
      have uj : j < u := by unfold j;omega
      have mark := on j lj.le uj.le
      have peak : Incoming.StrongPeak C' n (K+1-j) :=
        (peaks _ (by omega) (by omega)).1
      refine ⟨hl.reflect_mean hl' base mark peak.1,?_,?_⟩
      · intro low
        apply peak.2.1
        intro y x
        specialize low x y
        rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at low
        exact low
      intro x y small low
      apply peak.2.2 y x
      · rw [pMirror j lj.le uj.le,hl'.reading _ (hl'.isOn.mpr mark.reverse)]
        rw [hl.reading _ (hl.isOn.mpr mark),l.reflect_width l' base mark] at small
        exact small
      intro e f
      have q := low f e
      have mirror := hl.reflect_mirror hl' (fun _ h => l.reflected_at l' base h)
      rw [mirror.pay_words (hl.isOn.mpr mark),mirror.pay_words (hl.isOn.mpr mark)] at q
      rw [Incoming.pay_flip C' (K+1-j) true,Incoming.pay_flip C' (K+1-j) true]
      exact q
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound high
  omega


theorem all_two [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    (two : r=2) (size : t+15 ≤ u)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (absent : Missing N K (g.v (Incoming.solve A n)) Y b) (safe : t+2 ≤ b ∧ b+2 ≤ u) : False := by
  subst r
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3) (u-3) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss absent (by omega) (by omega) safe q (by omega) (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  have weak (j) (lo : t < j) (hi : j < u) : ¬Incoming.StrongPeak C n j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases early : j = t+1 ∨ j=t+2
      · exact ct.no_paid_peak il ix word prep.seam cost fitL fitR hl size lb ss.block valid short core early
      intro yes
      apply ih (j-2) (by omega) (by omega) (by omega)
      have eq := ss.block.eq (j-2) (by omega) (by omega)
      have thick := ss.block.thick_iff (j:=j-2) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ j)] at eq thick
      refine ⟨?_,thick.mp yes.2⟩
      unfold Incoming.MeanPeak
      rw [← eq]
      exact yes.1
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+2) (u-2) := by
    intro i j q lo hi
    obtain ⟨l,r⟩ := h.edge_weak ix tg ct il hl tl lb prep word left right pre suf ml mr ss (by omega) weak q
    specialize l lo
    specialize r (by omega)
    have w := ix.width_lower q.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at r
    omega
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+2) (by omega) (by omega)) (valid (u-2) (by omega) (by omega)) near
    (fun z lt gt => core z (by omega) (by omega)) h cost fitL fitR
  omega
#print axioms all_two
end Records
end Burnside253.Paths.Track
