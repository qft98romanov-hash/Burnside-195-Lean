-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushBand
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

theorem edge_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c) :
    (t+r+1 ≤ c → U.length < (O.s i).start + 42*p i) ∧
    (c+r+1 ≤ u → (O.s i).stop < U.length+M.length+42*p i) := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base

  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := hl.isOn.mpr (ss.on j lo hi)
  have miss := ct.no_all_high ix hl il absent lt gt safe (by omega) valid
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
    exact miss (fun _ lj uj => per.fill_high (fun w l h => (peaks w l h).1) late lj uj)
      (fun _ lj uj => per.fill_loud valid (fun w l h => (peaks w l h).2) late lj uj)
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
    apply miss
    · intro j lj uj
      have mark := on j lj.le uj.le
      have peak : Incoming.StrongPeak C' n (K+1-j) :=
        back.fill_high (fun w l h => (peaks w l h).1) (by omega) (by omega) (by omega)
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
    · intro j lj uj
      apply (hl.reflect_loud hl' base (on j (by omega) (by omega)) (on _ (by omega) (by omega))).mp
      exact back.fill_loud (fun z l h => hl'.isOn.mpr ⟨by omega,by omega⟩)
        (fun w l h => (peaks w l h).2) (by omega) (by omega) (by omega)
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound high
  omega

theorem sharp_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t < b) (gt : b < u) (safe : t+2 ≤ b ∧ b+2 ≤ u) (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+r+1 ≤ c) (early : c+r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨low,high⟩ := h.edge_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss absent lt gt safe last
  specialize low late
  have up := high early
  have bar := g.pin_start.bar _ last.1
  rw [word] at bar
  have width := ix.width_lower last.1
  refine ⟨low,up,?_,?_⟩
  · unfold Meets Square.Span.stop
    unfold Square.Span.stop at up
    omega
  exact lt_of_not_ge fun wide => up.not_ge ((prep.seam.anchor bar wide).resolve_left low.not_ge)


#print axioms sharp_cushion

end Records
end Burnside253.Paths.Track
