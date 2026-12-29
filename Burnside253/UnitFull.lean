-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitMeet
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss


set_option maxHeartbeats 800000 in
theorem cush_full [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+7 ≤ u) :
    ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b := by
  intro b lt gt
  by_contra! lost
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := (ss.range j ⟨lo,hi⟩).1
  have absent : Missing N K (g.v (Incoming.solve A n)) Y b := ⟨valid b (by omega) (by omega),lost⟩
  have mid {i c : ℕ} := h.sharp_cushion (i:=i) (c:=c) ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss.toCushBand absent (by omega) (by omega) ⟨lt,gt⟩
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cost := h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word
  let R' := MatchSites N K (g.v (Incoming.solve A n)) Y
  let fee := g.fee (Incoming.solve A n) K Y
  have get (j : ℕ) (late : t+2 ≤ j) (early : j+2 ≤ u)
      (miss : Missing N K (g.v (Incoming.solve A n)) Y j) (free : (fee j).card = 0)
      (narrow : ∀ i c, R' i c → t+2 ≤ c → c+2 ≤ u → (j = c-1 ∨ j = c+1) →
        (O.s i).width < 102*p i) :
      ∃ i c, R' i c ∧ Meets U M (O.s i) ∧ ((c=t+1 ∧ j=t+2) ∨ (c+1=u ∧ j+2=u)) := by
    obtain ⟨i,c,mch,bit,small,sides⟩ := ct.cush_free h ix il hl (ss.block) (by omega) ss core len late early
      narrow miss free
    refine ⟨i,c,mch,h.cush_meets ix tg ct il hl tl lb prep word left right pre suf ml mr ss mix
      absent lt gt len mch bit small miss sides,?_⟩
    exact sides.imp (fun a => ⟨a.1,a.2.1⟩) (fun a => ⟨a.1,a.2.1⟩)
  apply ct.no_four_pay il ix word prep.seam cost fitL fitR len valid
    (fun _ _ m lc rc => (mid m (by omega) (by omega)).2.2.1)
  intro j late early miss free
  apply get _ late early miss free
  intro i c hit lo up _
  by_contra! wide
  -- Such a wide central mark straddles both ends of the seam. No second
  -- source can meet it. A central site two shifts away must have one.
  obtain ⟨lw,rw',_,_⟩ := mid hit lo up
  have center := g.pin_start.bar _ hit.1
  have room : (O.s i).start + 11*p i < U.length ∧
      U.length + M.length + 11*p i < (O.s i).stop := by
    obtain ⟨_,_,recog⟩ := prep.seam.recognize
    rw [word] at center
    have hp := center.pos
    by_contra bad
    have := (recog center (by unfold Square.Span.stop at *;omega)).2.2
    omega
  have alone (q : ℕ) (on : On N q) (meets : Meets U M (O.s q)) : i = q := by
    unfold Meets at meets
    rcases lt_trichotomy i q with lt|eq|gt
    · have := (center.contact (g.pin_start.bar _ on) (ix.strict hit.1 on lt).1).1
      unfold Square.Span.contact at this
      omega
    · exact eq
    have := ((g.pin_start.bar _ on).contact center (ix.strict on hit.1 gt).1).2
    unfold Square.Span.contact at this
    omega
  have unique (q k' : ℕ) (m : R' q k') (meets : Meets U M (O.s q)) : c = k' := by
    have := alone _ m.1 meets
    subst q
    exact MatchSites.right_unique hit m l.pin_start
  obtain ⟨d,dl,dh,far⟩ : ∃ d, t+2 ≤ d ∧ d+2 ≤ u ∧ (d+2 ≤ c ∨ c+2 ≤ d) := by
    by_cases e : c ≤ t+3
    · exact ⟨u-2,by omega,by omega,by omega⟩
    exact ⟨t+2,by omega,by omega,by omega⟩
  have missing : Missing N K (g.v (Incoming.solve A n)) Y d := by
    refine ⟨valid _ (by omega) (by omega),?_⟩
    intro q m
    have := unique _ _ m (mid m dl dh).2.2.1
    omega
  have none : (fee d).card = 0 := by
    classical
    by_contra ne
    obtain ⟨q,atQ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ne)
    have mem := (Finset.mem_filter.mp atQ).1
    obtain ⟨⟨on,bit⟩,small⟩ := Cube.mem_shortActive.mp (ct.unseen_short il mem)
    have meets : Meets U M (O.s q) :=
      cost.protected_high on bit (Cube.fee_protected atQ) (ct.unseen_not50 il mem)
    have := alone q on meets
    subst q
    exact (Cube.mem_unseen.mp mem).2 _ hit
  obtain ⟨q,e,m,meet,side⟩ := get d dl dh missing none (by
    intro q e m el eh near
    have := unique _ _ m (mid m el eh).2.2.1
    omega)
  have := unique q e m meet
  omega

end Records
end Burnside253.Paths.Track

