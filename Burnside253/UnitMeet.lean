-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitFree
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


theorem cush_meets [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (mix : Mix T ∨ 211 ≤ n) (absent : Missing N K (g.v (Incoming.solve A n)) Y b)
    (lt : t+2 ≤ b) (gt : b+2 ≤ u) (len : t+7 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (bit : Incoming.solve A n i = true) (small : ∀ a b, (Missing N K (g.v (Incoming.solve A n)) Y (c-1) → a=false) →
        (Missing N K (g.v (Incoming.solve A n)) Y (c+1) → b=false) →
        (entry C c).F a false b ≤ 62*(v c:ℤ))
    (miss : Missing N K (g.v (Incoming.solve A n)) Y j)
    (sides : (c=t+1 ∧ j=t+2 ∧
        (∀ (_ : On N (i+1)), Incoming.solve A n (i+1) = true → (Y.s j).start < ((g.v (Incoming.solve A n)).s (i+1)).start)) ∨
       (c+1=u ∧ j+2=u ∧
        (∀ (_ : On N (i-1)), Incoming.solve A n (i-1) = true → ((g.v (Incoming.solve A n)).s (i-1)).start < (Y.s j).start))) :
    Meets U M (O.s i) := by
  have hbw := h.edge_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss.toCushBand absent (by omega) (by omega) ⟨lt,gt⟩ last
  have pos := last.1.1
  have wid := ix.width_lower last.1
  have bound := (g.pin_start.bar _ last.1).bound
  rw [word,List.length_append,List.length_append] at bound
  have mid : t < c ∧ c < u := by rcases sides with ⟨e,_,_⟩|⟨e,_,_⟩ <;> omega
  have valid (z) (lo : t ≤ z) (hi : z ≤ u) := (ss.range z ⟨lo,hi⟩).1
  have hl' := valid (c-1) (by omega) (by omega)
  have hr' := valid (c+1) (by omega) (by omega)
  have pl := (ss.move (c-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at pl
  have pr := (ss.move c (by omega) (by omega)).2.2.symm
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  by_contra no
  have finish (a : On N (i-1) → Incoming.solve A n (i-1) = true →
      ((g.v (Incoming.solve A n)).s (i-1)).start ≤ (Y.s (c-1)).start)
      (d : On N (i+1) → Incoming.solve A n (i+1) = true →
      (Y.s (c+1)).start ≤ ((g.v (Incoming.solve A n)).s (i+1)).start)
      (e : j=c-1 ∨ j=c+1) : False := by
    obtain ⟨x,y,ax,ay,loss⟩ := ct.directed_cell il h hl last bit hl' hr' pl pr a d
      (by rcases e with rfl|rfl;exact .inl miss;exact .inr miss)
    specialize small x y ax ay
    rw [←last.period (g.valid _).toOrdered l.pin_start ct.word,←loss] at small
    have np := Nat.mul_le_mul_right (p i) lb
    apply no
    constructor
    · by_contra! bad
      have pin := g.pin_beforeMix mix (by omega) ix left (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
        (prep.left.trans pre) last.1 bad
      omega
    by_contra! bad
    have pin := h.pin_afterMix mix (by omega) ix tg (by omega) right (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) last.1 (by rw [word,List.length_append,List.length_append];omega)
    omega

  unfold Meets Square.Span.stop at no
  rcases sides with ⟨a,d,far⟩|⟨a,d,far⟩
  · have up := hbw.2 (by omega)
    unfold Square.Span.stop at up
    apply finish _ (fun on yes => by rw [show c+1=j by omega];exact (far on yes).le) (.inr (by omega))
    intro on act
    have wide := h.long_before ix (by omega) left
      (show U <+: O.w from ⟨M++V,by rw [word,List.append_assoc]⟩)
      (prep.left.trans pre) on last.1 (by omega) (by omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ q last).mp (by omega)
    rw [q.2.2]
    rcases (show z ≤ c-1 by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict q.2.1 hl' e).1.le
  · have lo := hbw.1 (by omega)
    unfold Square.Span.stop at bound
    apply finish (fun on yes => by rw [show c-1=j by omega];exact (far on yes).le) _ (.inl (by omega))
    intro on act
    have wide := Records.long_after (g:=g) ix (by omega) right
      (show V <:+ O.w from ⟨U++M,word.symm⟩)
      (prep.right.trans suf) on last.1 (by omega) (by
        rw [word,List.length_append,List.length_append]
        unfold Square.Span.stop
        omega) (x:=Incoming.solve A n) act
    obtain ⟨z,q⟩ := ct.hit_rich il on wide
    have le := (ct.order _ _ _ _ last q).mp (by omega)
    rw [q.2.2]
    rcases (show c+1 ≤ z by omega).eq_or_lt with e|e
    · rw [e]
    exact (il.strict hr' q.2.1 e).1.le

end Records
end Burnside253.Paths.Track
