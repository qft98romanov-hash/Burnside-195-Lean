-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitSlice
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
variable {m n k N K t u i j b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v : ℕ → ℕ} {O Y : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {F G W : Wd m}

namespace Records

variable (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (ct : Contact g l (Incoming.solve A n)) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 193 ≤ n)
    (ss : UnitSlice T Y v K F.length G.length C t u)
    (full : ∀ b, t+2 ≤ b → b+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i b)
include hl ss tl in
theorem unit_one_mean_estimate (peak : Incoming.MeanPeak C n b) (lt : t < b) (gt : b < u)
    (lo : t < j) (hi : j < u) (x y : Bool) :
    ((n:ℤ)-77)*((entry C j).p:ℤ)+6 < 2*(entry C j).F x false y := by
  have per := ss.block
  have same : entry C b = entry C j :=
    (per.one_entry lt gt).trans (per.one_entry (j:=j) lo hi).symm
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have right := per.per j lo.le hi
  have hj := hl.isOn.mpr ((ss.range j) ⟨lo.le,hi.le⟩).1
  unfold Incoming.MeanPeak at peak
  rw [same] at peak
  rcases peak with ⟨r,key⟩ | ⟨a,key⟩
  · have first := hl.equal_edge hj true right x false r y
    have second := hl.equal_row hj left right (!x) false r x y
    simp only [site,↓reduceIte] at first
    rw [sub_mul] at key ⊢
    cases x <;> simp only [Bool.not_false,Bool.not_true] at second <;> omega
  have first := hl.equal_edge hj false left y false a x
  have second := hl.equal_row hj left right a false (!y) x y
  simp only [site,Bool.false_eq_true,↓reduceIte] at first
  rw [sub_mul] at key ⊢
  cases y <;> simp only [Bool.not_false,Bool.not_true] at second <;> omega

include hl tl ss ct full

include h
theorem unit_one_neighbors232
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    MatchSites N K (g.v (Incoming.solve A n)) Y (i-1) (j-1) ∧
    MatchSites N K (g.v (Incoming.solve A n)) Y (i+1) (j+1) := by
  let R := fun a b => MatchSites N K (g.v (Incoming.solve A n)) Y b a
  have flip := (ct.paired h hl).flip
  have ord : Incoming.OrderedPairs R := fun _ _ _ _ e f => (ct.order _ _ _ _ e f).symm
  have per := ss.block
  obtain ⟨a,left⟩ := full (j-1) (by omega) (by omega)
  obtain ⟨b,right⟩ := full (j+1) (by omega) (by omega)
  constructor
  · by_contra bad
    have quiet := flip.silent_gap (d:=false) ord last left bad
    have src := hl.isOn.mpr left.2.1
    have dst := hl.isOn.mpr last.2.1
    have silent' := (Incoming.silent_reversed src (by simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using dst)).mp
    apply per.one_loud loud (show t < j-1 by omega) (by omega)
    apply silent'
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  · by_contra bad
    exact per.one_loud loud (show t < j by omega) (by omega)
      (flip.silent_gap (d:=true) ord last right bad)


theorem unit_one_estimate232 (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    ((n:ℤ)-77)*(p i:ℤ)+6 < 2*((O.s i).width:ℤ) := by
  obtain ⟨prev,nxt⟩ := h.unit_one_neighbors232 ct hl tl ss full loud last late early
  have pair := ct.paired h hl
  have per := ss.block
  have same : entry C b = entry C j :=
    (per.one_entry lt gt).trans (per.one_entry (j:=j) (by omega) (by omega)).symm
  have hi := h.isOn.mpr last.1
  have hj := hl.isOn.mpr last.2.1
  have ep : (entry C j).p = p i := by
    rw [hl.period _ hj,← last.period (g.valid _).toOrdered l.pin_start ct.word]
  have ret := pair.return_zero last prev nxt
  rw [h.length_at hi,g.start] at ret
  rw [ret,←ep]
  cases bit : Incoming.solve A n i
  · exact hl.unit_one_mean_estimate tl ss peak lt gt (by omega) (by omega) _ _
  obtain ⟨a,r,high⟩ := pair.return_peak last prev nxt h.force_valid hi bit
  have left := (per.per (j-1) (by omega) (by omega)).symm
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at left
  have cost := hl.equal_row hj left (per.per _ (by omega) (by omega)) a
    true r (Incoming.solve A n (i-1)) (Incoming.solve A n (i+1))
  rw [sub_mul] at high ⊢
  omega

include lb in
theorem unit_one_strength (peak : Incoming.MeanPeak C n b)
    (lt : t < b) (gt : b < u)
    (loud : ∃ d, t < d ∧ d+1 < u ∧ ¬silent C d true)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (late : t+3 ≤ j) (early : j+3 ≤ u) :
    (58*p i < (O.s i).width ∧ (203 ≤ n → 63*p i < (O.s i).width)) ∧ p (i-1) = p i ∧ p (i+1) = p i := by
  obtain ⟨prev,nxt⟩ := h.unit_one_neighbors232 ct hl tl ss full loud last late early
  have w := h.unit_one_estimate232 ct hl tl ss full peak lt gt loud last late early
  have := mul_le_mul_of_nonneg_right (show 116 ≤ (n:ℤ)-77 by omega) (Int.natCast_nonneg (p i))
  refine ⟨⟨by omega,?_⟩,?_⟩
  · intro higher
    have := mul_le_mul_of_nonneg_right (show 126 ≤ (n:ℤ)-77 by omega) (Int.natCast_nonneg (p i))
    omega
  rw [last.period (g.valid _).toOrdered l.pin_start ct.word,
    prev.period (g.valid _).toOrdered l.pin_start ct.word,
    nxt.period (g.valid _).toOrdered l.pin_start ct.word]
  have pl := (ss.move (j-1) (by omega) (by omega)).2.2
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at pl
  exact ⟨pl.symm,(ss.move j (by omega) (by omega)).2.2⟩
end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j i' j' u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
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


theorem unit_one_peak232 [Forward ix U.length] [Backward ix V.length] [Burnside253.Paths.Hub.Stable T]
    (full : ∀ j, t+2 ≤ j → j+2 ≤ u → ∃ i, MatchSites N K (g.v (Incoming.solve A n)) Y i j)
    (size : t+7 ≤ u) :
    ∃ b, t < b ∧ b < u ∧ Incoming.MeanPeak C n b ∧
      ∃ d, t < d ∧ d+1 < u ∧ ¬Descending.silent C d true := by
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ((ss.range j) ⟨lo,hi⟩).1
  by_contra no
  have centered : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+2) (u-2) := by
    intro i j last late early
    have low : U.length < (O.s i).start+42*p i := by
      by_contra! room
      obtain ⟨peak,loud⟩ := h.cush_high ix tg ct il hl (by omega) left (prep.left.trans pre)
        ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 last room
        (t+1) (by omega) (by omega)
      exact no ⟨t+1,by omega,by omega,peak.1,t+1,by omega,by omega,loud⟩
    have high : V.length < O.w.length-(O.s i).stop+42*p i := by
      by_contra! room
      obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
      have lo := ss.first.1.1
      have hi := ss.last.1.2
      have before := ss.before base
      have dst := valid (u-2+1) (by omega) (by omega)
      obtain ⟨peak,loud⟩ := h.cush_high_right ix tg ct il il' hl' base (by omega)
        (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩
        mr' ss.last.1.reverse before last room (K+1-(u-2+1)) (by omega) (by omega)
      exact no ⟨u-2+1,by omega,by omega,hl.reflect_mean hl' base dst peak.1,
        u-2,by omega,by omega,(hl.reflect_loud hl' base (valid _ (by omega) (by omega)) dst).mp loud⟩
    have bound := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at bound high
    have width := ix.width_lower last.1
    unfold Meets Square.Span.stop
    unfold Square.Span.stop at high bound
    omega
  obtain ⟨j,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid _ (by omega) (by omega)) (valid _ (by omega) (by omega)) centered (by omega)
  obtain ⟨i,hit⟩ := full j (by omega) (by omega)
  exact miss.2 _ hit

end Records
end Burnside253.Paths.Track
