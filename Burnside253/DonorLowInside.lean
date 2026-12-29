import Burnside253.PriorEdge
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowLarge
import Burnside253.DonorLowRight
import Burnside253.NextNoMark
import Burnside253.NextSeam201

/-! At n ≥ 233 an unaccounted interior peak forces a larger
neighbouring non-peak. After eliminating missing indices this way,
two equal-period marks remain. A 32-period end allowance then forces
both original marks to use more than 31 periods of the seam. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd Geometry Windows
open Square (Bar Span)
variable {m q : ℕ} {D : Roots (Fin m × Bool)} {U M V : Wd m} {I J : Span}

theorem Seam.not_pair32 (seam : Seam D U M V)
    (first : Bar D (U++M++V) q I) (last : Bar D (U++M++V) q J)
    (lt : I.start < J.start) (gt : I.stop < J.stop)
    (wide : 63*q < I.width) (wide' : 63*q < J.width)
    (low : U.length < I.start+32*q) (high : J.stop < U.length+M.length+32*q) :
    False := by
  obtain ⟨_,x,cx,px,rx⟩ := id first
  obtain ⟨_,z,cz,pz,rz⟩ := id last
  have ov := (rx.ordered_overlap rz cx cz lt gt).2.2.2 (by omega)
  obtain ⟨_,_,recognize⟩ := seam.recognize
  apply lt.ne
  exact (recognize first (by unfold Span.stop at *;omega)).1.trans
    (recognize last (by unfold Span.stop at *;omega)).1.symm

end Burnside253.Paths.WindowTurn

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
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u 1)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss


theorem no_single_phase233 [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) [Burnside253.Paths.Hub.Stable T] (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M)
    (mix : Mix T ∨ 211 ≤ n) (size : t+7 ≤ u) : False := by
  have full := h.one_full233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss core mix size
  obtain ⟨b,lt,gt,peak,loud⟩ := h.one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq ss full size
  have wide := hl.one_mean_width tl (by omega) eq ss peak lt gt
    (j:=t+1) (by omega) (by omega)
  have stride := hl.one_mean_stride tl (by omega) eq ss peak lt gt
    (j:=t+1) (by omega) (by omega)
  obtain ⟨_,wd,pr⟩ := ss.move t le_rfl ss.room
  rw [pr] at stride
  rw [wd,pr] at wide


  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have prior := ss.prior eq il hl loud
  have eq' : Y'.w = invRev G++ten (invRev W)++invRev F := by
    simp only [base.word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have back := ss.mirror_one eq base l.pin_start
  have prior' : On K (K+1-u-1) → ¬Descending.silent C' (K+1-u-1) true →
      (Y'.s (K+1-u-1)).start ≤ (invRev G).length := by
    apply back.prior eq' il' hl'
    obtain ⟨d,ld,ud,nonsilent⟩ := loud
    have bound := ss.last.1.2
    exact ⟨K+1-(d+1),by omega,by omega,(hl.reflect_loud hl' base
      (ss.range d ⟨by omega,by omega⟩).1 (ss.range _ ⟨by omega,by omega⟩).1).mpr nonsilent⟩
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let threshold := W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t)
  let front := (Y.s t).start-F.length
  let back := F.length+10*W.length-(Y.s u).stop
  let lcut := if front < threshold then 4 else 3
  let rcut := if back < threshold then 4 else 3
  have d₁ : 3 ≤ lcut ∧ lcut ≤ 4 ∧ (lcut = 4 ↔ front < threshold) := by
    unfold lcut
    split <;> omega
  have d₂ : 3 ≤ rcut ∧ rcut ≤ 4 ∧ (rcut = 4 ↔ back < threshold) := by
    unfold rcut
    split <;> omega
  have mid := ss.two_central il (by omega) (by omega) size lcut rcut d₁.2.1 d₂.2.1 d₁.2.2.mp d₂.2.2.mp
  let j := t+lcut
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.one_strength (i:=i) (j:=a) ct hl tl (by omega) eq ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    obtain ⟨loc,small⟩ := h.cover_margin32 ix tg ct il hl tl (by omega) left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' eq ss prior (by omega) first lj pl room
    have four := d₁.2.2.mpr small
    unfold j at loc
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.one_neighbors232 ct hl tl eq ss full loud last
      (by omega) (by omega)).2.1
    obtain ⟨loc,small⟩ := h.cover_margin_right32 ix tg ct il il' hl' tl' base (by omega)
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      eq ss prior' (by omega) last uj nxt pr (by rw [word,List.length_append,List.length_append];omega)
    have four := d₂.2.2.mpr small
    unfold j at loc
    omega
  have per : p i' = p i := by
    rw [first.period (g.valid _).toOrdered l.pin_start ct.word,
      last.period (g.valid _).toOrdered l.pin_start ct.word,
      (ss.move j (by omega) (by omega)).2.2]
  have bar := g.pin_start.bar _ first.1
  have bar' := g.pin_start.bar _ last.1
  rw [word] at bar bar'
  rw [per] at bar' high w'
  obtain ⟨f₁,f₂⟩ := ix.strict first.1 last.1 ((ct.order _ _ _ _ first last).mpr (by omega))
  rcases structured with big|split
  · exact prep.seam.not_pair32 bar bar' f₁ f₂ (w.2 big) (w'.2 big) low high
  exact split.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high

omit ss in
theorem no_inside233 [Forward ix U.length] [Backward ix V.length] [Burnside253.Paths.Hub.Stable T] (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M)
    (mix : Mix T ∨ 211 ≤ n) (ha : NewFree T W) (atlas : Orbit.Atlas il F.length W.length)
    {q : ℕ} {I : Square.Span} (ri : Square.Rich (nextRoots T one) Y.w q I) (hit : Orbit.inner F.length W.length I) : False := by
  have old := (l.valid zero).can
  rw [l.start] at old
  obtain ⟨t,u,r,shift,core⟩ := atlas.shift ri hit
  have size := shift.eight il ha old eq
  have er := h.single_phase232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr eq shift core mix ha
  subst r
  exact h.no_single_phase233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq shift core structured mix (by omega)

end Records
end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

theorem Prepared.no_strict233 [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ fixedWords T) (right : Z ∈ fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (eq : D = F++ten W++G) (ha : NewFree T W)
    (structured : 203 ≤ n ∨ SplitCenter (nextRoots T one) M) :
    NoStrict T one D F W := by
  have fl := (show Computed T D D from prep.fixed).input (by omega)
  obtain ⟨K,v,Y,C,l,il,ey,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  rw [←ey] at prep ml mr eq ⊢
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  intro q mark lo hi
  have stop : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mark).run.order
  exact h.no_inside233 ix tg ct il hl tl lb prep word left right pre suf ml mr eq structured mix
    ha atlas (ordered_rich mark) ⟨lo,by rwa [stop]⟩

#print axioms Prepared.no_strict233
end Burnside253.Paths.Hub
