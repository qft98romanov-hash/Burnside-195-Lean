-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushInner
import Burnside253.CushClear
import Burnside253.CushSpare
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

theorem no_dual [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++ten W++Q) (shift : StrictShift Y v K P.length W.length l₀ u₀ r)
    (first : l₀ < t) (last : u < u₀) (len : t+15 ≤ u) (two : r=2) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have p : Incoming.Repeated C (t-1) (t+3*r) r :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have p' : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*r) r :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r) (u-3*r) := by
    intro i j q lo hi
    exact (h.cush_inner_pair ix tg ct il hl il' hl' base lb prep word left
      (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
      ss.last.1.reverse (ss.before base) p p' q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r) (by omega) (by omega)) (valid (u-3*r) (by omega) (by omega)) near (by omega)
  exact h.all_two ix tg ct il hl tl lb prep word left right pre suf ml mr ss two len
    core mix miss ⟨by omega,by omega⟩

end Records

theorem Prepared.unit_block [Burnside253.Paths.Hub.Stable T] (mix : Mix T ∨ 211 ≤ n)
    (prep : Prepared T one L E R U M V Y.w)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (dist : F.length=P.length+W.length)
    (room : F.length+8*W.length+G.length ≤ Y.w.length)
    (eq : Y.w = P++ten W++Q) (ha : NewFree T W)
    (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (ss : StrictShift Y v K P.length W.length t u r)
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) :
    r = 1 := by
  have hr := ss.pos
  by_contra! many
  have old := (l.valid zero).can
  rw [l.start] at old
  have size := ss.nine il ha old eq (by omega)
  obtain ⟨b,lo,hi,front,rear⟩ := ss.blocks_padded il (by omega) size dist room
  have band := CushBand.cut (F:=F) (G:=G) (t:=b) (u:=b+8*r-1) ss hl tl eq
    lo.le (by omega) hi.le front rear
  obtain ⟨N,p,O,A,g,ix,word,h,tg,fw,bw,out⟩ := flex_ends one prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  have ct : Contact g l (Incoming.solve A n) := ⟨out⟩
  rcases lt_or_ge r 3 with small|large
  · exact h.no_dual ix tg ct il hl tl lb prep word left right pre suf ml mr band
      (fun z l e => core z (by omega) (by omega)) mix eq ss lo hi (by omega) (by omega)
  exact h.absent_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr band
    (fun z l e => core z (by omega) (by omega)) mix (by omega) (by omega)

#print axioms Prepared.unit_block
end Burnside253.Paths.Track
