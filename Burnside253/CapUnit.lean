-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapShift
import Burnside253.UnitFull
import Burnside253.UnitLimit
import Burnside253.DonorLowInside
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
    (ss : UnitSlice T Y v K F.length G.length C t u)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem no_long_unit [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length]
    {l₀ u₀ : ℕ}
    (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z))
    (mix : Mix T ∨ 211 ≤ n)
    (eq : Y.w = P++(List.replicate 113 W).flatten++Q) (shift : LongShift Y v K P.length W.length l₀ u₀ 1)
    (first : l₀ < t) (last : u < u₀) (len : t+7 ≤ u) (structured : SplitCenter (nextRoots T one) M) : False := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := shift.block eq hl tl
  have back := shift.mirror_block eq base hl' tl'
  have low := shift.first.1.1
  have high := shift.last.1.2
  have pos := ss.block.pos
  have pA : Incoming.Repeated C (t-1) (t+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => per.per _ (by omega) (by omega),
      fun _ l q => per.eq _ (by omega) (by omega)⟩
  have pB : Incoming.Repeated C' (K+1-u-1) (K+1-u+3*1) 1 :=
    ⟨by omega,pos,fun _ l q => back.per _ (by omega) (by omega),
      fun _ l q => back.eq _ (by omega) (by omega)⟩
  have full := h.cush_full ix tg ct il hl tl lb prep word left right pre suf ml mr ss core mix len
  obtain ⟨b,lt,gt,peak,loud⟩ := h.unit_one_peak232 ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss full len
  have ml' : ¬ReachesLeft Y.w U F := by
    rintro ⟨D,d,q,e⟩
    exact ml ⟨D,d,q.trans prep.left,e⟩
  have mr' : ¬ReachesRight Y.w V G := by
    rintro ⟨D,d,q,e⟩
    exact mr ⟨D,d,q.trans prep.right,e⟩
  let j := t+3
  have lj : t+3 ≤ j := by unfold j;omega
  have uj : j+1+3 ≤ u := by unfold j;omega
  obtain ⟨i,first⟩ := full j (by omega) (by omega)
  obtain ⟨i',last⟩ := full (j+1) (by omega) (by omega)
  have data {i a : ℕ} := h.unit_one_strength (i:=i) (j:=a) ct hl tl (by omega) ss full peak lt gt loud
  obtain ⟨w,pl,_⟩ := data first (by omega) (by omega)
  obtain ⟨w',_,pr⟩ := data last (by omega) (by omega)
  have low : U.length < (O.s i).start+32*p i := by
    by_contra! room
    have cut := h.pair_unit_tight ix tg ct il hl lb left (prep.left.trans pre)
      ⟨M++V,by rw [word,List.append_assoc]⟩ ml' ss.first.1 ss.first.2 pA first pl room
    omega
  have high : (O.s i').stop < U.length+M.length+32*p i' := by
    by_contra! room
    have lim := (g.pin_start.bar _ last.1).bound
    rw [word,List.length_append,List.length_append] at lim
    have nxt := (h.unit_one_neighbors232 ct hl tl ss full loud last
      (by omega) (by omega)).2.1
    have cut := h.pair_unit_right_tight ix tg ct il il' hl' base lb
      (fixed_rev146 (by omega) right) (prep.right.trans suf) ⟨U++M,word.symm⟩ mr'
      ss.last.1.reverse (ss.before base) pB last nxt pr (by rw [word,List.length_append,List.length_append];omega)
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
  exact structured.not_pair32 bar bar' f₁ f₂ (by have := w.1;omega) (by have := w'.1;omega) low high
#print axioms no_long_unit

end Records
end Burnside253.Paths.Track
