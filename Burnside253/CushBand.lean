-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushMid
import Burnside253.CushHigh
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


structure CushBand (T : TowerFull m n 10 0 (k : ℕ∞)) (Y : Config m) (v : ℕ → ℕ) (K l r : ℕ)
    (C : Chain) (t u s : ℕ) : Prop where
  first : On K t ∧ l + 21*v t ≤ (Y.s t).stop
  last : On K u ∧ (Y.s u).start + 21*v u + r ≤ Y.w.length
  block : Incoming.Repeated C t u s
  back : ∀ {v' : ℕ → ℕ} {Y' : Config m} {C' : Chain} {one : 1 ≤ n}
      {l' : Cube T (withRoots T) one K v' Y'},
      Reflected K v v' Y Y' → Records l' C' →
      (∀ j, live C' j → (entry C' j).tie = l'.priority listCode j) →
      Incoming.Repeated C' (K+1-u) (K+1-t) s

theorem CushBand.on (ss : CushBand (T:=T) Y v K F.length G.length C t u r) (j) (lo : t ≤ j) (hi : j ≤ u) :
    On K j := ⟨ss.first.1.1.trans_le lo,hi.trans ss.last.1.2⟩

theorem CushBand.before (ss : CushBand (T:=T) Y v K F.length G.length C t u r)
    (base : Reflected K v v' Y Y') : G.length + 21*v' (K+1-u) ≤ (Y'.s (K+1-u)).stop := by
  unfold Square.Span.stop
  rw [base.start ss.last.1,base.period _ ss.last.1,base.width ss.last.1]
  unfold Square.Span.stop
  have := ss.last.2
  omega

theorem CushBand.cut {l₀ u₀ : ℕ} (ss : StrictShift Y v K P.length W.length l₀ u₀ r)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (eq : Y.w=P++ten W++Q)
    (lo : l₀ ≤ t) (ord : t ≤ u) (hi : u ≤ u₀)
    (front : F.length + 21*v t ≤ (Y.s t).stop) (rear : (Y.s u).start+21*v u+G.length ≤ Y.w.length) :
    CushBand (T:=T) Y v K F.length G.length C t u r := by
  have a := (ss.range t ⟨lo,by omega⟩).1
  have b := (ss.range u ⟨by omega,hi⟩).1
  have p := ss.block eq hl tl
  refine ⟨⟨a,front⟩,⟨b,rear⟩,⟨a.1,ss.pos,fun j l h => p.per _ (by omega) (by omega),
    fun j l h => p.eq _ (by omega) (by omega)⟩,?_⟩
  intro v' Y' C' one' l' base hl' tl'
  have p' := ss.mirror_block eq base hl' tl'
  exact ⟨b.reverse.1,ss.pos,fun j l h => p'.per _ (by omega) (by omega),
    fun j l h => p'.eq _ (by omega) (by omega)⟩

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

theorem central_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+3*r+1 ≤ c) (early : c+3*r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block
  have back := ss.back base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := ss.before base
  have reduce {B : Chain} {d e : ℕ} (b : Incoming.Repeated B d e r)
      (len : d+3*r+1 ≤ e) : Incoming.Repeated B d (d+3*r+1) r :=
    ⟨b.start,b.pos,fun _ l q => b.per _ l (q.trans len),fun _ l q => b.eq _ l (q.trans_le len)⟩
  exact h.cush_inner_source_tight ix tg ct il hl il' hl' base lb prep word left
    (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2
    ss.last.1.reverse before (reduce per (by omega)) (reduce back (by omega)) last late (by omega)


#print axioms central_cushion

end Records
end Burnside253.Paths.Track
