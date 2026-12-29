-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewBlock
import Burnside253.OrbitPositions

/-! No long site lies strictly inside a missed tenth power in the
normal form of a prefix. Only the previous rank is assumed here. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Contact.no_eight [Stable T] (c : Contact g f (Incoming.solve A n))
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q Y)
    (h : Records g A) (hf : Records f C)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lb : 195 ≤ n) (early : ((g.v (Incoming.solve A n)).s i).start ≤ (Y.s t).start)
    (core : ∀ j, t < j → j < t+7*r → Essential (nextRoots T hn) Y.w (q j) (Y.s j))
    (liveT : On M t) (endOn : On M (t+7*r)) (per : Incoming.Repeated C t (t+7*r) r) :
    False := by
  obtain ⟨bit,absent⟩ := c.eight_missing ix iy h hf v fixed u first lb core early liveT endOn per
  have goal := c.eight_last iy h hf v fixed u first lb early liveT per
  have hi : On N N := ⟨first.1.1.trans_le first.1.2,le_rfl⟩
  have hr := per.pos
  have cap := endOn.2
  have missed (j : ℕ) (lo : t+4*r ≤ j) (a : ℕ) : ¬MatchSites N M (g.v (Incoming.solve A n)) Y a j := by
    intro e
    have eq := goal a j e lo
    subst a
    exact absent j e
  have unique (a j : ℕ) (pay : a ∈ g.fee (Incoming.solve A n) M Y j) : a = N := by
    obtain ⟨⟨on,b⟩,no⟩ := Cube.mem_unseen.mp (Finset.mem_filter.mp pay).1
    rcases on.2.eq_or_lt with eq|lt
    · exact eq
    have low := le_of_not_gt fun e => by rw [first.2.2 a on e] at b; contradiction
    obtain ⟨u,match'⟩ := c.visible iy h v fixed u first lb low lt
    exact (no u match').elim
  have paid (j : ℕ) (lo : t+4*r < j) (up : j < t+7*r) :
      N ∈ g.fee (Incoming.solve A n) M Y j := by
    by_cases hit : ∃ a, a ∈ g.fee (Incoming.solve A n) M Y j
    · obtain ⟨a,ha⟩ := hit
      rwa [unique _ _ ha] at ha
    have free := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (not_exists.mp hit))
    have on : On M j := ⟨by omega,by omega⟩
    obtain ⟨b,gap⟩ := (g.valid (Incoming.solve A n)).toOrdered.gap (M:=Y.s j)
      (fun a ha eq => missed j lo.le a ⟨ha,on,eq⟩)
    have site : InCut N M (g.v (Incoming.solve A n)) Y b j := ⟨on,gap⟩
    obtain ⟨l,r,yes,left,right,_⟩ := c.free_turn iy Stable.mix ix site
      (core _ (by omega) up) ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ free
    rcases yes with yes|yes
    · obtain ⟨a,m,_⟩ := left.mp yes
      exact (missed (j-1) (by omega) a m).elim
    obtain ⟨a,m,_⟩ := right.mp yes
    exact (missed (j+1) (by omega) a m).elim
  have eq := c.fee_unique iy (paid (t+4*r+1) (by omega) (by omega))
    (paid (t+4*r+2) (by omega) (by omega))
  omega

end Burnside253.Paths.Track

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q O'}

namespace TailChart
variable (w : TailChart T P L U V) (ix : Index (nextRoots T hn) N p O)
   (iy : Index (nextRoots T hn) M q O') (h : Records g A) (hf : Records f B)
   (ex : O.w = T.can k P) (ey : O'.w = P++Q)
   (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
   (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)

variable {D : ℕ} {I : Span}
include w ix h ex tg

theorem no_inner (front : ∀ d, Forward ix d) [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (mem : P++Q ∈ Decided.fixedWords T)
    (first : FirstTurn N (Incoming.solve A n) i)
    (ha : NewFree T a) (eq : (g.v (Incoming.solve A n)).w = F++ten a++G)
    (miss : ¬ReachesLeft (g.v (Incoming.solve A n)).w L F)
    (bar : Bar (nextRoots T hn) (g.v (Incoming.solve A n)).w D I)
    (large : Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w D I) (left : F.length < I.start)
    (right : I.stop < F.length+10*a.length) : False := by
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front L.length
  letI := dest L.length
  have u := w.changed_tables ix iy h hf ex ey tg tf front lb fixed first
  have out := h.solve_strip ix (by omega)
  have fl := Flexible.of_strip (by omega : 144 ≤ n)
    (widen out (show 44 ≤ n-144 by omega))
  obtain ⟨M,v,Y,C,l,il,ec,hl,tl,atlas⟩ := Orbit.chart (by omega) fl ha eq
  have ct : Contact g l (Incoming.solve A n) := ⟨ec.symm⟩
  rw [← ec] at large
  obtain ⟨t,z,r,ss,core⟩ := atlas.shift large ⟨left,right⟩
  have old := out.1
  rw [← ec] at old
  have word := ec.trans eq
  have size := ss.eight il ha old word
  have block := ss.block word hl tl
  have per : Incoming.Repeated C t (t+7*r) r :=
    ⟨block.start,block.pos,fun _ a b => block.per _ a (by omega),fun _ a b => block.eq _ a (by omega)⟩
  have ht := ss.first.1
  have y := l.pin_start.bar _ ht
  rw [ec] at y
  have early := w.covered ix ex first g miss y (by
    have := il.width_lower ht
    omega) ss.first.2.1.le
  exact ct.no_eight ix il h hl hf.force_valid fixed u first lb early
    (fun j a b => core j a (by omega)) ht (ss.range _ ⟨by omega,size⟩).1 per

end TailChart
#print axioms TailChart.no_inner
end Burnside253.Paths.Hub
