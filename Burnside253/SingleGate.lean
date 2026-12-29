-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneEdgeMargin
import Burnside253.NextOneMargins
import Burnside253.DonorLowGain

/-! A single ten-period separator suffices at the first site of a
repeated block when one of the width and stride is small.  It protects
the unturned central reading, precisely the sign tested by MeanPeak. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}


namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss


private theorem edge_door_single (il : Index (nextRoots T one) K v Y)
    (eq : Y.w = F++ten W++G) (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop)
    {d : ℕ} (hd : d + 10*v t ≤ 21*v t) :
    ∃ b : Wd m, Selection.Root T k b ∧
      (Y.w.drop (F.length+d)).take (10*v t) = ten b := by
  have lo := ss.lo
  have hi := ss.first.2.2
  obtain ⟨u,hu,atU,per⟩ := il.label ss.first.1
  have bar : Bar (nextRoots T one) Y.w (v t) (Y.s t) := by
    rw [atU,per]
    exact Square.marked_bar hu
  obtain ⟨P,b,R,hb,pb,e,w⟩ := Bridge.block (d:=F.length+(d+W.length)-(Y.s t).start)
      (e:=0) bar (by unfold Span.stop at wide';omega)
  have shift := block_window (q:=10) (z:=d) (d:=10*v t) eq (by omega)
  have sz : P.length = F.length+(d+W.length) := by omega
  change Y.w = P++ten b++R at w
  have size : (ten b).length = 10*v t := by rw [ten,length_flatten_replicate,pb]
  refine ⟨b,hb,?_⟩
  rw [shift,←sz,w,List.append_assoc,List.drop_left,←size,List.take_left]


open Cube (patch)
theorem edge_flat_zero (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop) (a b : Bool) :
    (entry C t).F a false b = (entry C t).F false false b := by
  obtain ⟨r,hr,cut⟩ := ss.edge_door_single il eq wide' (d:=11*v t) (by omega)
  let z := F.length+11*v t
  let P := Y.w.take z
  let R := Y.w.drop z
  have first : R = ten r ++ R.drop (10*v t) := by
    rw [←cut]
    exact (List.take_append_drop _ _).symm
  have word : Y.w = P++ten r++R.drop (10*v t) := by
    rw [List.append_assoc,←first]
    exact (List.take_append_drop _ _).symm
  have cap := (l.pin_start.bar _ ss.first.1).bound
  unfold Span.stop at cap
  have start : P.length = F.length+11*v t := by
    unfold P z
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have finish := List.length_take_le (10*v t) (Y.w.drop z)
  change (Y.w.drop z).take (10*v t) = ten r at cut
  rw [cut] at finish
  have step := l.next (x:=patch t false false false) prev (by simp [patch])
  rw [Cube.updL ss.first.1,Cube.base_patch,l.start] at step
  have mid : l.w (patch t false false false) t = l.w (patch t true false false) t := by
    rw [Cube.base_patch,Cube.w,l.start]
    exact step.keeps_width l.rules.selected l.pin_start (l.valid _).toOrdered
      word hr (by omega) ss.first.1 (by have := ss.first.1.1;omega) (by rw [List.length_append];omega)
  have add := l.additive ss.first.1 false
  rw [hl.reading _ (hl.isOn.mpr ss.first.1),hl.reading _ (hl.isOn.mpr ss.first.1)]
  cases a <;> cases b <;> omega

theorem mean_edge_big (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (lb : 192 ≤ n)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (early : (Y.s (t-1)).stop < F.length+11*v t)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop)
    (peak : Incoming.MeanPeak C n t) : 63*v t < (Y.s t).width ∧ 63*v t < W.length := by
  have ti := hl.isOn.mpr ss.first.1
  have ty := hl.period _ ti
  have p : (entry C (t+1)).p = (entry C t).p := by
    rw [hl.period _ (hl.isOn.mpr ((ss.range (t+1)) ⟨by omega,ss.room⟩).1),ty]
    exact (ss.move t le_rfl ss.room).2.2
  have base : (entry C t).F false false false = ((Y.s t).width:ℤ) := by
    rw [hl.reading _ ti,Cube.base_patch,Cube.w,l.start]
  have less (a b : Bool) :
      (entry C t).F a false b < ((Y.s t).width:ℤ) + 11*v t ∧
      (entry C t).F a false b < (W.length:ℤ) + 11*v t := by
    rw [ss.edge_flat_zero il hl eq prev early wide wide']
    constructor
    · have h := hl.equal_edge ti true p false false b false
      simp only [Descending.site,↓reduceIte,base,ty] at h
      omega
    rw [hl.reading _ ti]
    exact_mod_cast ss.right_gain l le_rfl ss.room b
  have bound := mul_le_mul_of_nonneg_right (show 148 ≤ (n:ℤ)-44 by omega) (Int.natCast_nonneg (v t))
  unfold Incoming.MeanPeak at peak
  rw [ty] at peak
  rcases peak with ⟨r,h⟩|⟨a,h⟩
  · have := less true r
    have := less false r
    omega
  have := less a false
  have := less a true
  omega


theorem edge_margin_size (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 192 ≤ n) (eq : Y.w = F++ten W++G) (enough : t+2 ≤ u)
    (prev : On K (t-1)) (prior : (Y.s (t-1)).start ≤ F.length) (loud : ¬Descending.silent C (t-1) true)
    (ne : Incoming.atSite C t true ≠ Incoming.atSite C (t+1) true)
    (peak : Incoming.MeanPeak C n t) :
    (Y.s t).start-F.length < W.length-(Y.s t).width+marginSize (Y.s t).width W.length (v t) := by
  unfold marginSize
  split
  · exact ss.edge_margin il hl tl (by omega) eq enough prev prior loud ne
  rename_i low
  by_contra! high
  have wide : F.length+21*v t ≤ (Y.s t).start := by have := ss.first.2.1;omega
  have wide' : F.length+W.length+21*v t ≤ (Y.s t).stop := by unfold Span.stop;omega
  have late : F.length+11*v t ≤ (Y.s (t-1)).stop :=
    le_of_not_gt fun e => low (ss.mean_edge_big il hl lb eq prev e wide wide' peak)
  obtain ⟨stop,per⟩ := ss.edge_stop il hl eq prev prior late wide wide'
  obtain ⟨q,Z,B,f,base,iz,_,_⟩ := l.reversed_chart il (by omega)
  exact ne (ss.edge_cell hl f base eq prev per enough (by omega) stop)

end StrictShift
end Burnside253.Paths.Track
