-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneEdgeLink
import Burnside253.MirrorInit
import Burnside253.NextShiftBlock
import Burnside253.AxisPrefix
import Burnside253.NextBudgetEdgeStop

/-! The one-phase left margin. The preceding interval may start outside
the tenth power. Only its right end and the phase at that end are used. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {f : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}
local notation "cv" => T.toTower.cls k

namespace StrictShift
variable (ss : StrictShift Y v K F.length W.length t u 1)
include ss

theorem prev_rev
    (base : Reflected K v v' Y Y') (eq : Y.w = F++ten W++G)
    (prev : On K (t-1)) (per : v (t-1) = v t)
    (late : F.length+v t ≤ (Y.s (t-1)).stop)
    (stop : (Y.s (t-1)).stop+W.length = (Y.s t).stop) :
    Y'.phase v' (K+1-(t-1)) = Y'.phase v' (K+1-t) ∧
    cv (Y'.pre (K+1-t)) =
      (cv Y.w)⁻¹*cv (F++W++invRev F)*cv Y.w*cv (Y'.pre (K+1-(t-1))) := by
  have cap := ss.first.2.2
  have eq' : Y'.w = invRev G ++ (List.replicate 10 (invRev W)).flatten ++ invRev F := by
    simp only [base.word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  let d := F.length + 10*W.length - (Y.s t).stop
  have st : (Y'.s (K+1-t)).start = (invRev G).length+d := by
    rw [base.start ss.first.1,FreeGroup.invRev_length]
    unfold d
    omega
  have st' : (Y'.s (K+1-(t-1))).start = (invRev G).length+(d+(invRev W).length) := by
    rw [base.start prev,FreeGroup.invRev_length,FreeGroup.invRev_length]
    unfold d
    omega
  constructor
  · rw [Config.phase,Config.phase,st,st',base.period _ prev,base.period _ ss.first.1,per]
    exact (block_window eq' (by rw [FreeGroup.invRev_length];unfold d;omega)).symm
  rw [Config.pre,Config.pre,st,st',block_class T eq' (by rw [FreeGroup.invRev_length];unfold d;omega)]
  simp only [eq,ten,Tower.cls_append,Tower.cls_invRev,Tower.cls_pow]
  group

theorem edge_cell (hl : Records l C) (f : Cube T (withRoots T) one K v' Y')
    (base : Reflected K v v' Y Y') (eq : Y.w = F++ten W++G)
    (prev : On K (t-1)) (per : v (t-1) = v t) (enough : t+2 ≤ u)
    (late : F.length+v t ≤ (Y.s (t-1)).stop)
    (stop : (Y.s (t-1)).stop+W.length = (Y.s t).stop) :
    Incoming.atSite C t true = Incoming.atSite C (t+1) true := by
  obtain ⟨h₀,e₀⟩ := ss.prev_rev (T:=T) base eq prev per late stop
  have mid (j : ℕ) (lo : t ≤ j) (hi : j+1 ≤ u) :
      Y.phase v j = Y.phase v (j+1) ∧
      cv (Y.pre (j+1)) = cv (F++W++invRev F)*cv (Y.pre j) := by
    obtain ⟨st,_,p₁⟩ := ss.move j lo hi
    have a := ((ss.range j) ⟨lo,by omega⟩).2.1
    obtain ⟨on,_,b⟩ := (ss.range _) ⟨by omega,hi⟩
    have big := (l.pin_start.bar _ on).large
    unfold Span.stop at b
    exact Y.vertex_period T (q:=10) (z:=(Y.s j).start-F.length) eq
      (by omega) (by omega) p₁.symm (by omega)
  obtain ⟨h₁,e₁⟩ := mid t le_rfl (by omega)
  obtain ⟨h₂,e₂⟩ := mid (t+1) (by omega) enough
  have hi := ss.first.1
  have hj := ((ss.range (t+1)) ⟨by omega,by omega⟩).1
  have hk := ((ss.range (t+2)) ⟨by omega,enough⟩).1
  have data (a b c : Bool) :
      l.w (Cube.patch t a b c) t = l.w (Cube.patch (t+1) a b c) (t+1) ∧
      (l.mark (Cube.patch t a b c) t 87 ↔ l.mark (Cube.patch (t+1) a b c) (t+1) 87) := by
    have key := l.edge_width f base (z:=cv (F++W++invRev F)) prev (x:=Cube.patch t a b c)
      (y:=Cube.patch (t+1) a b c)
    rw [Nat.sub_add_cancel hi.1,show t-1+2=t+1 by have := hi.1; omega,
      show t-1+3=t+2 by have := hi.1; omega] at key
    exact key hi hj hk h₀ e₀ h₁ e₁ h₂ e₂ per (by simp [Cube.patch,show t-1 ≠ t by have := hi.1;omega])
      (by simp [Cube.patch]) (by simp [Cube.patch,show t+1 ≠ t-1 by omega])
  have Fsame (a b c) : (entry C t).F a b c = (entry C (t+1)).F a b c := by
    rw [hl.reading _ (hl.isOn.mpr hi),hl.reading _ (hl.isOn.mpr hj),(data a b c).1]
  have tags (a b c) : (entry C t).tag a b c = (entry C (t+1)).tag a b c := by
    apply Bool.eq_iff_iff.mpr
    rw [hl.tags _ (hl.isOn.mpr hi),hl.tags _ (hl.isOn.mpr hj),(data a b c).2]
  have pay : (Incoming.paySite C t true).F = (Incoming.paySite C (t+1) true).F := by
    funext a b c
    rw [Incoming.pay_as (hl.eligible hl.force_valid (hl.isOn.mpr hi)),
      Incoming.pay_as (hl.eligible hl.force_valid (hl.isOn.mpr hj))]
    simp only [Incoming.proposed,Descending.site,Descending.orientedTag,↓reduceIte,Fsame,tags,
      hl.boost _ (hl.isOn.mpr hi),hl.boost _ (hl.isOn.mpr hj),
      hl.period _ (hl.isOn.mpr hi),hl.period _ (hl.isOn.mpr hj),(ss.move t le_rfl (by omega)).2.2]
  change Incoming.Cell.mk (Adaptive.Site.mk (entry C t).p (entry C (t+1)).p (Incoming.paySite C t true).F)
    (entry C (t-1)).p = Incoming.Cell.mk (Adaptive.Site.mk (entry C (t+1)).p (entry C (t+2)).p
    (Incoming.paySite C (t+1) true).F) (entry C t).p
  rw [pay,hl.period _ (hl.isOn.mpr hi),hl.period _ (hl.isOn.mpr hj),
    hl.period _ (hl.isOn.mpr hk),hl.period _ (hl.isOn.mpr prev),per,
    (ss.move (t+1) (by omega) enough).2.2,(ss.move t le_rfl (by omega)).2.2]


theorem edge_margin (il : Index (nextRoots T one) K v Y) (hl : Records l C)
    (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 144 ≤ n) (eq : Y.w = F++ten W++G) (enough : t+2 ≤ u)
    (prev : On K (t-1)) (prior : (Y.s (t-1)).start ≤ F.length) (loud : ¬Descending.silent C (t-1) true)
    (ne : Incoming.atSite C t true ≠ Incoming.atSite C (t+1) true) :
    (Y.s t).start-F.length < (W.length-(Y.s t).width)+31*v t := by
  by_contra! high
  have wide : F.length+31*v t ≤ (Y.s t).start := by have := ss.first.2.1;omega
  have wide' : F.length+W.length+31*v t ≤ (Y.s t).stop := by unfold Span.stop;omega
  have late : F.length+11*v t ≤ (Y.s (t-1)).stop :=
    le_of_not_gt fun e => loud (ss.edge_silent il hl eq prev e wide wide')
  obtain ⟨stop,per⟩ := ss.edge_stop il hl eq prev prior late (by omega) (by omega)
  obtain ⟨q,Z,B,f,base,iz,_,_⟩ := l.reversed_chart il (by omega)
  exact ne (ss.edge_cell hl f base eq prev per enough (by omega) stop)

end StrictShift
end Burnside253.Paths.Track
