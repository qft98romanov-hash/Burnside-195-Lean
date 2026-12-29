-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextOneEdgeMargin

/-! Reflection of the one-phase strict block and its short margin. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}

theorem StrictShift.mirror_one (ss : StrictShift Y v K F.length W.length t u 1)
    (eq : Y.w = F++ten W++G) (base : Reflected K v v' Y Y')
    (ord : Ordered (nextRoots T one) K v Y) :
    StrictShift Y' v' K (invRev G).length (invRev W).length (K+1-u) (K+1-t) 1 := by
  have st := ss.first.1.1
  have en := ss.last.1.2
  have room := ss.room
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have lo : (Y'.s (K+1-u)).start ≤ (invRev G).length+(invRev W).length := by
    rw [base.start ss.last.1,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := ss.hi
    omega
  have hi : (invRev G).length+10*(invRev W).length ≤
      (Y'.s (K+1-t)).stop+(invRev W).length := by
    rw [base.stop ss.first.1 (ord.bar _ ss.first.1).bound,
      FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := ss.lo
    omega
  refine ⟨⟨ss.mirror_inside eq base le_rfl (by omega),ss.mirror_inside eq base (by omega) le_rfl,
    ?_,lo,hi⟩,by decide,by omega,?_,?_,?_⟩
  · exact fun _ h => ss.mirror_inside eq base h.1 h.2
  · intro j left right
    let b := K+1-(j+1)
    have bt : t ≤ b := by unfold b;omega
    have bu : b+1 ≤ u := by unfold b;omega
    have a := ((ss.range b) ⟨bt,by omega⟩).1
    have c := ((ss.range (b+1)) ⟨by omega,bu⟩).1
    obtain ⟨s,w,p⟩ := ss.move b bt bu
    rw [show j+1=K+1-b by unfold b;omega,show j=K+1-(b+1) by unfold b;omega]
    rw [base.start a,base.start c,base.width a,base.width c,base.period _ a,base.period _ c,
      FreeGroup.invRev_length]
    have bd := (ord.bar _ c).bound
    unfold Span.stop at bd ⊢
    exact ⟨by omega,w.symm,p.symm⟩
  · intro j _ h small
    rcases h.eq_or_lt with rfl|lt
    · omega
    · exact lt


  · intro j l r
    obtain rfl : j = K+1-u := by omega
    exact lo

end Burnside253.Paths.Track
