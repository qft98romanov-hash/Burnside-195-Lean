-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextBudgetEdge

/-! An eleven-period contact identifies the preceding phase and its right blocker. -/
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



theorem edge_stop (il : Index (nextRoots T one) K v Y) (_hl : Records l C)
    (eq : Y.w = F++ten W++G) (prev : On K (t-1))
    (prior : (Y.s (t-1)).start ≤ F.length)
    (late : F.length+11*v t ≤ (Y.s (t-1)).stop)
    (wide : F.length+21*v t ≤ (Y.s t).start)
    (wide' : F.length+W.length+21*v t ≤ (Y.s t).stop) :
    (Y.s (t-1)).stop + W.length = (Y.s t).stop ∧ v (t-1) = v t := by
  have pos := ss.first.1.1
  have gap : F.length+21*v t ≤ F.length+W.length := wide.trans ss.lo
  have lo := ss.lo
  have hi := ss.first.2.2
  have shift (j : ℕ) (left : F.length ≤ j) (right : j+W.length < F.length+10*W.length) :
      Y.w[j]? = Y.w[j+W.length]? := by
    have e := block_letter (q:=10) (z:=j-F.length) eq (by omega)
    rwa [show F.length+(j-F.length)=j by omega,
        show F.length+(j-F.length+W.length)=j+W.length by omega] at e
  obtain ⟨_,x,cx,px,run⟩ := l.pin_start.bar _ ss.first.1
  obtain ⟨_,y,cy,py,old⟩ := l.pin_start.bar _ prev
  obtain ⟨z,cz,pz,align⟩ := (nextRoots T one).translate cx W.length 0
  have phase (j : ℕ) : z.letter j = x.letter (j+W.length) := by
    simpa only [Nat.zero_add,Nat.add_comm W.length] using align j
  have mt : Match z y F.length (11*v t) := by
    intro j left right
    apply Option.some.inj
    rw [phase,←old.at_pos j (by omega) (by omega),shift j left (by omega)]
    exact (run.at_pos _ (by omega) (by omega)).symm
  have same : z = y := by
    by_contra ne
    have := (overlap cz cy ne mt).1
    omega
  subst z
  refine ⟨?_,by omega⟩
  rcases lt_trichotomy ((Y.s (t-1)).stop+W.length) (Y.s t).stop with lt|eq|gt
  · apply False.elim
    apply old.right
    rw [shift _ (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) lt
  · exact eq
  · let j := (Y.s t).stop-W.length
    have endp : j+W.length = (Y.s t).stop := by unfold j; omega
    apply False.elim
    apply run.right
    rw [←endp,←shift _ (by omega) (by omega),←phase]
    exact old.at_pos _ (by omega) (by omega)

end StrictShift
end Burnside253.Paths.Track
