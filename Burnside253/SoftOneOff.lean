import Burnside253.SoftOneClip
import Burnside253.SoftRawList
-- SPDX-License-Identifier: GPL-3.0-only

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}

open Cube (patch)
variable {z N' : ℕ}
/-- A clipped return forces every earlier bit off. This includes
the active site selected at the left margin. -/
theorem OneReturn.off [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U O.w (mark.sheet F.length) F.length c π L d b)
    (sl : GridSlice O.w R c π L) (eq : R=F++ten W++G)
    (ix : Index (nextRoots T one) N p O) [fw : Directed ix] (hg : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (clip : c=F.length)
    (pre : U <+: X) (src : U <+: O.w)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length)
    (on : On N z) (prev : (O.s z).start < π) : Incoming.solve A n z = false := by
  obtain ⟨N',p',O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre h
  obtain ⟨u,K,v,Y,R',C,zu,pair,flat,ready,init,large,gap,_,Q,w,rt,gate,early,le,late⟩ :=
    h.pair (g:=g) (f:=f) sl eq ix iy clip on prev pre src st hi
  exact hg.return_clipped hf ix iy tg tf test pair ready init (by omega) flat rt gate early late
    (gap.mono le le_rfl le_rfl) (by decide) on.1 zu

theorem OneReturn.no_clip [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (fixed : X ∈ Decided.fixedWords T)
    (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length)
    (clip : c=F.length) : False := by
  obtain ⟨N,p,O,A,g,rfl,rfl,ix,fw,hg,tg,z,active,f,u,s,v,face,_,_,_,shift,_⟩ := reg
  obtain ⟨on,bit⟩ := mem_active.mp active
  have prev : (O.s z).start < π := by
    have endp := face.old
    have size := ix.width_lower on
    have pos := (g.pin_start.bar _ on).pos
    unfold Span.stop at endp
    omega
  have bad := h.off sl eq ix hg tg fixed clip pre src st hi on prev
  exact Bool.noConfusion (bad.symm.trans bit)

theorem OneReturn.full [Burnside253.Paths.Hub.Stable T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (fixed : X ∈ Decided.fixedWords T)
    (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) :
    BothSplits (mark.sheet F.length) F.length b c ∧ (mark.sheet F.length).whole c d = 0 := by
  rcases h.receives with full|⟨clip,_⟩
  · exact full
  exact (h.no_clip reg sl eq fixed pre src st hi clip).elim

end Burnside253.Paths.Track
