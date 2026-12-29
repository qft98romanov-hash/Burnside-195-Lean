-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushShell
import Burnside253.HushCenter
import Burnside253.HushWings
import Burnside253.HushSplit
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

structure HushModel (g : Cube T (withRoots T) hn N p O) (x : ℕ → Bool)
    (P a Q U M V F : Wd m) : Prop where
  span : HushSpan T (g.v x).w P a Q
  word : O.w=U++M++V
  center : QuietCenter T hn M
  count : (g.unmarkedActive x).card ≤ 2
  early : F.length ≤ P.length+94*a.length
  late : P.length+92*a.length ≤ F.length
  left : ∀ {j l w s}, ClearCopy O (g.v x) (active N x) j l w s →
    P.length < l → l+7*a.length ≤ F.length → F.length ≤ l+w → U.length ≤ s+(F.length-l)
  right : ∀ {j l w s t}, ClearCopy O (g.v x) (active N x) j l w s →
    l ≤ t → P.length < t → t ≤ F.length+8*a.length → t+7*a.length ≤ l+w →
    l+w ≤ P.length+111*a.length → s+(t-l) ≤ U.length+M.length
  prior : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    U.length < (O.s (i+1)).start+31*p (i+1)
  next : ∀ {i}, i ∈ g.unmarkedActive x → i+1 ∈ g.unmarkedActive x →
    (O.s i).stop < U.length+M.length+31*p i

namespace HushModel
variable (h : HushModel g x P a Q U M V F)
include h

theorem middle :
    ∃ t ∈ active N x, P.length+60*a.length ≤ ((g.v x).s t).start ∧
      ((g.v x).s t).start < P.length+108*a.length := by
  by_contra! bad
  obtain ⟨j,l,w,s,cp,sl,el,sr,er⟩ := h.span.bypass bad
  have := h.early
  have := h.late
  have := h.span.root.1.length_pos
  have lo := h.left cp sl (by omega) (by omega)
  have hi := h.right (t:=F.length+6*a.length) cp (by omega) (by omega) (by omega) (by omega) er
  obtain ⟨X,fr,sub,len⟩ := h.span.pull (u:=6*a.length) cp h.word sl.le er
    (by omega) (by omega) lo hi
  have := h.span.cap h.center fr sub
  omega

theorem front (hn' : 195≤n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < P.length+108*a.length)
    (prev : ∀ j ∈ active N x, j<i → ((g.v x).s j).start ≤ P.length + 30*a.length)
    (rise : 2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start+3*a.length) :
    ((g.v x).s i).start < F.length+3*a.length := by
  have pos := h.span.root.1.length_pos
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have lock := h.span.protected_before hit late prev
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind) (.inl lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p i) hn'
  have tail := h.next ind ind'
  by_contra! gap
  obtain ⟨l,w,s,cp,sl,el,er,before,cut⟩ := h.span.wing_left hit late early prev (by omega)
  have := h.late
  have lo := h.left cp sl (by omega) (by omega)
  have bar := g.pin_start.bar _ on
  rw [h.word] at bar
  obtain ⟨A,B,C,e,free,_,st,_⟩ := h.center.visible bar (by unfold Span.stop at tail ⊢;omega)
  have eq : O.w=U++A++(B++C++V) := by rw [h.word,e];simp only [List.append_assoc]
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (u:=2*a.length) cp eq sl.le er
    (by omega) (by omega) lo (by omega)
  have := h.span.free_short (hn:=hn) (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem rear (hn' : 195≤n)
    (hit : i ∈ active N x) (other : i+1 ∈ active N x)
    (late : P.length+50*a.length ≤ ((g.v x).s i).start)
    (early : ((g.v x).s i).start < F.length+3*a.length)
    (rise : 2*((g.v x).s (i+1)).start < 2*((g.v x).s i).start+3*a.length) : False := by
  have pos := h.span.root.1.length_pos
  have up := h.early
  have on := (mem_active.mp hit).1
  have on' := (mem_active.mp other).1
  have ord := (g.valid x).lt _ _ on on' (by omega)
  have ind := h.span.unmarked hit (by omega) (by omega)
  have ind' := h.span.unmarked other (by omega) (by omega)
  have next := h.span.after h.count hit other (by omega) (by omega)
  have lock := h.span.protected_after other (by omega) next
  obtain ⟨width,_,size⟩ := g.endpoint_estimate (Cube.unmarked_short ind') (.inr lock)
  unfold Cube.w at width
  have big := Nat.mul_le_mul_right (p (i+1)) hn'
  have head := h.prior ind ind'
  obtain ⟨l,w,s,cp,sl,el,sr,er,cut⟩ := h.span.wing_right other (by omega) (by omega) next (by omega)
  have hi := h.right (t:=F.length+8*a.length) cp (by omega) (by omega) (by omega) (by omega) er
  have bar := g.pin_start.bar _ on'
  rw [h.word] at bar
  obtain ⟨A,B,C,e,_,free,_,st⟩ := h.center.visible bar (by unfold Span.stop at cut ⊢;omega)
  have eq : O.w=(U++A++B)++C++V := by rw [h.word,e];simp only [List.append_assoc]
  simp only [e,List.length_append] at hi
  obtain ⟨W,fr,sub,len⟩ := h.span.pull (t:=l) (u:=2*a.length) cp eq sl.le er le_rfl
    (by omega) (by simp only [List.length_append];omega) (by simp only [List.length_append];omega)
  have := h.span.free_short (hn:=hn) (fun _ hc occ => free _ hc (occ.trans sub)) fr
  omega

theorem impossible (hn' : 195 ≤ n) : False := by
  obtain ⟨t,med,low,up⟩ := h.middle
  obtain ⟨i,hit,late,early,prev⟩ := h.span.pick h.count med low up
  have := h.span.root.1.length_pos
  obtain ⟨other,rise⟩ := h.span.jump hit (by omega) (by omega) (h.span.protected_before hit late prev)
  exact h.rear hn' hit other late (h.front hn' hit other late early prev rise) rise

end HushModel
#print axioms HushModel.impossible
end Burnside253.Paths.WindowTurn
