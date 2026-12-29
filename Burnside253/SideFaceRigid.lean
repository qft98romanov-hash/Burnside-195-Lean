-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceLength

/-! A rigid shift blocks both external images already at the first
and last cells. The guards in cells 1 and 7 (numbered from zero) leave
all five cells numbered 2 through 6, with their two outside letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State)
open FreeGroup (invRev)
variable {m n k N a b c d i j r s t u v w q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {S : Finset ℕ} {F G W Z : Wd m}

namespace Cube
variable (g : Cube T D one N p O)


theorem strong_copy (hj : j ≤ N)
    (firstGate : ClearGate (nextRoots T one) (g.v x).w a c)
    (mid : ClearGate (nextRoots T one) (g.v x).w u v)
    (lastGate : ClearGate (nextRoots T one) (g.v x).w (c+w) d)
    (before : c ≤ u) (after : v ≤ c+w)
    (left : ∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop ≤ a)
    (right : ∀ i ∈ active N x, j < i → d ≤ ((g.v x).s i).start) :
    ∃ s, StrongCopy g x j c w s := by
  have sum := g.face_balance hj firstGate mid lastGate before after left right
  have ab := firstGate.bounds.1
  have pos : 0 < c := by omega
  have bound := lastGate.bounds.1.trans_le lastGate.bounds.2
  have h := g.reach x
  obtain ⟨Y,hy,yb,pre,kl,kr,last⟩ := h.clear_right (j:=j) g.rules bound
    (fun i hi l => (left _ hi l).trans (by omega)) (fun i hi l => ⟨d,lastGate,right i hi l⟩)
  have keep : ∀ i ∈ (active N x).filter (· ≤ j),
      ∃ a, ClearGate (nextRoots T one) Y.w a c ∧ (Y.s i).stop ≤ a := by
    intro i hi
    obtain ⟨mem,le⟩ := Finset.mem_filter.mp hi
    exact ⟨a,firstGate.copy pre (by omega) yb,by rw [kl i mem le];exact left i mem le⟩
  obtain ⟨s,sp,sb,align,before,post,nil⟩ := hy.clear_left g.rules pos (by omega) keep
  have shift : s + (g.v (beforeIndex x j)).w.length = c + O.w.length := by
    rw [←active_beforeIndex] at hy
    rw [← hy.unique g.rules (g.reach _)]
    omega
  refine ⟨s,?_,shift,by omega⟩
  have suffix := Reach.clear_drop Y.w O.w pos sp (by omega) sb align post
  have first (front : ∀ i ∈ active N x, j < i) : O = Y ∧ s = c := by
    apply nil
    ext i
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun hi => (front i hi.1).not_ge hi.2
  refine ⟨pos,sp,bound,by omega,?_,?_,?_,fun e => (first e).2,?_,?_,?_⟩
  · intro u hu
    have e := congrArg (fun W => W[u]?) suffix
    simp only [List.getElem?_drop] at e
    exact (pre _ (by omega)).trans e
  · intro i hi ij
    exact before i (Finset.mem_filter.mpr ⟨hi,ij⟩)
  · intro i hi ji
    have late := kr i hi ji
    have eq := hy.clear_site g.rules h.clear_old (h.on _ hi)
      (fun _ mem => (Finset.mem_filter.mp mem).2.trans_lt ji) post (by omega) (by omega)
    have e := congrArg Span.stop eq
    have by' := (hy.valid.bar _ (h.on _ hi)).bound
    have bo := (h.clear_old.bar _ (h.on _ hi)).bound
    rw [Span.end_refl bo,Span.end_refl by'] at e
    unfold Span.stop at bo by'
    omega
  · intro back
    rwa [←last back]
  · intro front
    rw [congrArg Config.w (first front).1,(first front).2]
    apply List.ext_getElem?
    intro i
    by_cases small : i < c+w+1
    · rw [List.getElem?_take_of_lt small,List.getElem?_take_of_lt small,pre i small]
    · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
        List.getElem?_eq_none (by rw [List.length_take];omega)]
  · intro back
    rwa [←last back]
theorem rigid_strong (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j a b c d s, j ≤ N ∧
      ClearGate (nextRoots T one) (g.v x).w a b ∧
      ClearGate (nextRoots T one) (g.v x).w c d ∧
      F.length+r+W.length ≤ a ∧ b ≤ F.length+r+2*W.length ∧
      F.length+r+7*W.length ≤ c ∧ d ≤ F.length+r+8*W.length ∧
      (∀ i ∈ active N x, i ≤ j → ((g.v x).s i).stop < F.length+r+W.length) ∧
      (∀ i ∈ active N x, j < i → F.length+r+8*W.length < ((g.v x).s i).start) ∧
      StrongCopy g x j b (c-b) s := by
  obtain ⟨j,a,b,c,d,_,hj,first,last,lo,lo',hi,hi',early,late,_⟩ :=
    g.rigid_gates hp phase rigid eq none
  have cells := nine_shifts F G W hp phase
  unfold ten at eq
  rw [←eq] at cells
  have len : (g.v x).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,length_flatten_replicate]
  obtain ⟨y,u,cy,l,h,rd⟩ := cells.pin rigid (i:=4) (by simp [shifts])
    (by simp only [Grid.hi,Grid.lo,shifts];omega)
  simp only [Grid.hi,Grid.lo,shifts] at l h
  have mid : ClearGate (nextRoots T one) (g.v x).w u (u+10*y.p) := ⟨y,cy,rfl,rd⟩
  obtain ⟨s,cp⟩ := g.strong_copy (d:=d) (w:=c-b) hj first mid
    (by rw [Nat.add_sub_of_le (show b ≤ c by omega)];exact last)
    (by omega) (by omega) (fun i hi le => (early i hi le).le.trans lo)
    (fun i hi gt => hi'.trans (late i hi gt).le)
  exact ⟨j,a,b,c,d,s,hj,first,last,lo,lo',hi,hi',early,late,cp⟩

theorem rigid_strong_five (hp : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T one) (W.rotate r))
    (eq : (g.v x).w = F++ten W++G)
    (none : innerTurns N (g.v x) x F.length W.length = ∅) :
    ∃ j s, j ≤ N ∧ StrongCopy g x j
      (F.length+r+2*W.length) (5*W.length) s := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,_,_,cp⟩ := g.rigid_strong hp phase rigid eq none
  exact ⟨j,_,hj,cp.trim lo (by omega)⟩

end Cube
end Burnside253.Paths.Track
