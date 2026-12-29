import Burnside253.Redirect
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideBound
import Burnside253.SideFaceRigid
import Burnside253.ClearKeepArm

/-! Conversion of the bound on a single face to a bound on an operand. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T (withRoots T) hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}
variable {s : ℕ}

theorem Records.directed_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  let S := active N (Incoming.solve A n)
  let B := S.filter (· ≤ j)
  by_cases exists' : B.Nonempty
  · let i := B.max' exists'
    obtain ⟨bit,ij⟩ := Finset.mem_filter.mp (B.max'_mem exists')
    have last : ∀ u ∈ S, u ≤ j → u ≤ i :=
      fun u hu le => Finset.le_max' _ u (Finset.mem_filter.mpr ⟨hu,le⟩)
    let Y := g.v (Incoming.solve A n)
    have len : Y.w.length = F.length+10*W.length+G.length := by
      rw [show Y.w = _ from eq,List.length_append,List.length_append,ten,length_flatten_replicate]
    have cells : Cells Y.w (W.rotate r) (shifts F W r pos) := by
      rw [show Y.w = _ from eq];exact nine_shifts F G W pos phase
    obtain ⟨x,a,cx,la,ha,ra⟩ := cells.pin rigid (i:=1) (by simp [shifts])
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
    obtain ⟨y,b,cy,lb,hb,rb⟩ := cells.pin rigid (i:=7) (by simp [shifts])
      (by simp only [Grid.hi,Grid.lo,shifts];omega)
    simp only [Grid.hi,Grid.lo,shifts] at la ha lb hb
    have first : ClearGate (nextRoots T hn) Y.w a (a+10*x.p) := ⟨x,cx,rfl,ra⟩
    have second : ClearGate (nextRoots T hn) Y.w b (b+10*y.p) := ⟨y,cy,rfl,rb⟩
    have left : (Y.s i).stop ≤ a := (early i bit ij).le.trans (by omega)
    have right : ∀ u ∈ S, i < u → b+10*y.p ≤ (Y.s u).start := by
      intro u hu iu
      exact le_trans (by omega) (late u hu (lt_of_not_ge (fun le => iu.not_ge (last _ hu le)))).le
    obtain ⟨σ,c,π,face,cut,exact₀,offset⟩ :=
      cp.left_face bit first second left (by omega) right ij last
    have := y.pos
    exact h.face_bound ix tg fixed pre src bit face exact₀.single stream eq pos phase rigid
      (by omega) (by omega) (by omega) offset
  have miss : ∀ i ∈ S, j < i :=
    fun i hi => lt_of_not_ge (fun le => exists' ⟨i,Finset.mem_filter.mpr ⟨hi,le⟩⟩)
  have small := cp.toClearCopy.no_previous miss src ml (by omega)
  have := cp.first miss
  exact ⟨by omega,fun _ => by omega⟩

theorem Records.side_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve A n)).w U F)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  obtain ⟨M,q,H,B,u,iy,word,hf,tf,front,v,_,out,copy,pairs⟩ := h.redirect ix tg cp
  rw [←word] at src
  rw [←out] at eq ml
  refine hf.directed_left iy tf fixed pre src stream eq ml pos phase rigid copy ?_ ?_
  · intro l hl le
    obtain ⟨a,ha,order,same⟩ := pairs l hl
    rw [←same]
    exact early _ ha (order.mpr le)
  intro l hl lt
  obtain ⟨a,ha,order,same⟩ := pairs l hl
  rw [←same]
  exact late _ ha (by omega)

end Burnside253.Paths.Track
