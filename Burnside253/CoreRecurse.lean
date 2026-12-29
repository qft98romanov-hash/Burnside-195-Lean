-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreShield

/-! Remove the last active site on the right, or the first on the
left. All remaining active sites are still shielded. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k N i j r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {s : Finset ℕ}
    {O A B : Config m} {M K : Span} {x : State}

structure Bracketed (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ)
    (A : Config m) (M : Span) : Prop where
  left : ∀ i, i ∈ s → i ≤ j → Rail F A.w (A.s i) M
  right : ∀ i, i ∈ s → j < i → Rail F A.w M (A.s i)

theorem Bracketed.right_step (g : Cube T D hn N p O)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 47)
    (act : i ∈ active N x) (last : ∀ u ∈ active N x, u ≤ i) (lt : j < i)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x)) :
    Bracketed (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) M := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  have post : M.start < ((g.v x).s i).start := by
    obtain ⟨_,_,_,l,u,_⟩ := buf.right i act lt
    exact l.trans u
  constructor
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have on := (mem_active.mp hu.2).1
    exact (buf.left u hu.2 l).earlier sel e.side h post (e.left u on (by omega)).same
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    have ui := (last u hu.2).lt_of_ne hu.1
    have on := (mem_active.mp hu.2).1
    have near : On N (i-1) := ⟨by have := on.1;omega,by have := hi.2;omega⟩
    have ne : i-1 < i := by omega
    have mid := va.bar _ near
    have room := va.reserve.right_guard va.toOrdered near hi (by simp) (by omega)
    have le : ((g.v x).s u).start ≤ ((g.v (Function.update x i false)).s (i-1)).start := by
      rw [(e.left _ near ne).same]
      rcases (show u ≤ i-1 by omega).eq_or_lt with rfl|lt
      · exact le_rfl
      exact (vb.lt _ _ on near lt).le
    exact (buf.right u hu.2 l).before sel e.side mid room le
      (va.lt _ _ near hi ne) (vb.lt _ _ on hi ui) (e.left _ on ui).same

theorem Bracketed.left_step (g : Cube T D hn N p O)
    (buf : Bracketed (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 47)
    (act : i ∈ active N x) (first : ∀ u ∈ active N x, i ≤ u)
    (only : ∀ u ∈ active N x, u ≤ j)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x))
    (back : Bar (nextRoots T hn) (g.v (Function.update x i false)).w r K)
    (same : K.reflect (g.v (Function.update x i false)).w.length =
      M.reflect (g.v x).w.length) :
    Bracketed (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) K := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  constructor
  swap
  · intro u hu l
    rw [active_minus,Finset.mem_erase] at hu
    exact (l.not_ge (only _ hu.2)).elim
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have iu := (first u hu.2).lt_of_ne hu.1.symm
  have on := (mem_active.mp hu.2).1
  have near : On N (i+1) := ⟨Nat.succ_pos _,by have := on.2;omega⟩
  have mid := (va.bar _ near).mirror sel
  have room := va.reserve.left_guard va.toOrdered near hi (by simp) rfl
  have room' : 21*p (i+1) + (((g.v (Function.update x i false)).s (i+1)).reflect
      (g.v (Function.update x i false)).w.length).contact
      (((g.v (Function.update x i false)).s i).reflect
      (g.v (Function.update x i false)).w.length) ≤ ((g.v (Function.update x i false)).s (i+1)).width ∨
      Marked (nextRoots T hn) (invRev (g.v (Function.update x i false)).w)
        (p (i+1)) (((g.v (Function.update x i false)).s (i+1)).reflect
          (g.v (Function.update x i false)).w.length) 30 := by
    rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ near).bound]
    exact room.imp id (fun c => c.mirror (by decide) mid)
  have le : (((g.v x).s u).reflect (g.v x).w.length).start ≤
      (((g.v (Function.update x i false)).s (i+1)).reflect
        (g.v (Function.update x i false)).w.length).start := by
    rw [Front.same (e.right _ near (by omega))]
    rcases (show i+1 ≤ u by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((reflect_lt (vb.bar _ near) (vb.bar _ on)).mpr (vb.lt _ _ near on lt)).le
  have prev := (buf.left u hu.2 l).mirror sel (vb.bar _ on) (h.bar (by decide))
  have old := prev.before sel (e.side.mirror sel) mid room' le
    ((reflect_lt (va.bar _ hi) (va.bar _ near)).mpr (va.lt _ _ hi near (Nat.lt_succ_self _)))
    ((reflect_lt (vb.bar _ hi) (vb.bar _ on)).mpr (vb.lt _ _ hi on iu))
    (Front.same (e.right _ on iu))
  rw [←same] at old
  have recover := old.mirror sel (back.mirror sel) ((va.bar _ on).mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound,
    Span.refl_twice (va.bar _ on).bound] at recover

end Burnside253.Paths.Track.Cut49
