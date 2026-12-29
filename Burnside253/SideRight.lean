-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideLeft
import Burnside253.SideFaceMirror

/-! Simultaneous bounds for the two fixed operands. Reversing the
entire diagram also reverses the phase and the two partial states. -/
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

open FreeGroup (invRev)

theorem reverse_stream (st : Stream32 T hn W) : Stream32 T hn (invRev W) := by
  intro b root P pw pa long mark
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st (sel.inverse le_rfl) rev (fracPower_invRev pa)
  apply short (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact long)
  have bar : Bar (nextRoots T hn) P b.length ⟨0,P.length⟩ := by
    obtain ⟨x,cx,px,r,_⟩ := mark
    exact Bar.of_long (by dsimp;omega) cx px r
  have mir := mark.mirror (by decide) (bar.mirror (D:=withRoots T) rfl)
  simpa only [FreeGroup.invRev_length,Span.reflect,Span.stop,zero_add,tsub_self] using mir

theorem reverse_rigid (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r)) :
    Rigid (nextRoots T hn) ((invRev W).rotate (W.length-r)) := by
  have rev : (invRev W).rotate (W.length-r) = invRev (W.rotate r) := by
    rw [List.rotate_eq_drop_append_take phase,FreeGroup.invRev_append]
    have split : invRev W = invRev (W.drop r) ++ invRev (W.take r) := by
      rw [←FreeGroup.invRev_append,List.take_append_drop]
    have size : W.length-r = (invRev (W.drop r)).length := by
      rw [FreeGroup.invRev_length,List.length_drop]
    rw [split,size,List.rotate_append_length_eq]
  rw [rev]
  constructor
  · obtain ⟨b,hb,P,Q,eq⟩ := rigid.separator
    have sel : Selection.Root T k b := hb
    refine ⟨_,sel.inverse le_rfl,invRev Q,invRev P,?_⟩
    simp only [←eq,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  intro b hb rd
  have sel : Selection.Root T k b := hb
  have pw := fracPower_invRev rd
  rw [FreeGroup.invRev_invRev] at pw
  exact rigid.blocked _ (sel.inverse le_rfl) pw

end Burnside253.Paths.Track
