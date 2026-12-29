-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArmRun
import Burnside253.ClearKeepArm
import Burnside253.ClearNone

/-! Close both window reductions starting only from the stream bound
of 52 periods and a missed power in a prepared product. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Track
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U V W X Z M : Wd m}

theorem Hub.Stream32.short {y : Line (Fin m × Bool)} {a b : ℕ}
    (stream : Stream32 T one W) (eq : X = F++ten W++G)
    (cy : (nextRoots T one).family.current y) (rd : Reads X y a b)
    (lo : F.length ≤ a) (hi : b ≤ F.length+10*W.length) :
    b ≤ a+31*y.p := by
  apply Nat.le_of_lt_succ
  exact stream_short_of (cost:=fun p => 31*p+1)
    (by intro v h P pw pv; exact Nat.lt_succ_of_le (stream.width h pw pv)) eq cy rd lo hi

theorem Hub.Stream53.inner {x : Descending.State}
    (stream : Stream53 T one W) (eq : (g.v x).w = F++ten W++G) :
    innerTurns N (g.v x) x F.length W.length ⊆ g.shortActive x := by
  intro i hit
  obtain ⟨⟨on,lo,hi⟩,bit⟩ := mem_innerTurns.mp hit
  refine Cube.mem_shortActive.mpr ⟨⟨on,bit⟩,lt_of_not_ge fun big => ?_⟩
  have full := Marked.of_long (j:=50) ((g.valid x).bar _ on) big
  obtain ⟨q,mq,_,sp⟩ := (rich_iff_mark.mpr (full.weaken (d:=3))).hit
  rw [sp] at lo hi
  have e : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
  change (Square.span q).stop < _ at hi
  rw [e] at hi
  exact stream.2 eq q mq lo hi
end Burnside253.Paths
