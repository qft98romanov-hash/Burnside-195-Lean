-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextReflect
import Burnside253.NextShiftCount
import Burnside253.NextBoundInner

/-! Removing the first and last 3r+1 places in the full strict
interval leaves at most three places with a source. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W : Wd m}

namespace Records
variable (h : Records g A)
    (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (hl : Records l C) (tl : ∀ j, live C j → (entry C j).tie = l.priority listCode j)
    (lb : 195 ≤ n)
    (prep : Prepared T one L E R U M V Y.w) (word : O.w = U++M++V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft Y.w L F) (mr : ¬ ReachesRight Y.w R G)
    (eq : Y.w = F++ten W++G) (ss : StrictShift Y v K F.length W.length t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr eq ss

theorem central [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (last : MatchSites N K (g.v (Incoming.solve A n)) Y i c)
    (late : t+3*r+1 ≤ c) (early : c+3*r+1 ≤ u) :
    U.length < (O.s i).start + 42*p i ∧
    (O.s i).stop < U.length+M.length+42*p i ∧
    Meets U M (O.s i) ∧ (O.s i).width < 115*p i := by
  obtain ⟨v',Y',C',l',base,il',hl',tl'⟩ := l.reversed_chart il (by omega)
  have per := ss.block eq hl tl
  have back := ss.mirror_block eq base hl' tl'
  have lo := ss.first.1.1
  have hi := ss.last.1.2
  have short := last.2.1.2
  have before := (ss.mirror_inside eq base (j:=K+1-u) le_rfl (by omega)).2.1
  rw [FreeGroup.invRev_length] at before
  have reduce {B : Chain} {d e : ℕ} (b : Incoming.Repeated B d e r)
      (len : d+3*r+1 ≤ e) : Incoming.Repeated B d (d+3*r+1) r :=
    ⟨b.start,b.pos,fun _ l q => b.per _ l (q.trans len),fun _ l q => b.eq _ l (q.trans_le len)⟩
  exact h.inner_source_tight ix tg ct il hl il' hl' base lb prep word left
    (fixed_rev146 (by omega) right) pre suf ml mr ss.first.1 ss.first.2.1.le
    ss.last.1.reverse before.le (reduce per (by omega)) (reduce back (by omega)) last late (by omega)

end Records
end Burnside253.Paths.Track

