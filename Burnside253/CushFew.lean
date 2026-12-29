-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CushSharp
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u a b c r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {L E R U M V F G X Z W P Q : Wd m}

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
    (ss : CushBand T Y v K F.length G.length C t u r)
include h ix tg ct il hl tl lb prep word left right pre suf ml mr ss

theorem absent_cushion [Burnside253.Paths.Hub.Stable T] [Forward ix U.length] [Backward ix V.length] (core : ∀ z, t < z → z < u → Essential (nextRoots T one) Y.w (v z) (Y.s z)) (mix : Mix T ∨ 211 ≤ n) (len : t+6*r+5 ≤ u) (room : t+2*r+13 ≤ u) : False := by
  have hr := ss.block.pos
  have valid (j) (lo : t ≤ j) (hi : j ≤ u) := ss.on j lo hi
  have near : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+3*r+1) (u-(3*r+1)) := by
    intro i j q lo hi
    exact (h.central_cushion ix tg ct il hl tl (by omega) prep word left right pre suf ml mr ss
      q lo (by omega)).2.2.1
  obtain ⟨c,lo,hi,miss⟩ := ct.miss_four il ix word prep.seam
    (valid (t+3*r+1) (by omega) (by omega)) (valid (u-(3*r+1)) (by omega) (by omega)) near (by omega)
  have short : Centered O N K (g.v (Incoming.solve A n)) Y U M (t+r+1) (u-(r+1)) := by
    intro i j q lo' hi'
    exact (h.sharp_cushion ix tg ct il hl tl lb prep word left right pre suf ml mr ss miss (by omega) (by omega) ⟨by omega,by omega⟩ q lo' (by omega)).2.2.1
  have fitL := (TailChart.fixed_strip (by omega) left).2.infix (prep.left.trans pre).isInfix
  have fitR := (TailChart.fixed_strip (by omega) right).2.infix (prep.right.trans suf).isInfix
  rw [← nextRoots_eq T (withRoots T) one rfl] at fitL fitR
  have cut := ct.no_twelve il ix word prep.seam
    (valid (t+r+1) (by omega) (by omega)) (valid (u-(r+1)) (by omega) (by omega)) short (fun z lt gt => core z (by omega) (by omega)) h (h.pin_contact ix tg mix (by omega) left right (prep.left.trans pre) (prep.right.trans suf) word) fitL fitR
  omega


#print axioms absent_cushion

end Records
end Burnside253.Paths.Track
