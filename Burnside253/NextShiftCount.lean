-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextShiftBlock

/-! A single phase gives eight occurrences. At least two phases
force nine occurrences of every phase. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

namespace StrictShift
variable (s : StrictShift X p N L.length a.length t u r)
include s

theorem advance (l : t ≤ j) (d : j ≤ u) (b : ℕ)
    (en : (X.s j).stop+b*a.length < L.length+10*a.length) :
    j+b*r ≤ u ∧ (X.s (j+b*r)).stop = (X.s j).stop+b*a.length := by
  induction b with
  | zero => simpa
  | succ b ih =>
    rw [Nat.succ_mul] at en
    obtain ⟨h,e⟩ := ih (by omega)
    have enough := s.enough _ (by omega) h (by omega)
    obtain ⟨st,w,_⟩ := s.move _ (by omega) enough
    rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc]
    refine ⟨enough,?_⟩
    unfold Span.stop at e ⊢
    omega

variable (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : X.w ∈ T.Can k) (ex : X.w = L++ten a++R)
include ix ha old ex

theorem eight : t+7*r ≤ u := by
  have b := s.first
  have stop := ix.stop_in_power (d:=10) (z:=a.length) ha old ⟨L,R,ex.symm⟩ ex
    b.1 s.lo (by omega)
  exact (s.advance le_rfl ((Nat.le_add_right t r).trans s.room) 7 (by omega)).1

theorem nine (many : 2 ≤ r) : t+9*r ≤ u+1 := by
  let j := t+r-1
  have left : t ≤ j := by unfold j;omega
  have mid : j < t+r := by unfold j;omega
  have right := mid.le.trans s.room
  have b := (s.range j) ⟨left,right⟩
  have lo := b.2.1
  have en := b.2.2
  have early := s.early j left mid
  have cap := ix.stop_in_power (d:=10) (z:=a.length) ha old ⟨L,R,ex.symm⟩ ex
    b.1 early (by omega)
  have nxt := s.enough _ left right (by omega)
  have after := ((s.range (j+r)) ⟨by omega,nxt⟩).1
  have bet := ((s.range (j+1)) ⟨by omega,by omega⟩).1
  have gap := ix.gap31 b.1 bet after (by omega) (by omega)
  have mov := (s.move j left nxt).1
  have extra := (s.advance left right 8 (by omega)).1
  unfold j at extra
  omega

end StrictShift

end Burnside253.Paths.Track
