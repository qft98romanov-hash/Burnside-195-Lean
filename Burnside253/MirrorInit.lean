-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Mirror49
import Burnside253.HubComputed

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}

theorem initial_any (lb : 144 ≤ n) (hx : Flexible T hn O.w)
    (ix : Index (nextRoots T hn) N p O) (ord : Ordered (nextRoots T hn) N p O) :
    Valid T hn N p ∅ O := by
  have low (i) (hi : On N i) := ix.width_lower hi
  have qualify (i : ℕ) (hi : On N i) : Qualified T hn O.w (p i) (O.s i) :=
    hx.qualified lb ix ord i hi
  refine ⟨ord,hx.1,fun j hj => le_trans (low j hj) (Nat.le_add_right _ _),
    by simp,?_,?_,hx.future lb ix ord,fun _ => qualify,?_⟩
  · intro i hi _
    exact le_trans (qualify i hi).upper (Nat.le_add_right _ _)
  · intro i hi _ long
    exact le_trans ((qualify i hi).long long) (Nat.le_add_right _ _)
  · constructor
    · intro i hi
      simpa [debt] using low i hi
    · intro i hi _
      by_cases std : (O.s i).width + 72*p i ≤ n*p i
      · omega
      have sm := (qualify i hi).small ix ord hi std
      have := (qualify i hi).upper
      unfold allowance
      rw [ite_eq_left sm]
      omega
    · exact fun j hj => ord.start_room hj (ix.rich hj) (ix.safe j hj)
    · intro i hi _ F ord'
      exact (ord.start_stamp hi (ix.rich hi) (ix.safe i hi)).reroot (ord'.bar i hi)
    · simp


theorem Cube.reversed_chart (g : Cube T (withRoots T) hn N p O)
    (ix : Index (nextRoots T hn) N p O) (lb : 144 ≤ n) :
    ∃ (q : ℕ → ℕ) (Y : Config m) (B : Chain) (f : Cube T (withRoots T) hn N q Y),
      Reflected N p q O Y ∧ Index (nextRoots T hn) N q Y ∧ Records f B ∧
      ∀ i, live B i → (entry B i).tie = f.priority Hub.listCode i := by
  obtain ⟨q,Y,base,iy,ord⟩ := ix.mirrored
  obtain ⟨A,h,tg⟩ := g.frames ix (g.priority Hub.listCode)
  have fl := ((Hub.Computed.make g ix h tg).input lb).inv
  rw [←base.word] at fl
  let f := Cube.make (Track.rules (D:=withRoots T) rfl) (initial_any lb fl iy ord)
  obtain ⟨B,hf,tf⟩ := f.frames iy (f.priority Hub.listCode)
  exact ⟨q,Y,B,f,base,iy,hf,tf⟩

#print axioms Cube.reversed_chart
end Burnside253.Paths.Track
