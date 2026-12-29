-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditAllowed
import Burnside253.HiddenQuiet

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State Chain entry live next silent)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T D hn N p O} {A : Chain}

theorem Records.prior_of_allow (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hi : On N i) (hj : On N (i-1)) (sm : p (i-1) ≤ p i)
    (hd : Incoming.allow A n zero i false true = true) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  apply h.prior_allowed ix valid mix lb hi hj sm hd
  intro r J b large l u
  have eq : i-1+1 = i := by have := hi.1;omega
  have sep : WideGap (nextRoots T hn) (g.v zero).w ((g.v zero).s (i-1)) ((g.v zero).s (i-1+1)) := by
    rw [eq,g.start]
    exact ⟨_,_,b,l,u,.inl large.width⟩
  have quiet := (h.quiet_hidden (b:=zero) mix hj (by rwa [eq])
    (by simp [zero]) (by simp [zero]) sep).2
  rwa [eq] at quiet

#print axioms Records.prior_of_allow
end Burnside253.Paths.Track
