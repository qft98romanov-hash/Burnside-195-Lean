-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditPrevious
import Burnside253.Drop49
import Burnside253.Price72
import Burnside253.TrackSheet

/-! A site allowed to request a true predecessor in an all-false
state needs a predecessor that survives every registration. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Square (Span Bar)
open Descending (State Chain entry live next silent)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T D hn N p O} {A : Chain}

theorem Records.essential_of_request (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hj : On N j) (d : Bool) (ask : Incoming.request n (Incoming.walk A j d) 0 true = true) :
    Essential (nextRoots T hn) O.w (p j) (O.s j) := by
  by_cases full : Marked (nextRoots T hn) O.w (p j) (O.s j) 50
  · exact .inl full
  have small : g.w zero j < 51*p j := by
    unfold Cube.w
    rw [g.start]
    by_contra! big
    exact full (Marked.of_long (ix.bar hj) big)
  have no (block : Cut49.BlocksLeft (nextRoots T hn) O.w (p j) (O.s j) ∨
      Cut49.BlocksRight (nextRoots T hn) O.w (p j) (O.s j)) : False := by
    have row (l r : Bool) : (entry A j).F l false r ≤ 72*(entry A j).p := by
      rw [h.reading _ (h.isOn.mpr hj),h.period _ (h.isOn.mpr hj)]
      have bound := g.blocked_row mix hj small (by rwa [g.start]) (Cube.patch j l false r)
        (by simp [Cube.patch,zero])
      exact_mod_cast bound.le
    have eq := (valid.forced72 (h.isOn.mpr hj) (by omega) (s:=false) row).2 d 0 true
    rw [ask] at eq
    contradiction
  right
  intro r K bar rich
  have mark : Marked (nextRoots T hn) O.w r K 30 := by
    obtain ⟨x,c,rfl,rd,m⟩ := rich
    exact Marked.weaken (d:=17) ⟨x,c,rfl,rd,m⟩
  constructor
  · intro lt
    exact lt_of_not_ge (fun ge => no (.inl ⟨_,_,bar,lt,mark,ge⟩))
  · intro lt
    exact lt_of_not_ge (fun ge => no (.inr ⟨_,_,bar,lt,mark,ge⟩))

theorem Records.prior_allowed (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (valid : Incoming.Valid A n) (mix : PairMix T) (lb : 188 ≤ n)
    (hi : On N i) (hj : On N (i-1)) (sm : p (i-1) ≤ p i)
    (hd : Incoming.allow A n zero i false true = true)
    (quiet : ∀ r J, Bar (nextRoots T hn) O.w r J → Square.Rich (nextRoots T hn) O.w r J →
      (O.s (i-1)).start < J.start → J.start < (O.s i).start → silent A i false) :
    PriorSmall (nextRoots T hn) O.w (p i) (O.s i).start := by
  have hs : ¬silent A i false := by intro hs;simp [Incoming.allow,hs] at hd
  have le : ¬ (entry A i).p < (entry A (next i false)).p := by
    change ¬ (entry A i).p < (entry A (i-1)).p
    rw [h.period i (h.isOn.mpr hi),h.period _ (h.isOn.mpr hj)]
    exact sm.not_gt
  rw [Incoming.allow,ite_eq_right hs,ite_eq_right le] at hd
  have need := h.essential_of_request ix valid mix lb hj false hd
  have lt := ix.lt _ _ hj hi (by have := hi.1;omega)
  refine ⟨_,_,ix.bar hj,ix.rich hj,sm,lt,need.predecessor (ix.bar hi) (ix.rich hi) lt,?_⟩
  intro r J b large l u
  exact hs (quiet _ _ b large l u)

#print axioms Records.prior_allowed
end Burnside253.Paths.Track
