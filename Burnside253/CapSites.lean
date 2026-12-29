-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapAlign
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

variable {N t : ℕ} {O : Config m} {v : ℕ → ℕ}
    {ix : Index (nextRoots T hn) N v O}

theorem cap_locations
    (ix : Index (nextRoots T hn) N v O) (ord : Ordered (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 113 a).flatten++Q)
    (first : On N t) (span : I=O.s t) (per : q=v t)
    (wide : 47*q ≤ I.width) (maximal : HeavyCap T hn O.w P.length a.length q)
    (cover : a.length ≤ I.width+1) (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start) (u : I.start ≤ P.length+94*a.length)
    (d : ℕ) (hd : d ≤ 9) :
    On N (t+d) ∧ (O.s (t+d)).start = I.start+d*a.length ∧
      (O.s (t+d)).width = I.width ∧ v (t+d) = q := by
  induction d with
  | zero =>
    simp only [Nat.add_zero,Nat.zero_mul]
    rw [span]
    exact ⟨first,rfl,rfl,per.symm⟩
  | succ d ih =>
    obtain ⟨on,start,width,pd⟩ := ih (by omega)
    have extent := Nat.mul_le_mul_right a.length (show d≤8 by omega)
    obtain ⟨J,b,s,w⟩ := (ord.bar _ on).next_power word (by omega)
      (by unfold Span.stop;omega)
    have old := ix.rich on
    rw [pd] at old
    have rj : Square.Rich (nextRoots T hn) O.w q J :=
      (cap_slide word).rich old (by omega) (by unfold Span.stop;omega) (by omega) w.symm
    obtain ⟨e,he,eq,ep⟩ := cap_access ix word maximal rj (by omega) (by omega) (by omega)
    rw [eq] at s w
    have lt : t+d < e := by
      rcases lt_trichotomy (t+d) e with lt|same|gt
      · exact lt
      · rw [same] at s;omega
      have := ord.lt _ _ he on gt;omega
    have next : e=t+d+1 := by
      by_contra! diff
      have gap := ix.gap31 on (show On N (t+d+1) from ⟨by omega,by have := he.2;omega⟩) he
        (by omega) (by omega)
      have pos := (ord.bar _ (show On N (t+d+1) from ⟨by omega,by have := he.2;omega⟩)).pos
      unfold Span.stop at gap;omega
    rw [Nat.succ_mul,← Nat.add_assoc t d 1,←next]
    exact ⟨he,by omega,by omega,by omega⟩
#print axioms cap_locations
end Burnside253.Paths.WindowTurn
