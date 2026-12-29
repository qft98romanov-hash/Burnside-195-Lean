-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CapSites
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

set_option maxHeartbeats 800000 in
theorem cap_range
    (ix : Index (nextRoots T hn) N v O) (ord : Ordered (nextRoots T hn) N v O)
    (word : O.w=P++(List.replicate 113 a).flatten++Q)
    (rich : Square.Rich (nextRoots T hn) O.w q I)
    (maximal : HeavyCap T hn O.w P.length a.length q)
    (cover : a.length ≤ I.width+1) (short : I.width < a.length+q)
    (l : P.length+3*a.length ≤ I.start) (under : I.start + 21*q ≤ F.length)
    (above : F.length + 21*q ≤ I.stop+a.length)
    (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ O.w.length) :
    ∃ t, LongShift O v N P.length a.length t (t+9) 1 ∧
      F.length + 21*v (t+1) ≤ (O.s (t+1)).stop ∧
      (O.s (t+8)).start+21*v (t+8)+G.length ≤ O.w.length := by
  have wide := rich.width
  obtain ⟨t,first,eq,p⟩ := cap_access ix word maximal rich short l (by omega)
  have data := cap_locations ix ord word first eq p wide maximal cover short l (by omega)
  have inside (j : ℕ) (hj : t ≤ j ∧ j ≤ t+9) : InsideLong O N P.length a.length j := by
    obtain ⟨on,s,w,_⟩ := data (j-t) (by omega)
    rw [Nat.add_sub_of_le hj.1] at on s w
    have := Nat.mul_le_mul_right a.length (show j-t≤9 by omega)
    exact ⟨on,by omega,by unfold Span.stop;omega⟩
  refine ⟨t,⟨inside _ (by omega),inside _ (by omega),inside,by omega,?_⟩,?_,?_⟩
  · intro j lo hi
    obtain ⟨_,s,w,p⟩ := data (j-t) (by omega)
    obtain ⟨_,s',w',p'⟩ := data (j-t+1) (by omega)
    rw [Nat.add_sub_of_le lo] at s w p
    rw [← Nat.add_assoc,Nat.add_sub_of_le lo,Nat.succ_mul] at s'
    rw [← Nat.add_assoc,Nat.add_sub_of_le lo] at w' p'
    exact ⟨by omega,by omega,by omega⟩
  · obtain ⟨_,s,w,p⟩ := data 1 (by omega)
    rw [Nat.one_mul] at s
    unfold Span.stop at above ⊢
    omega
  obtain ⟨_,s,w,p⟩ := data 8 (by omega)
  omega
#print axioms cap_range
end Burnside253.Paths.WindowTurn
