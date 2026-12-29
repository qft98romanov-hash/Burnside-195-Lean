-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexCorrection
import Burnside253.VertexPeriod

/-! Check translation of positions and bits only on one finite interval.
The initial word may have arbitrary left and right contexts. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i j r q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State} {O A B : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k

structure Repeat (N : ℕ) (O : Config m) (p : ℕ → ℕ) (x : State)
    (i r : ℕ) (L a : Wd m) : Prop where
  first : 0 < i
  gap : 0 < r
  last : i+10*r ≤ N
  block : ∃ q U, O.w = L++(List.replicate q a).flatten++U ∧
    ∀ j, i ≤ j → j ≤ i+9*r → ∃ d, (O.s j).start = L.length+d ∧
      (O.s (j+r)).start = L.length+(d+a.length) ∧ d+a.length+p j ≤ q*a.length
  periods : ∀ j, i ≤ j → j ≤ i+9*r → p j = p (j+r)
  bits : ∀ j, i ≤ j → j ≤ i+9*r → x j = x (j+r)

namespace Repeat
variable (h : Repeat N O p x i r L a)
include h

theorem valid (lo : i ≤ j) (hi : j ≤ i+10*r) : On N j :=
  ⟨lt_of_lt_of_le h.first lo,le_trans hi h.last⟩

theorem data (lo : i ≤ j) (hi : j ≤ i+9*r) :
    O.phase p j = O.phase p (j+r) ∧
    cv (O.pre (j+r)) = cv (L++a++invRev L) * cv (O.pre j) := by
  obtain ⟨_,_,w,f⟩ := h.block
  obtain ⟨_,l,r,b⟩ := f j lo hi
  exact O.vertex_period T w l r (h.periods j lo hi) b

theorem same (T : TowerFull m n 10 0 (k : ℕ∞)) (j : ℕ) (hj : j ≤ 10) :
    O.phase p (i+j*r) = O.phase p i ∧ x (i+j*r) = x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have le := Nat.add_le_add_left (Nat.mul_le_mul_right r (by omega : j ≤ 9)) i
    rw [Nat.succ_mul,← Nat.add_assoc,← (h.data (T:=T) (Nat.le_add_right _ _) le).1,
      ← h.bits _ (Nat.le_add_right _ _) le]
    exact ih (by omega)

theorem displace (g : Cube T D hn N p O) (j : ℕ) (hj : j ≤ 10) :
    g.corr x (i+j*r) * cv (O.pre (i+j*r)) =
    (g.corr x (i+r) * cv (L++a++invRev L) * (g.corr x i)⁻¹)^j *
      (g.corr x i * cv (O.pre i)) := by
  refine ten_displacements (g.corr x) (fun t => cv (O.pre t))
    (cv (L++a++invRev L)) i r ?_ ?_ j hj
  · intro t lo hi
    obtain ⟨phase,e⟩ := h.data (T:=T) lo hi.le
    rw [g.corr_next _ (h.valid (by omega : i ≤ t+r) (by omega)),
      g.corr_next _ (h.valid lo (by omega)),e,← phase,← h.bits _ lo hi.le]
    exact jump_translate _ _ _ _
  · intro t ht
    exact (h.data (T:=T) (Nat.le_add_right _ _)
      (Nat.add_le_add_left (Nat.mul_le_mul_right r ht) i)).2
end Repeat
end Burnside253.Paths.Track
