-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexList
import Burnside253.HubClauses

/-! # From a long reading in a cube to a periodic list of marks

The reading is repeated in copies 2 through 4. Its length alone forces
its period to be strictly smaller than the ambient period. If its
maximal extension reached a boundary, the common interval would have
length at least the sum of the two periods. Thus both blockers are
inside the power, even with arbitrary surrounding words. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open Geometry Windows LocalGeometry
variable {m n k N M K u : ℕ} {L a R : Wd m} {p : ℕ → ℕ}
  {O : Track.Config m}

namespace Track.Index

/-- Keep the actual threshold of the reading, which may be larger
than the lower bound 52 for appearing in the index. -/
theorem long_of_cube {F : Roots (Fin m × Bool)} (ix : Index F N p O) (core : ix.Core)
    (word : O.w = L ++ (List.replicate M a).flatten ++ R)
    (hm : 5 ≤ M) (hu : u+4 ≤ M) (pa : Primitive a)
    {b X : Wd m} (hb : b ∈ F.set) (frac : FracPower b X)
    (sub : X <:+: (List.replicate 3 a).flatten)
    (hk : 52 ≤ K) (large : K*b.length ≤ X.length) :
    ∃ i r, LongList N O p i r L a M K u := by
  have h53 := (Nat.mul_le_mul_right b.length hk).trans large
  have len := sub.length_le
  rw [length_flatten_replicate] at len
  have pos := (F.primitive _ hb).length_pos
  have small : b.length < a.length := by omega
  obtain ⟨A,B,middle⟩ := sub
  let P := L ++ (List.replicate 1 a).flatten ++ A
  let Q := B ++ (List.replicate (M-4) a).flatten ++ R
  have cut : O.w = P ++ X ++ Q := by
    have split : (List.replicate M a).flatten =
        (List.replicate 1 a).flatten ++ (List.replicate 3 a).flatten ++
          (List.replicate (M-4) a).flatten := by
      rw [← flatten_replicate_add, ← flatten_replicate_add,
        show 1+3+(M-4)=M by omega]
    rw [word,split,← middle]
    simp only [P,Q,List.append_assoc]
  obtain ⟨v,hit,per,lo,hi,width⟩ := Marks.cover hb frac cut h53
  have midlen := congrArg List.length middle
  simp only [List.length_append,length_flatten_replicate] at midlen
  have lower : L.length + a.length ≤ P.length := by
    simp [P]
  have upper : P.length + X.length + a.length ≤ L.length + M*a.length := by
    have room := Nat.mul_le_mul_right a.length hm
    simp only [P,List.length_append,length_flatten_replicate,one_mul]
    omega
  obtain ⟨t,block⟩ := (frac_iff pa L _ R).mp
    (show FracPower a (List.replicate M a).flatten from ⟨M,List.infix_refl _⟩)
  rw [length_flatten_replicate,← word] at block
  let V := lineOf a pa t
  have vp : V.p = a.length := rfl
  have diff : V ≠ v.line := fun eq =>
    small.ne (per.symm.trans ((congrArg Line.p eq.symm).trans vp))
  have run := (Marks.mem_iff.mp hit).run
  have left : L.length < v.start := by
    by_contra! bad
    have both : Match V v.line L.length (P.length+X.length-L.length) :=
      block.common run.toReads le_rfl bad (by omega) hi
    exact diff (eq_of_sum both (by omega))
  have right : v.stop < L.length + M*a.length := by
    by_contra! bad
    have both : Match V v.line P.length (L.length+M*a.length-P.length) :=
      block.common run.toReads (by omega) lo le_rfl bad
    exact diff (eq_of_sum both (by omega))
  exact ix.long_list core (by omega) word hu (Pair.band_of_inner (V:=V) block hit left right
    (by rw [per]; exact large.trans width) (by rw [per,vp]; exact small.le))

end Track.Index
end Burnside253.Paths
