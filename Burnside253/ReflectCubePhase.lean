-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ReflectCube
import Burnside253.AxisPrefix

/-! # The phase and the prefix at a reflected mark

The new initial block is the inverse of the last full period in the
span. Its initial vertex in the old group is computed from the other
end of the original word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k N i : ℕ} {A B O Y : Config m} {p q : ℕ → ℕ}
    {F : Roots (Fin m × Bool)}

theorem Config.last_period (bar : Square.Bar F A.w (p i) (A.s i)) :
    ((A.w.drop ((A.s i).stop-p i)).take (p i)) =
      Priority.phase (A.phase p i) (A.s i).width := by
  have large := bar.1
  have bound := bar.bound
  have size := Config.bar_length bar
  unfold Square.Span.stop at bound ⊢
  rw [Priority.phase_nat]
  apply List.ext_getElem (by rw [List.length_take,List.length_drop,List.length_rotate,size]; omega)
  intro j hj hj'
  rw [List.length_rotate,size] at hj'
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hj,← List.getElem?_eq_getElem (by
    rwa [List.length_rotate,size]),List.getElem?_take,ite_eq_left hj',List.getElem?_drop,
    List.getElem?_rotate (by omega)]
  let z := (A.s i).width-p i+j
  rw [show (A.s i).start+(A.s i).width-p i+j=(A.s i).start+z by unfold z;omega,
    Config.bar_letter bar (by unfold z;omega),pw,size,
    show j+(A.s i).width=z+p i by unfold z;omega,Nat.add_mod_right]

namespace Reflected

theorem phase (h : Reflected N p q A B) (oa : Ordered F N p A) (hi : On N i) :
    B.phase q (N+1-i) = Priority.flipAt (A.phase p i) (A.s i).width := by
  have bar := oa.bar _ hi
  have bound := bar.bound
  have large := bar.1
  let s := (A.s i).stop-p i
  let L := A.w.take s
  let M := (A.w.drop s).take (p i)
  let R := (A.w.drop s).drop (p i)
  have eq : B.w = invRev R ++ (invRev M ++ invRev L) := by
    rw [h.word,← FreeGroup.invRev_append,← FreeGroup.invRev_append]
    simp only [L,M,R,List.append_assoc,List.take_append_drop]
  have lm : (invRev M).length = p i := by
    unfold M s
    unfold Square.Span.stop at bound ⊢
    rw [FreeGroup.invRev_length,List.length_take,List.length_drop]
    omega
  have lr : (invRev R).length = A.w.length - (A.s i).stop := by
    unfold R s
    unfold Square.Span.stop at bound ⊢
    rw [FreeGroup.invRev_length,List.length_drop,List.length_drop]
    omega
  rw [Config.phase,h.period i hi,h.start hi,eq,← lr,List.drop_left,
    show (invRev M ++ invRev L).take (p i) = invRev M by rw [← lm,List.take_left]]
  exact congrArg invRev (Config.last_period bar)

theorem pre_walk (T : TowerFull m n 10 0 (k : ℕ∞)) (h : Reflected N p q A B)
    (oa : Ordered F N p A) (hi : On N i) :
    T.toTower.cls k (B.pre (N+1-i)) =
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k (A.pre i) *
        Priority.walk T (A.phase p i) (A.s i).width := by
  let L := A.w.take (A.s i).stop
  let R := A.w.drop (A.s i).stop
  have len : L.length = (A.s i).stop := by
    rw [List.length_take,Nat.min_eq_left (oa.bar _ hi).bound]
  have inv : B.w = invRev R ++ invRev L := by
    rw [h.word,← FreeGroup.invRev_append]
    simp only [L,R,List.take_append_drop]
  have lr : (invRev R).length = A.w.length - (A.s i).stop := by
    rw [FreeGroup.invRev_length,List.length_drop]
  have pre : B.pre (N+1-i) = invRev R := by
    rw [Config.pre,h.start hi,inv,← lr,List.take_left]
  have eq := Config.bar_walk (T:=T) (oa.bar _ hi)
    (show L <+: A.w from List.take_prefix _ _)
    (by rw [len,Square.Span.stop];omega) len.le
  rw [len,Square.Span.stop,Nat.add_sub_cancel_left] at eq
  have w : T.toTower.cls k A.w = T.toTower.cls k L * T.toTower.cls k R := by
    rw [← T.toTower.cls_append]
    simp only [L,R,List.take_append_drop]
  rw [pre,Tower.cls_invRev,w,mul_assoc _ (T.toTower.cls k (A.pre i)),← eq]
  group

end Reflected

namespace Cube
variable {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {hn : 1 ≤ n}

theorem reflect_phase (g : Cube T D hn N p O) (_f : Cube T D hn N q Y)
    (base : Reflected N p q O Y) (hi : On N i) :
    Y.phase q (N+1-i) = Priority.flipAt (O.phase p i) (g.w zero i) := by
  have oa := (g.valid zero).toOrdered
  rw [g.start] at oa
  rw [w,g.start]
  exact base.phase oa hi

end Cube
end Burnside253.Paths.Track

