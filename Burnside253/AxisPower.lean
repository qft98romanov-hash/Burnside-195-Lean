-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AxisWalk

/-! The signed walk reads literal powers. The old subword theorem on
arbitrarily long canonical occurrences prevents self-intersections. -/
namespace Burnside253.Priority
open BurnsideOdd
variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

theorem walk_prefix (a : Wd m) (N u : ℕ) (h : u ≤ N*a.length) :
    walk T a (u:ℤ) = T.toTower.cls k ((List.replicate N a).flatten.take u) := by
  induction u with
  | zero => rw [Nat.cast_zero,walk_zero,List.take_zero,Tower.cls_nil]
  | succ u ih =>
    have len : u < (List.replicate N a).flatten.length := by
      rw [length_flatten_replicate];omega
    have pos : 0 < (a.rotate u).length := by
      rw [List.length_rotate]
      by_contra! no
      rw [show a.length=0 by omega,Nat.mul_zero] at h
      omega
    have step : (phase a u).take 1 = (List.replicate N a).flatten[u]?.toList := by
      rw [phase_nat,List.take_one,List.head?_eq_getElem?,← pw_of_lt pos,Sec72.pw_rotate,
        zero_add,pw_eq_of_prefix (x:=a) (n:=N) (List.prefix_refl _) len,List.getElem?_eq_getElem len]
    rw [Nat.cast_succ,walk_succ,ih (by omega),step,List.take_add_one,Tower.cls_append]

theorem walk_pow (a : Wd m) (k' : ℕ) :
    walk T a ((k':ℤ)*a.length) = T.toTower.cls k (List.replicate k' a).flatten := by
  rw [← Nat.cast_mul,walk_prefix T a k' _ le_rfl,List.take_of_length_le
    (length_flatten_replicate k' a).le]

private theorem n_positive {a : Wd m} (ha : Selection.Root T k a) : 1 ≤ n := by
  by_contra! small
  have bad := ha.fresh 0 (Nat.zero_le _)
  rw [T.ih3_zero,show n=0 by omega] at bad
  simp at bad

theorem walk_nontrivial {a : Wd m} (ha : Selection.Root T k a) {u : ℕ} (hu : 0 < u) :
    walk T a (u : ℤ) ≠ 1 := by
  obtain ⟨_,old,L,R,rfl⟩ := ha.short (n_positive T ha)
  let N := max 10 u
  have long := T.pow_mem_can le_rfl ha.prim ha.red ha.fresh old (le_max_left 10 u)
  have room : u ≤ N*a.length := by
    exact (le_max_right 10 u).trans (Nat.le_mul_of_pos_right N ha.prim.length_pos)
  have ne : (List.replicate N a).flatten.take u ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_take,length_flatten_replicate]
    omega
  rw [walk_prefix T a N u room,ne_eq,Tower.cls_eq_one_iff]
  exact T.ih9 k le_rfl _ _ long ((List.take_prefix u _).isInfix.trans
    (List.infix_append L _ R)) ne

theorem walk_injective {a : Wd m} (ha : Selection.Root T k a) :
    Function.Injective (walk T a) := by
  have no {x y : ℤ} (lt : x < y) (eq : walk T a x = walk T a y) : False := by
    let u := (y-x).toNat
    have pos : 0 < u := by unfold u;omega
    have endpt : x+(u:ℤ) = y := by unfold u;omega
    have rot : Selection.Root T k (phase a x) := ha.rotate (n_positive T ha) le_rfl _
    apply walk_nontrivial T rot pos
    apply mul_left_cancel (a:=walk T a x)
    rw [← walk_add,endpt,mul_one,eq]
  intro x y eq
  exact le_antisymm (le_of_not_gt fun lt => no lt eq.symm) (le_of_not_gt fun lt => no lt eq)

end Burnside253.Priority
