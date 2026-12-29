-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongTrace
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V X Y : Wd m}

private theorem sharp_count (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
    (fr : FracPower a V) (run : FracPower c V) : V.length+1 < 2*d := by
  obtain ⟨j,h⟩ := fr
  induction j generalizing V with
  | zero =>
    have len := h.length_le
    simp at len
    have := limit.pos
    simp [len];omega
  | succ j ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    rcases List.infix_append_iff.mp h with left|right|⟨X,Y,rfl,hx,hy⟩
    · have := limit _ left run;omega
    · exact ih run right
    have left := limit _ hx.isInfix (Sec72.fracPower_infix run List.infix_append_left)
    have right : Y <+: a := by
      cases j
      · simp at hy
        simp [hy]
      rw [List.replicate_succ,List.flatten_cons] at hy
      rcases le_total Y.length a.length with le|le
      · exact List.prefix_of_prefix_length_le hy (List.prefix_append _ _) le
      have sub := List.prefix_of_prefix_length_le (List.prefix_append _ _) hy le
      exact False.elim (gap (Sec72.fracPower_infix run (sub.isInfix.trans List.infix_append_right)))
    have z := limit _ right.isInfix (Sec72.fracPower_infix run List.infix_append_right)
    rw [List.length_append];omega



theorem spinning {i : ℕ} (fr : FracPower a X) : FracPower (a.rotate i) X := by
  rw [List.rotate_eq_drop_append_take_mod]
  apply S44b.frac_conj
  rwa [List.take_append_drop]

theorem negative_blocks (hc : Selection.Root T k c)
    (pos : c.length < a.length) (fy : FracPower a Y) (gy : FracPower (invRev c) Y)
    (long : 2*c.length < Y.length)
    (fa : FracPower a X) (gx : FracPower c X) :
    X.length+1 < a.length := by
  by_contra! bad
  obtain ⟨i,b,pre⟩ := S44b.frac_prefix_rot (by omega : 0 < a.length) fa
  have large : 1 ≤ b := by
    by_contra! fail
    have size := pre.length_le
    rw [length_flatten_replicate,List.length_rotate,show b = 0 by omega] at size
    have := hc.prim.length_pos
    omega
  have sub : a.rotate i <+: (List.replicate b (a.rotate i)).flatten := by
    simpa using (TowerFull.pow_prefix_le (a:=a.rotate i) large)
  let D := a.rotate i
  have e : D.length=a.length := List.length_rotate _ _
  have near : FracPower c (D.take X.length) := by
    rcases le_total X.length D.length with le|le
    · have x : X <+: D := List.prefix_of_prefix_length_le pre sub le
      obtain ⟨R,h⟩ := x
      rwa [←h,List.take_left]
    have y : D <+: X := List.prefix_of_prefix_length_le sub pre le
    exact Sec72.fracPower_infix gx ((List.take_prefix _ _).trans y).isInfix
  have limit : Sec72.Bnd (invRev c) (c.length+1) D := by
    rintro V ⟨L,R,h⟩ inv
    by_contra! big
    have size := congrArg List.length h
    rw [List.length_append,List.length_append] at size
    have p : L++V.take c.length <+: D := by
      rw [← h]
      exact ⟨V.drop c.length++R,by simp only [List.append_assoc,← List.append_assoc (List.take _ _),List.take_append_drop]⟩
    have q : L++V.take c.length <+: D.take X.length := by
      apply List.prefix_of_prefix_length_le p (List.take_prefix _ _)
      rw [List.length_take,List.length_append,List.length_take];omega
    have fg := Sec72.fracPower_infix near (List.infix_append_right.trans q.isInfix)
    have f' := Sec72.fracPower_infix inv (List.take_prefix c.length V).isInfix
    obtain ⟨t,u⟩ := common_frac_power hc.prim (hc.inverse le_rfl).prim fg f'
      (by rw [FreeGroup.invRev_length,Nat.gcd_self,List.length_take];omega)
    apply rotate_ne_invRev hc.prim hc.red t 0
    rw [←u,List.rotate_zero]
  have count := sharp_count limit (fun fail => by have := limit _ (List.infix_refl _) fail;omega)
    (spinning (i:=i) fy) gy
  omega

theorem Opposed.lane (opp : Opposed T a) :
    ∃ c X Y, Selection.Root T k c ∧ FracPower c X ∧ FracPower (invRev c) Y ∧
      FracPower a X ∧ FracPower a Y ∧ 56*c.length < X.length ∧ 2*c.length < Y.length := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 56*c.length < X.length
  · exact ⟨c,X,invRev Y,hc,gx,fracPower_invRev gy,fx,fy,long,by rw [FreeGroup.invRev_length];omega⟩
  exact ⟨invRev c,invRev Y,X,hc.inverse le_rfl,fracPower_invRev gy,
    by rwa [FreeGroup.invRev_invRev],fy,fx,by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega,
    by rw [FreeGroup.invRev_length];omega⟩
#print axioms negative_blocks
end Burnside253.Paths.WindowTurn
