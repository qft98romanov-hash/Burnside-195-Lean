-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.StrongOpp
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V X Y : Wd m}

private theorem pair_count (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
    (fr : FracPower a V) (run : FracPower c V) : V.length < 2*d := by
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


theorem long_inside {r : ℕ} (_pr : 0 < r) (fx : FracPower a X) (gx : FracPower c X)
    (len : 2*r ≤ X.length) (wide : r ≤ a.length) :
    ∃ V, V <:+: a ∧ FracPower c V ∧ r ≤ V.length := by
  by_contra! fail
  have bound : Sec72.Bnd c r a := fun V v h => fail V v h
  have := pair_count bound (fun bad => by have := bound _ (List.infix_refl _) bad;omega) fx gx
  omega

theorem one_direction (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : Selection.Root T k c) (fx : FracPower a X) (gx : FracPower c X)
    (fy : FracPower a (invRev Y)) (gy : FracPower c Y)
    (long : 22*c.length ≤ X.length) (wide : 2*c.length ≤ Y.length)
    (hb : Selection.Root T k b) (read : FracPower b a) : False := by
  have pos := hc.prim.length_pos
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit
    ((Selection.root_iff one).mpr hc) fx gx
  obtain ⟨D,sub,fc,deep⟩ := long_inside (r:=11*c.length) (by omega) fx gx (by omega) (by omega)
  have fd := Sec72.fracPower_infix read sub
  have size : b.length < 10*c.length := by
    by_contra! bad
    obtain ⟨j,pre⟩ := S44.rot_pow_prefix (k:=10) hc.prim.length_pos fc (by omega)
    have part := Sec72.fracPower_infix fd pre.isInfix
    obtain ⟨u,s⟩ := S41.fracPower_cycle part (by rw [length_flatten_replicate,List.length_rotate];omega)
    exact (hc.rotate one le_rfl j).excludes hb ⟨u,s.isInfix⟩
  obtain ⟨j,rfl⟩ := common_frac_power hc.prim hb.prim fc fd (by omega)
  have fa := S44b.frac_of_rotate j read
  obtain ⟨E,subE,neg,high⟩ := long_inside (r:=c.length) pos fy (fracPower_invRev gy)
    (by rw [FreeGroup.invRev_length];omega) (by omega)
  have plus := Sec72.fracPower_infix fa subE
  obtain ⟨t,u⟩ := common_frac_power hc.prim (hc.inverse le_rfl).prim plus neg
    (by rw [FreeGroup.invRev_length,Nat.gcd_self];omega)
  apply rotate_ne_invRev hc.prim hc.red t 0
  rw [←u,List.rotate_zero]

theorem Opposed.impossible_line (opp : Opposed T a) (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z) (hb : Selection.Root T k b)
    (read : FracPower b a) : False := by
  obtain ⟨c,X,Y,hc,gx,gy,fx,fy,l,r,total⟩ := opp
  by_cases long : 22*c.length ≤ X.length
  · exact one_direction one ha old hit hc fx gx fy gy long r.le hb read
  have inv : FracPower a (invRev (invRev X)) := by rw [FreeGroup.invRev_invRev];exact fx
  exact one_direction one ha old hit (hc.inverse le_rfl) fy (fracPower_invRev gy)
    inv (fracPower_invRev gx) (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega) hb read

#print axioms Opposed.impossible_line
end Burnside253.Paths.WindowTurn
