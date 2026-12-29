-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearTrace
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b C W I Z c U V : Wd m}

private theorem count_two (limit : Sec72.Bnd c d a) (gap : ¬FracPower c a)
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

theorem count_first (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower a V) (run : FracPower c V) :
    V.length < 20*c.length := by
  have short := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc fr run
  have hc' := hc
  rw [← nextRoots_eq T (withRoots T) one rfl] at hc'
  have small := Sec72.Free.bnd (nextRoots T one).rotate hc' free
  by_contra! long
  have gap : ¬FracPower c a := fun h => by
    have := small _ (List.infix_refl _) h
    omega
  have := count_two small gap fr run
  omega

theorem count_second (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower b V) (run : FracPower c V) :
    V.length < 40*c.length := by
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=1) hb.length_pos gw (by omega)
  rw [S41.pow_one] at h
  have y := Sec72.fracPower_infix fw h.isInfix
  have gap : ¬FracPower c (b.rotate j) := fun bad => by
    have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc y bad
    rw [List.length_rotate] at this
    omega
  have small : Sec72.Bnd c (20*c.length) (b.rotate j) :=
    fun _ s => count_first one ha old hit free hc (Sec72.fracPower_infix y s)
  obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated b (b.rotate j) from ⟨j,rfl⟩)
  have := count_two small gap (S44b.frac_of_rotate u (by rw [hu];exact fr)) run
  omega

theorem count_next (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : ∀ ⦃c⦄, c ∈ roots (withRoots T) n → ∀ ⦃V⦄, FracPower a V → FracPower c V → V.length < 37*c.length)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower b V) (run : FracPower c V) :
    V.length < 74*c.length := by
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=1) hb.length_pos gw (by omega)
  rw [S41.pow_one] at h
  have y := Sec72.fracPower_infix fw h.isInfix
  have gap : ¬FracPower c (b.rotate j) := fun bad => by
    have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc y bad
    rw [List.length_rotate] at this
    omega
  have small : Sec72.Bnd c (37*c.length) (b.rotate j) :=
    fun _ s => quiet hc (Sec72.fracPower_infix y s)
  obtain ⟨u,hu⟩ := List.IsRotated.symm (show List.IsRotated b (b.rotate j) from ⟨j,rfl⟩)
  have := count_two small gap (S44b.frac_of_rotate u (by rw [hu];exact fr)) run
  omega

theorem count_reverse (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : Sec72.Free (nextRoots T one).set 10 a)
    (hb : Primitive b) (fw : FracPower a W) (gw : FracPower b W)
    (long : b.length ≤ W.length) (over : 2*a.length ≤ b.length)
    (hc : c ∈ roots (withRoots T) n) (fr : FracPower (invRev b) V) (run : FracPower c V) :
    V.length < 40*c.length := by
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  have hc' : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (hc'.inverse le_rfl)
  have := count_second one ha old hit free hb fw gw long over hi fr' (fracPower_invRev run)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at this

#print axioms count_reverse
end Burnside253.Paths.WindowTurn
