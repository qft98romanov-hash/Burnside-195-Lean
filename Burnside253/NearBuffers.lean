-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearHold

/-! On each side of the old multiplication, the free piece can consume
less than two periods of the incoming text. Every periodic piece abutting
the retained end is therefore measured on that text. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {a b F X D Z L R U V c : Wd m}

theorem buffer_free (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (sub : V <:+: D) : V.length < 2*a.length := by
  by_contra! long
  obtain ⟨b,hb,cy,_⟩ := ha.hidden_root one old hit
  obtain ⟨r,pre⟩ := S44.rot_pow_prefix ha.1.length_pos fr long
  rw [S41.pow_two] at pre
  obtain ⟨j,back⟩ := List.IsRotated.symm (show List.IsRotated a (a.rotate r) from ⟨r,rfl⟩)
  have mark : CycContains (a.rotate r) (ten b) :=
    cycContains_rotate (k:=j) (by rw [back];exact cy)
  exact free.2 b hb.prim (fun i _ hi => hb.fresh i hi)
    ((mark.infix_double.trans pre.isInfix).trans sub)

theorem buffer_left (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : QuietPowers T a d) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower a V) (long : 4*a.length ≤ V.length)
    (src : V <:+ L++D)
    (hc : c ∈ roots (withRoots T) n) (xs : X <:+ L) (run : FracPower c X) :
    X.length < d*c.length := by
  have dl : D.length < V.length := by
    by_contra! le
    have sub := List.suffix_of_suffix_length_le src (List.suffix_append _ _) le
    have := buffer_free one ha old hit free fr sub.isInfix
    omega
  obtain ⟨Y,eq⟩ := List.suffix_of_suffix_length_le (List.suffix_append L D) src dl.le
  rw [←eq] at fr src long
  have pre := Sec72.fracPower_infix fr List.infix_append_left
  have post := Sec72.fracPower_infix fr List.infix_append_right
  have size := buffer_free one ha old hit free post (List.infix_refl _)
  rw [List.length_append] at long
  obtain ⟨P,hP⟩ := src
  rw [←List.append_assoc] at hP
  have tail : Y <:+ L := ⟨P,List.append_cancel_right hP⟩
  rcases le_total X.length Y.length with le|le
  · exact quiet hc (Sec72.fracPower_infix pre
      (List.suffix_of_suffix_length_le xs tail le).isInfix) run
  have yr := Sec72.fracPower_infix run (List.suffix_of_suffix_length_le tail xs le).isInfix
  have := splice_overlap one (D:=withRoots T) rfl ha.1 ha.2.2 old hit hc pre yr
  omega

theorem buffer_right (one : 1 ≤ n) (ha : NewFree T a)
    (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (quiet : QuietPowers T a d) (free : FreeMod n T.Rel 10 k D)
    (fr : FracPower (invRev a) V) (long : 4*a.length ≤ V.length)
    (src : V <+: D++R)
    (hc : c ∈ roots (withRoots T) n) (xs : X <+: R) (run : FracPower c X) :
    X.length < d*c.length := by
  have cf : Selection.Root T k c := (Selection.root_iff one).mp hc
  have hi : invRev c ∈ roots (withRoots T) n := (Selection.root_iff one).mpr (cf.inverse le_rfl)
  have fr' := fracPower_invRev fr
  rw [FreeGroup.invRev_invRev] at fr'
  obtain ⟨P,hP⟩ := src
  obtain ⟨Q,hQ⟩ := xs
  have sr : invRev V <:+ invRev R++invRev D := ⟨invRev P,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hP⟩
  have xr : invRev X <:+ invRev R := ⟨invRev Q,by
    simpa only [FreeGroup.invRev_append] using congrArg invRev hQ⟩
  have ans := buffer_left one ha old hit quiet (T.toTower.freeMod_invRev le_rfl free)
    fr' (by rwa [FreeGroup.invRev_length]) sr hi xr (fracPower_invRev run)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at ans

#print axioms buffer_right
end Burnside253.Paths.WindowTurn
