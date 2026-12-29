-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastBase

/-! Splicing through an arbitrary phase of a fractional power.
Two complete copies exclude a return to the initial vertex,
and six copies permit a canonical join. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {b S L R P Q : Wd m}

private theorem flip_prefix {u : ℕ} (hb : Selection.Root T k b)
    (fr : FracPower b S) (long : u*b.length ≤ S.length) :
    ∃ a F Z : Wd m, Selection.Root T k a ∧ Z ∈ T.Can k ∧
      ten a <:+: Z ∧ (List.replicate u a).flatten ++ F = S := by
  have one : 1 ≤ n := by
    have zero := hb.fresh 0 (Nat.zero_le _)
    by_contra! bad
    rw [T.ih3_zero,show n=0 by omega] at zero
    simp at zero
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  have ha := hb.rotate one le_rfl j
  obtain ⟨Z,cz,hz⟩ := ha.short one
  have sub : (List.replicate u (b.rotate j)).flatten <+: S :=
    S44b.prefix_pow_comparable (List.prefix_refl _) pre
      (by rw [length_flatten_replicate,List.length_rotate]; exact long)
  obtain ⟨F,eq⟩ := sub
  exact ⟨_,F,Z,ha,cz,hz,eq⟩

theorem reverse_clash (mix : Mix T) (hb : Selection.Root T k b) (fr : FracPower b S)
    (long : 2*b.length ≤ S.length) (c1 : L++S++R ∈ T.Can k)
    (c2 : P++invRev S++Q ∈ T.Can k) (eq : T.toTower.cls k P = T.toTower.cls k (L++S)) :
    False := by
  obtain ⟨a,F,Z,ha,cz,hz,rfl⟩ := flip_prefix hb fr long
  have left : joinAt a 2 L (F++R) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c1
  have right : joinAt a 2 (invRev Q) (F++invRev P) ∈ T.Can k := by
    simpa only [joinAt,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
      using T.invRev_mem_can le_rfl c2
  apply mix ha.prim ha.red ha.fresh cz hz left right
  apply (T.toTower.cls_eq_one_iff _ _).mp
  rw [joinAt,←List.append_assoc,List.append_assoc L _ F,
    T.toTower.cls_append,T.toTower.cls_invRev,←eq,mul_inv_cancel]

theorem six_join [Splice6 T] (hb : Selection.Root T k b) (fr : FracPower b S)
    (long : 6*b.length ≤ S.length) (c1 : L++S++R ∈ T.Can k)
    (c2 : P++S++Q ∈ T.Can k) : L++S++Q ∈ T.Can k := by
  obtain ⟨a,F,Z,ha,cz,hz,rfl⟩ := flip_prefix hb fr long
  have left : joinAt a 6 L (F++R) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c1
  have right : joinAt a 6 P (F++Q) ∈ T.Can k := by
    simpa only [joinAt,List.append_assoc] using c2
  simpa only [joinAt,List.append_assoc] using
    (Splice6.get ha.prim ha.red ha.fresh cz hz left right)

end Burnside253.Paths.Track
