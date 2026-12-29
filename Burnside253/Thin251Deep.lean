-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Turn
import Burnside253.Last
import Burnside253.WordCosts
import BurnsideOdd.Cost

import Burnside253.Thin251Split

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem align_for_deep {d : ℕ} (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate d a).flatten)
    (big : 2*a.length ≤ V.length) (len : a.length = b.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  have dp : 0 < d := by
    have z := congrArg List.length base
    have pos := ha.prim.length_pos
    rw [List.length_append,List.length_append,length_flatten_replicate] at z
    by_contra! no
    rw [show d = 0 by omega,zero_mul] at z;omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (d+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (d+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (d+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    by_contra ne
    have := (Selection.same_overlap h₁ h₂ ne (by simp [c,len]) pa pc).1
    simp only [c,List.length_rotate] at this; omega
  have len := congrArg List.length same
  simp only [c,List.length_rotate] at len
  rw [same,← eq'] at eq
  have small := pre.length_le
  simp only [List.length_append,length_flatten_replicate,List.length_rotate,← len] at small
  have fq : Q <+: R++(List.replicate N a).flatten := by
    have sub : Q <+: R++(List.replicate N a).flatten++L := by
      simp only [List.append_assoc] at eq
      exact ⟨S++P,by rw [List.append_assoc]; exact (List.append_cancel_left eq).symm⟩
    apply List.prefix_of_prefix_length_le sub (List.prefix_append _ L)
    rw [List.length_append,length_flatten_replicate]; omega
  have fp : P <:+ (List.replicate (d+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (d+N) a).flatten :=
    fq.trans ⟨(List.replicate d a).flatten,by rw [Nat.add_comm d N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨d+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(d+N)+d+(d+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (d+N) d,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e


end Burnside253.Paths
