-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FlipWord

/-! Two suffixes of the same periodic source are comparable after
their common tail has been removed. The long occurrence of the root
provides the third canonical word in the reverse-square obstruction. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {L K S P Q u a b d₁ d₂ d₃ A₁ v Y : Wd m}
local notation "cv" => T.toTower.cls k

private theorem flip_suffix {X Z V : Wd m}
    (pre : V++invRev X <+: V++invRev Z) : X <:+ Z := by
  obtain ⟨H,e⟩ := pre
  rw [List.append_assoc] at e
  have eq := congrArg invRev (List.append_cancel_left e)
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at eq
  exact ⟨_,eq⟩

theorem reverse_source [Splice6 T] (mix : Mix T) (hn : 150 ≤ n)
    (hb : Selection.Root T k b) (ha : Selection.Root T k a)
    (fk : FracPower b K) (fs : FracPower b S)
    (lk : 2*b.length ≤ K.length) (ls : 2*b.length ≤ S.length)
    (large : 6*b.length ≤ K.length ∨ 6*b.length ≤ S.length)
    (sa : S.length ≤ 11*a.length) (pref : S <+: u) (can : P++u++Q ∈ T.Can k)
    (pe : P=L++K++d₁)
    (tr : (setData T (withRoots T)).TurnP1 k a P A₁ d₁ d₂ d₃ v Y)
    (hu : u <+: (List.replicate N a).flatten)
    (extra : invRev v++invRev (K++d₃) <+: u) : False := by
  have src : invRev v++invRev d₂ = (List.replicate n a).flatten := by
    rw [←FreeGroup.invRev_append,tr.hv₀,S41.invRev_pow,FreeGroup.invRev_invRev]
  have sub : invRev v++invRev (invRev S++d₂) <+: (List.replicate (n+N) a).flatten := by
    obtain ⟨H,e⟩ := pref.trans hu
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,←List.append_assoc,src,
      flatten_replicate_add]
    exact ⟨H,by rw [List.append_assoc,e]⟩
  have cmp : (K++d₃ <:+ invRev S++d₂) ∨ (invRev S++d₂ <:+ K++d₃) := by
    rcases le_total (invRev v++invRev (K++d₃)).length
      (invRev v++invRev (invRev S++d₂)).length with e|e
    · exact .inl (flip_suffix (S44b.prefix_pow_comparable (extra.trans hu) sub e))
    · exact .inr (flip_suffix (S44b.prefix_pow_comparable sub (extra.trans hu) e))
  have high : invRev v++invRev (invRev S++d₂) <+: (List.replicate (10*n) a).flatten := by
    apply S44b.prefix_pow_comparable sub (List.prefix_refl _)
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,←List.append_assoc,src,
      List.length_append,length_flatten_replicate,length_flatten_replicate]
    have := Nat.mul_le_mul_right a.length hn
    rw [Nat.mul_assoc]
    omega
  obtain ⟨H,e⟩ := high
  have hi := congrArg invRev e
  simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,S41.invRev_pow] at hi
  obtain ⟨Z,cz,F,G,z⟩ := (ha.inverse le_rfl).long
  have c3 : F++invRev H++invRev S++d₂++(v++G) ∈ T.Can k := by
    rw [←z,←hi] at cz
    simpa only [List.append_assoc] using cz
  have c2 := tr.hZ
  have start : A₁=L++K := List.append_cancel_right (tr.hL.symm.trans pe)
  rw [setData_Can_of_le T (withRoots T) le_rfl,start,List.append_assoc (L++K++d₃)] at c2
  obtain ⟨U,eU⟩ := pref
  have c1 : L++K++d₁++S++(U++Q) ∈ T.Can k := by
    rw [pe,←eU] at can
    simpa only [List.append_assoc] using can
  have eq : cv d₁ * cv d₂ = cv d₃ := by
    rw [←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append]
    exact (setData T (withRoots T)).toTower.triAt_cls (i:=k) tr.tri
  exact reverse_mix mix hb fk fs lk ls large c1 c2 c3 cmp eq

end Burnside253.Paths.Track
