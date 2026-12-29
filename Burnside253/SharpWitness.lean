-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SharpMix

/-! Opposite continuations across a type-two turn. The prolonged
source relator accommodates both overhangs of the new reading. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X Y P V Q A B G L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
local notation "cv" => T.toTower.cls k

private theorem augmented_for_turn (h : Ready T D L U R a S) :
    L++(List.replicate n a).flatten++U++R ∈ T.Can k := by
  obtain ⟨H,eq⟩ : ten a <+: U := S44b.prefix_pow_comparable
    (List.prefix_refl (List.replicate 10 a).flatten) ⟨S,h.eq⟩
    (by rw [ten,length_flatten_replicate];have := h.large;omega)
  have old : L++ten a++(H++R) ∈ T.Can k := by
    have mem := h.can
    rw [←eq] at mem
    simpa only [List.append_assoc] using mem
  have ext := T.ih11 k le_rfl a L (H++R) L (H++R) h.root.prim h.root.red h.root.fresh
    old old (n+10) (by omega)
  rw [flatten_replicate_add] at ext
  rw [←eq]
  simpa only [ten,List.append_assoc] using ext

private theorem splice_for_turn (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (fr : FracPower a V) (long : 10*a.length ≤ V.length)
    (left : P++V++A ∈ T.Can k) (right : Q++V++B ∈ T.Can k) : P++V++B ∈ T.Can k := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) ha.prim.length_pos fr long
  have b := ha.rotate hn le_rfl j
  rw [← e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl (a.rotate j) P (M++A) Q (M++B)
    b.prim b.red b.fresh (by rw [List.append_assoc];exact left)
    (by rw [List.append_assoc];exact right) 10 le_rfl

theorem witness_pair (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (corr : Corresponds T D L R S X G Y) :
    (∃ F H, F++G++H ∈ T.Can k ∧ cv (L++U++R) * cv F = cv X) ∧
    (∃ F H, F++U++H ∈ T.Can k ∧ cv (X++G++Y) * cv F = cv L) := by
  have cb : X++G++Y ∈ T.Can k := by
    rw [←corr.result];exact T.toTower.can_mem _ le_rfl _
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := corr
  obtain ⟨_,_,lenP,lenQ,big,fr⟩ := h.margins sel cut hp hq hm
  have root := h.root.inverse le_rfl
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← List.append_assoc,←cut.hv,←FreeGroup.invRev_append,h.eq,S41.invRev_pow]
  have extension : (List.replicate n a).flatten = U++invRev e₁++invRev V++invRev d₂ := by
    have eq := congrArg invRev base
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,S41.invRev_pow,
      List.append_assoc] at eq
    simpa only [List.append_assoc] using eq.symm
  have tri : cv d₁ * cv d₂ = cv d₃ := by
    rw [←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append]
    exact (setData T D).toTower.triAt_cls (i:=k) cut.triD
  have initial : cv (X++P) = cv L * cv d₂ := by
    rw [←hp,cut.hL,T.toTower.cls_append,←tri,←mul_assoc,T.toTower.cls_append]
  constructor
  · obtain ⟨N,pre,post,_,_⟩ := Burnside253.Paths.align h.pos root root base
      (by rw [FreeGroup.invRev_length];omega) fr
    have large := h.large
    have suf : invRev U <:+ (List.replicate n (invRev a)).flatten :=
      ⟨invRev S,by rw [←FreeGroup.invRev_append,h.eq,S41.invRev_pow]⟩
    have pu : P <:+ invRev U++d₂ := by
      have higher {W : Wd m} {t : ℕ} (s : W <:+ (List.replicate t (invRev a)).flatten)
          (le : t ≤ N+n) :
          W++d₂ <:+ (List.replicate (N+n) (invRev a)).flatten++d₂ := by
        obtain ⟨Z,e⟩ := s.trans (TowerFull.pow_suffix_le le)
        exact ⟨Z,by rw [←List.append_assoc,e]⟩
      exact List.suffix_of_suffix_length_le
        (pre.trans (higher (List.suffix_refl _) (by omega)))
        (higher suf (by omega)) (by rw [List.length_append,FreeGroup.invRev_length];omega)
    have qu : Q <+: e₁++invRev U :=
      List.prefix_of_prefix_length_le post (List.prefix_append ..)
        (by rw [List.length_append,FreeGroup.invRev_length];omega)
    obtain ⟨W,ew⟩ := pu
    obtain ⟨Z,ez⟩ := qu
    refine ⟨invRev R++W,Z++invRev L,?_,?_⟩
    · have aug := T.invRev_mem_can le_rfl (augmented_for_turn h)
      rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
        S41.invRev_pow,←base] at aug
      have tgt : invRev R++(invRev U++d₂)++V++(e₁++invRev U)++invRev L ∈ T.Can k := by
        simpa only [List.append_assoc] using aug
      rw [←ew,←ez] at tgt
      simpa only [List.append_assoc] using tgt
    · apply mul_right_cancel (b:=cv P)
      rw [mul_assoc,←T.toTower.cls_append,List.append_assoc _ W P,ew,
        ←T.toTower.cls_append k X P,initial]
      simp only [T.toTower.cls_append,T.toTower.cls_invRev]
      group
  · have period : FracPower a (invRev V) :=
      ⟨n,U++invRev e₁,invRev d₂,extension.symm⟩
    have fst : invRev Y++invRev Q++invRev V++(invRev P++invRev X) ∈ T.Can k := by
      simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl cb
    have snd : L++U++invRev e₁++invRev V++(invRev d₂++U++R) ∈ T.Can k := by
      have aug := augmented_for_turn h
      rw [extension] at aug
      simpa only [List.append_assoc] using aug
    have both := splice_for_turn h.pos h.root period
      (by rw [FreeGroup.invRev_length];omega) fst snd
    refine ⟨invRev Y++invRev Q++invRev V++invRev d₂,R,?_,?_⟩
    · simpa only [List.append_assoc] using both
    · rw [←List.append_assoc X (P++V) Q,←List.append_assoc X P V]
      simp only [T.toTower.cls_append,T.toTower.cls_invRev] at initial ⊢
      rw [initial]
      group

end Burnside253.Paths.Track
