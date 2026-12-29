-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportCore

/-! The first product in a turn, retained as a canonical word.
The proof splices the actual result with the inverse of the augmented
source along the surviving segment V. Hence it applies to *every*
chosen decomposition of that result. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k x : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V : Wd m}

/-- The augmented source remains in the old canonical language. -/
theorem Ready.augmented (h : Ready T D L U R a S) :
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

theorem Ready.back_can (h : Ready T D L U R a S) :
    invRev R++invRev U++(invRev (List.replicate n a).flatten)++invRev L ∈ T.Can k := by
  simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl h.augmented

/-- The separator may have a different period from that of U. -/
theorem Ready.extension_can (h : Ready T D L U R a S)
    (old : ∃ H, Z++H ∈ T.Can k) (mi : Marker T k I) (suf : I <:+ Z)
    (gate : I <:+ (invRev (List.replicate n a).flatten).take x) : Z++(invRev (List.replicate n a).flatten).drop x++invRev L ∈ T.Can k := by
  obtain ⟨H,mem⟩ := old
  obtain ⟨P,pre⟩ := suf
  obtain ⟨Q,pos⟩ := gate
  have aug : invRev R++invRev U++Q++I++((invRev (List.replicate n a).flatten).drop x++invRev L) ∈ T.Can k := by
    rw [List.append_assoc _ Q I,pos,
      List.append_assoc _ ((invRev (List.replicate n a).flatten).take x),←List.append_assoc ((invRev (List.replicate n a).flatten).take x),
      List.take_append_drop]
    simpa only [List.append_assoc] using h.back_can
  rw [←pre] at mem ⊢
  rw [List.append_assoc (P++I)]
  exact splice_marker T le_rfl mi mem aug

private theorem first_splice (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (fr : FracPower a V) (long : 10*a.length ≤ V.length)
    (left : P++V++A ∈ T.Can k) (right : Q++V++B ∈ T.Can k) : P++V++B ∈ T.Can k := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) ha.prim.length_pos fr long
  have b := ha.rotate hn le_rfl j
  rw [← e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl (a.rotate j) P (M++A) Q (M++B)
    b.prim b.red b.fresh (by rw [List.append_assoc];exact left)
    (by rw [List.append_assoc];exact right) 10 le_rfl

/-- The old canonical first product at the very same cuts that produce
the given occurrence. No uniqueness of triangle decompositions is used. -/
theorem Ready.first_cut (h : Ready T D L U R a S)
    {L' D₁ D₂ D₃ E₁ E₂ E₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' D₁ D₂ D₃ V E₁ E₂ E₃ R')
    (long : 10*a.length ≤ V.length) :
    T.can k (L++(invRev (List.replicate n a).flatten)++invRev L) = L'++D₃++V++E₁++invRev U++invRev L := by
  have power : (invRev (List.replicate n a).flatten) = D₂++V++E₁++invRev U := by
    rw [←h.eq,FreeGroup.invRev_append,cut.hv]
  have fr : FracPower (invRev a) V := by
    refine ⟨n,D₂,E₁++invRev U,?_⟩
    rw [←S41.invRev_pow,power]
    simp only [List.append_assoc]
  have out := cut.hres
  change (setData T D).can k _ = _ at out
  rw [setData_can_of_le T D le_rfl] at out
  have left : L'++D₃++V++(E₃++R') ∈ T.Can k := by
    rw [←List.append_assoc,←out]
    exact T.toTower.can_mem k le_rfl _
  have right : invRev R++invRev U++D₂++V++(E₁++invRev U++invRev L) ∈ T.Can k := by
    have aug := h.back_can
    rw [power] at aug
    simpa only [List.append_assoc] using aug
  have can := first_splice h.pos (h.root.inverse le_rfl) fr
    (by rw [FreeGroup.invRev_length];exact long) left right
  have fixed : L'++D₃++V++E₁++invRev U++invRev L ∈ T.Can k := by
    simpa only [List.append_assoc] using can
  rw [←T.ih6 k le_rfl _ fixed,←setData_can_of_le T D le_rfl]
  apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
  have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
  rw [power,cut.hL]
  simp only [(setData T D).toTower.cls_append,←tr,mul_assoc]

/-- The two literal prefixes end at the common cut t = |A|+|V|.
The right loss beyond t is strictly less than |U|+10p. -/
theorem Ready.first (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y) :
    ∃ A V B P Q : Wd m, (invRev (List.replicate n a).flatten) = A++V++B ∧ G = P++V++Q ∧
      T.can k (L++(invRev (List.replicate n a).flatten)++invRev L) = X++P++V++B++invRev L ∧
      A.length < 10*a.length ∧ B.length < U.length+10*a.length ∧
      P.length < 10*a.length ∧ 11*a.length ≤ V.length := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := corr
  obtain ⟨hd,he,lf,_,lv,_⟩ := h.margins sel cut hp hq hm
  refine ⟨d₂,V,e₁++invRev U,P,Q,?_,rfl,?_,hd,?_,lf,lv⟩
  · rw [←h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  · rw [h.first_cut cut (by omega),hp,List.append_assoc _ e₁]
  rw [List.length_append,FreeGroup.invRev_length];omega

end Burnside253.Paths
