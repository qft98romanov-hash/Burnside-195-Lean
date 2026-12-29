-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Turn
import Burnside253.Last
import Burnside253.WordCosts
import BurnsideOdd.Cost

/-! A literal maximal extension of the residual of a type-two turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R : Wd m}

theorem selected_axioms (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    ((setData T D).toTower.ctxS (k+1) 10).Axioms := by
  have h3 := selected_ih3 T D hn sel
  refine (setData T D).ctx_axioms_of_h46 (k+1) 10 (by omega) (by simp)
    hn le_rfl h3 ?_ ((setData T D).toTower.side_free_tau_zero hn _ (by omega) h3)
  intro x hx y hy sub
  exact ((at_root sel hn).mp hx).excludes ((at_root sel hn).mp hy)
    ⟨0,by rw [List.rotate_zero]; exact sub⟩

/-- A maximal extension may initially come with a different period and a
different phase. Align both readings at the start of V, then use the
overlap bound to identify the phased roots. The exponent N is unrestricted. -/
theorem align (hn : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (base : L++V++R = (List.replicate n a).flatten)
    (big : 11*a.length ≤ V.length) (fr : FracPower b (P++V++Q)) :
    ∃ N, P <:+ (List.replicate N a).flatten ++ L ∧
      Q <+: R ++ (List.replicate N a).flatten ∧
      FracPower a (P++V++Q) ∧ a.length = b.length := by
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot hb.prim.length_pos fr
  let c := b.rotate j
  have hc : Selection.Root T k c := hb.rotate hn le_rfl j
  have eq : V++R++(List.replicate N a).flatten++L =
      (List.replicate (n+N) (a.rotate L.length)).flatten := by
    rw [← L515.pow_rotate ha.prim.length_pos,flatten_replicate_add,← base]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pre' : P++V++Q <+: (List.replicate (n+N) c).flatten :=
    pre.trans (TowerFull.pow_prefix_le (by omega))
  obtain ⟨S,hs⟩ := pre'
  have eq' : V++Q++S++P = (List.replicate (n+N) (c.rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos,← hs]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pa : V <+: (List.replicate (n+N) (a.rotate L.length)).flatten := by
    rw [← eq]; exact ⟨R++(List.replicate N a).flatten++L,by simp [List.append_assoc]⟩
  have pc : V <+: (List.replicate (n+N) (c.rotate P.length)).flatten := by
    rw [← eq']; exact ⟨Q++S++P, by simp [List.append_assoc]⟩
  have h₁ := ha.rotate hn le_rfl L.length
  have h₂ := hc.rotate hn le_rfl P.length
  have same : a.rotate L.length = c.rotate P.length := by
    by_contra ne
    rcases le_total (a.rotate L.length).length (c.rotate P.length).length with le|le
    · have := (Selection.same_overlap h₁ h₂ ne le pa pc).1
      simp only [List.length_rotate] at this; omega
    · have := (Selection.same_overlap h₂ h₁ (Ne.symm ne) le pc pa).1
      simp only [List.length_rotate] at this le; omega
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
  have fp : P <:+ (List.replicate (n+N) a).flatten++L := by
    rw [flatten_replicate_add,← base]
    exact ⟨L++(V++Q++S), by rw [List.append_assoc L,← eq];simp [List.append_assoc]⟩
  have fq' : Q <+: R++(List.replicate (n+N) a).flatten :=
    fq.trans ⟨(List.replicate n a).flatten,by rw [Nat.add_comm n N,flatten_replicate_add,List.append_assoc]⟩
  refine ⟨n+N,fp,fq',?_,len⟩
  obtain ⟨X,hX⟩ := fp
  obtain ⟨Y,hY⟩ := fq'
  refine ⟨(n+N)+n+(n+N),X,Y,?_⟩
  rw [flatten_replicate_add,flatten_replicate_add (n+N) n,← base]
  have e := congrArg₂ (fun u v : Wd m => u++V++v) hX hY
  simpa only [List.append_assoc] using e

variable {U S B X G Y : Wd m}

structure Ready (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (L U R a S : Wd m) : Prop where
  can : L++U++R ∈ T.Can k
  root : Selection.Root T k a
  maximal : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R
  eq : U++S = (List.replicate n a).flatten
  large : 10*a.length ≤ U.length
  room : U.length+31*a.length ≤ n*a.length+2

/-- No length estimate on the corresponding occurrence is assumed. -/
def Corresponds (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (L R S X G Y : Wd m) : Prop :=
  ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X G Y ∧
    ∃ L' d₁ d₂ d₃ V e₁ e₂ e₃ R' P Q : Wd m,
      ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (FreeGroup.invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' ∧
      L'++d₃ = X++P ∧ e₃++R' = Q++Y ∧ G = P++V++Q

theorem Ready.ctxCan (h : Ready T D L U R a S) : L++U++R ∈ ((setData T D).toTower.ctxS (k+1) 10).Can := by
  change L++U++R ∈ (setData T D).Can k
  rw [setData_Can_of_le T D le_rfl]; exact h.can

theorem Ready.pos (h : Ready T D L U R a S) : 1 ≤ n := by
  have hl := h.root.prim.length_pos
  have := h.room
  by_contra! bad
  rw [show n = 0 by omega,zero_mul] at this; omega

theorem Ready.exists_corresponding (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) :
    ∃ X G Y, Corresponds T D L R S X G Y := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (FreeGroup.invRev S) := ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',cut⟩ :=
    ax.lemma_4_25 a ha L U R _ h.ctxCan h.maximal hc
      (show 10*a.length ≤ U.length by have := h.large; omega)
      (show U.length+2*(10*a.length) ≤ n*a.length by have := h.root.prim.length_pos; have := h.room; omega)
  have sub : V <:+: FreeGroup.invRev S := ⟨d₂,e₁,cut.hv.symm⟩
  have fv : FracPower (FreeGroup.invRev a) V :=
    ⟨n,sub.trans (show FreeGroup.invRev S <+: (List.replicate n (FreeGroup.invRev a)).flatten
      from ⟨FreeGroup.invRev U,by rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append]⟩).isInfix⟩
  obtain ⟨X,P,Q,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10) (L'++d₃) V (e₃++R')
    ⟨_,(at_root sel h.pos).mpr (h.root.inverse le_rfl),fv⟩
  exact ⟨X,_,Y,hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩

theorem Corresponds.result (h : Corresponds T D L R S X G Y) :
    T.can k (L++FreeGroup.invRev S++R) = X++G++Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := h
  have e := cut.hres
  change (setData T D).can k _ = _ at e
  rw [setData_can_of_le T D le_rfl,hp] at e
  simp only [List.append_assoc] at e ⊢
  rw [hq] at e; simpa only [List.append_assoc] using e

theorem Ready.margins (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (FreeGroup.invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hp : L'++d₃ = X++P) (hq : e₃++R' = Q++Y)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y) :
    d₂.length < 10*a.length ∧ e₁.length < 10*a.length ∧
    P.length < 10*a.length ∧ Q.length < 10*a.length ∧ 11*a.length ≤ V.length ∧
    FracPower (FreeGroup.invRev a) (P++V++Q) := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (FreeGroup.invRev S) := ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  obtain ⟨hd,he,eq⟩ := ax.cost_sides ha hc cut
  change d₂.length < 10*a.length at hd
  change e₁.length < 10*a.length at he
  rw [FreeGroup.invRev_length] at eq
  have size := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at size
  have len : 11*a.length ≤ V.length := by have := h.room; omega
  have base : d₂++V++(e₁++FreeGroup.invRev U) =
      (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align h.pos (h.root.inverse le_rfl)
    ((at_root sel h.pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := h.large;omega
  have u : U.length < n*a.length := by have := h.room;have := h.root.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  exact ⟨hd,he,ax.cost_left ha h.ctxCan h.maximal hc l u cut ⟨X,hp.symm⟩ pref,
    ax.cost_right ha h.ctxCan h.maximal hc l u cut ⟨Y,hq.symm⟩ suff,len,fg⟩

theorem Ready.cost (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) :
    n*a.length+2 ≤ U.length+G.length+20*a.length ∧
    U.length+G.length+2 ≤ n*a.length+20*a.length ∧
    11*a.length ≤ G.length ∧ FracPower (FreeGroup.invRev a) G := by
  obtain ⟨hm,_,_,_,_,_,_,_,_,_,_,_,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lp,lq,len,fg⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have e := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size e ⊢
  exact ⟨by omega,by omega,by omega,fg⟩

end Burnside253.Paths
