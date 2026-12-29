-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnInput
import Burnside253.FastCost

/-! The central factor after a single preparation turn, retaining both
inherited ends and the position of the maximal residual reading. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m} {F : Roots (Fin m × Bool)}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}

/-- A short middle or a residual line bounded by two short sides.
In the second case the bound holds for the whole maximal run in the
ambient word, including any extension into the inherited parts. -/
def WideSeamAt (b : ℕ) (F : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
    ∃ A G B, M = A++G++B ∧ Fits F.set 20 A ∧ Fits F.set 20 B ∧
      ∃ y s t, F.family.current y ∧ Run (L++M++R) y s t ∧
        s ≤ L.length+A.length ∧ L.length+A.length+G.length ≤ t ∧
        11*y.p ≤ G.length ∧ t < s+b*y.p

def SeamAt (b : ℕ) (F : Roots (Fin m × Bool)) (L M R : Wd m) : Prop :=
  (Fits F.set 60 M ∨ ∃ A B, M=A++B ∧ Fits F.set 20 A ∧ Fits F.set 42 B) ∨
    WideSeamAt b F L M R

theorem SeamAt.of_fit {b : ℕ} {M : Wd m} (f : Fits F.set 60 M) : SeamAt b F L M R :=
  .inl (.inl f)

theorem SeamAt.of_parts {b : ℕ} {A B : Wd m} (f : Fits F.set 20 A) (g : Fits F.set 42 B) :
    SeamAt b F L (A++B) R := .inl (.inr ⟨A,B,rfl,f,g⟩)

theorem SeamAt.of_three {b : ℕ} {A B : Wd m} (f : Fits F.set 20 A)
    (mid : Fits F.set 22 G) (g : Fits F.set 20 B) :
    SeamAt b F L (A++G++B) R := by
  rw [List.append_assoc]
  exact .of_parts f (mid.append g)

abbrev Seam {m : ℕ} := @SeamAt m 93

def SpansAt (b : ℕ) (F : Roots (Fin m × Bool)) (P Q X : Wd m) : Prop :=
  ∃ L M R, X = L++M++R ∧ L <+: P ∧ R <:+ Q ∧ SeamAt b F L M R

abbrev Spans {m : ℕ} := @SpansAt m 93

theorem Spans.restrict_ends (h : Spans F P Q X) (left : P <+: L) (right : Q <:+ R) :
    Spans F L R X := by
  obtain ⟨A,G,B,e,l,r,s⟩ := h
  exact ⟨A,G,B,e,l.trans left,r.trans right,s⟩

theorem Renew.spansAt {b : ℕ} (pos : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : Renew D n P Q X) : SpansAt b (nextRoots T pos) P Q X := by
  obtain ⟨L,M,R,e,l,r,_,f⟩ := h
  rw [← nextRoots_eq T D pos sel] at f
  refine ⟨L,M,R,e,l,r,?_⟩
  rcases f with f|⟨_,A,B,_,_,rfl,fa,fb⟩
  · exact .of_fit (f.mono (by decide))
  exact .of_parts fa fb

/-- Identify the exact maximal extension of a surviving middle.
The allowance of twenty extra periods pays for both extensions. -/
theorem residual_wide {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    WideSeamAt b (nextRoots T (by omega)) L (d₃++G++e₃) R := by
  have pos : 1 ≤ n := by omega
  have ha := (at_root sel pos).mpr rt
  have ax := selected_axioms pos sel
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,eq,(TowerGlue.winv_linv _).symm⟩
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have size' := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at size'
  have base : d₂++G++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have fv : FracPower (invRev a) G := ⟨n,d₂,_,base⟩
  obtain ⟨X,A,B,Y,hp,hq,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10)
    (L++d₃) G (e₃++R) ⟨_,(at_root sel pos).mpr (rt.inverse le_rfl),fv⟩
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,pref,suff,fg,_⟩ := align pos (rt.inverse le_rfl)
    ((at_root sel pos).mp hb) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn; omega
  have u : U.length < n*a.length := by have := rt.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a] at pref suff
  rw [← TowerGlue.winv_linv U] at suff
  have orig := can
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  obtain ⟨z,cz,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D pos sel) hm
    ((at_root sel pos).mpr (rt.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at per
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  rw [← nextRoots_eq T D pos sel] at ld re
  refine ⟨d₃,G,e₃,rfl,ld,re,
      z,X.length,X.length+(A++G++B).length,cz,?_,?_,?_,by rwa [per],?_⟩
  · have word : L++(d₃++G++e₃)++R = X++(A++G++B)++Y := by
      rw [← List.append_assoc L (d₃++G),List.append_assoc _ e₃ R,hq,← List.append_assoc L d₃,hp]
      simp only [List.append_assoc]
    rw [word];exact run
  · have := congrArg List.length hp
    simp only [List.length_append] at this
    omega
  · have := congrArg List.length hp
    simp only [List.length_append] at this ⊢
    omega
  · simp only [List.length_append]
    rw [per]
    rcases rate with coarse|⟨mix,bound⟩
    · have := Nat.mul_le_mul_right a.length coarse
      omega
    have := Nat.mul_le_mul_right a.length bound
    by_cases room : U.length+31*a.length ≤ n*a.length+2
    · have ready : Ready T D P U Q a S := ⟨orig,rt,occ,eq,
        by have := Nat.mul_le_mul_right a.length hn;omega,room⟩
      have corr : Corresponds T D P Q S X (A++G++B) Y :=
        ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
      have cost := ready.cost8 mix (by omega) sel corr
      rw [List.length_append,List.length_append] at cost
      omega
    omega

theorem residual_seam {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++invRev S++Q)) := by
  have res := cut.hres
  change (setData T D).can k _ = _ at res
  rw [setData_can_of_le T D le_rfl] at res
  exact ⟨L,d₃++G++e₃,R,by rw [res];simp only [List.append_assoc],
    ⟨_,cut.hL.symm⟩,⟨_,cut.hR.symm⟩,.inr (residual_wide rate hn sel rt can occ long eq cut len)⟩

theorem forms_spans {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have h3 := selected_ih3 T D pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T D).Can k := by
    rw [setData_Can_of_le T D le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T D).lemma_4_25_i_gen (i:=k) (by simp) h3
    ((setData T D).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,h⟩|⟨L,D₁,H,E₃,Z,h⟩|⟨L,E₃,Z,h⟩
  · have cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q V L D₁ D₂ D₃ W E₁ E₂ E₃ R :=
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
    have sub : W <:+: V := ⟨D₂,E₁,h.hv.symm⟩
    have short : Fits (roots D n) 22 W ∨ SpansAt b (nextRoots T pos) P Q (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          exact residual_seam rate hn sel rt can occ long eq cut len
        left
        have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        rw [← nextRoots_eq T D pos sel]
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) W from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      · exact .inl ((remainder pos sel rt pre small eq).infix sub)
    rcases short with short|done
    swap
    · exact done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact Renew.spansAt pos sel ⟨L,D₃++W++E₃,R,by rw [res]; simp only [List.append_assoc],
      ⟨_,h.hL.symm⟩,⟨_,h.hR.symm⟩,(d.append short).append e,
      .inr ⟨D₁,D₃,W++E₃,h.hL,side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩,
        List.append_assoc _ _ _,d,short.append e⟩⟩
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := side_fit pos sel ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have s := d.infix (show H <:+: D₃ from ⟨[],t,by simp [eq]⟩)
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl,List.append_assoc L H E₃] at res
    exact Renew.spansAt pos sel (renew_tail pos sel rt can occ pre large hv small res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (.inr ⟨D₁,H,E₃,h.hL,side_fit pos sel ⟨_,_,_,td,.inl rfl⟩,rfl,s,e⟩))
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact Renew.spansAt pos sel (renew_tail pos sel rt can occ pre large hv small res h.tail h.hL
      (e.mono (by decide)) (.inl e))


/-- A turn of any of the four forms preserves a seam between subwords
of the original shoulders. No length hypothesis on the shoulders. -/
theorem turn_spansAt {b : ℕ} (rate : 93 ≤ b ∨ (Hub.Mix T ∧ 76 ≤ b)) (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    SpansAt b (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) := by
  have pos : 1 ≤ n := by omega
  have hp := rt.prim.length_pos
  rcases le_or_gt U.length (n*a.length + 11*a.length) with small|big
  · exact forms_spans rate hn sel rt can occ pre long small hv
  rcases hv with eq|eq
  · have := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at this
    omega
  rw [eq] at can occ pre big upper
  simp only [List.length_append,length_flatten_replicate] at big upper
  have p : V <+: (List.replicate i a).flatten := by
    obtain ⟨Z,e⟩ := pre.trans (TowerFull.pow_prefix_le (Nat.le_add_left i n))
    rw [flatten_replicate_add,List.append_assoc] at e
    exact ⟨Z,List.append_cancel_left e⟩
  have tenV := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
    p (by rw [length_flatten_replicate];omega)
  have old := (erase_old pos sel rt can tenV).1
  rw [T.ih6 k le_rfl _ old]
  obtain ⟨x,cx,per,run⟩ := run_of_maxOcc (nextRoots_ctx T D pos sel)
    occ ((at_root sel pos).mpr rt) (show FracPower a _ from ⟨i,pre.isInfix⟩)
  have short := erase_run (d:=n) run (by rw [length_flatten_replicate,per])
  have nil : Fits (nextRoots T pos).set 20 [] := by
    intro b _ W h _
    have := h.length_le
    simp only [List.length_nil] at this
    omega
  have hrate : 76 ≤ b := by rcases rate with h|⟨_,h⟩ <;> omega
  have size := Nat.mul_le_mul_right x.p hrate
  exact ⟨P,V,Q,rfl,List.prefix_refl _,List.suffix_refl _,.inr
    ⟨[],V,[],by simp,nil,nil,x,_,_,cx,short,by simp,by simp,by omega,by omega⟩⟩

theorem turn_spans (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (upper : U.length ≤ n*a.length+75*a.length)
    (hv : TurnCompl n a U V) :
    Spans (nextRoots T (by omega)) P Q (T.can k (P++V++Q)) :=
  turn_spansAt (.inl le_rfl) hn sel rt can occ pre long upper hv

end Burnside253.Paths.WindowTurn
