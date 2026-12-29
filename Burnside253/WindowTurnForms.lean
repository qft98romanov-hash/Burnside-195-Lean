-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnLiteral

/-! The four shapes of a turn, with bounds for the short-remaining case. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L G R S : Wd m}
    {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}

/-- The surviving left shoulder can retreat by at most one triangle
side whenever the renewed middle admits more than 21 periods. -/
def Renew (D : RankData m) (n : ℕ) (P Q X : Wd m) : Prop :=
  ∃ L G R, X = L++G++R ∧ L <+: P ∧ R <:+ Q ∧ Fits (roots D n) 62 G ∧
    (Fits (roots D n) 42 G ∨ ∃ Z A B, P = L++Z ∧ Fits (roots D n) 20 Z ∧
      G = A++B ∧ Fits (roots D n) 20 A ∧ Fits (roots D n) 42 B)

theorem side_fit (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hz : ((setData T D).toTower.ctxS (k+1) 10).Side X) :
    Fits (roots D n) 20 X := by
  rw [← rt_eq T D]
  intro b hb W sub fr
  have small := (selected_axioms hn sel).runs hz hb fr sub
  change W.length < 10*b.length at small
  omega

theorem remainder (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (small : U.length ≤ n*a.length + 11*a.length)
    (eq : U = (List.replicate n a).flatten ++ V) :
    Fits (roots D n) 22 V := by
  rw [← nextRoots_eq T D hn sel]
  apply fragment_fit (by decide) (show a ∈ (nextRoots T hn).set from rt)
  · exact ⟨i,(show V <:+ U from ⟨_,eq.symm⟩).isInfix.trans pre.isInfix⟩
  rw [eq,List.length_append,length_flatten_replicate] at small
  omega

theorem renew_tail (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (small : U.length ≤ n*a.length + 11*a.length)
    (res : T.can k (P++V++Q) = L++G++Y) (tail : TurnTail n 10 a U Q Y)
    (left : L <+: P) (fit : Fits (roots D n) 40 G)
    (retreat : Fits (roots D n) 20 G ∨ ∃ Z A B, P = L++Z ∧ Fits (roots D n) 20 Z ∧
      G = A++B ∧ Fits (roots D n) 20 A ∧ Fits (roots D n) 20 B) :
    Renew D n P Q (T.can k (P++V++Q)) := by
  rcases tail_split hn sel rt can occ pre large hv res tail with ⟨W,R,e,s,f⟩|⟨W,e,h⟩
  · refine ⟨L,G++W,R,by rw [res,e];simp only [List.append_assoc],left,s,
      (fit.append f).mono (by decide),?_⟩
    rcases retreat with h|⟨Z,A,B,ez,z,eg,a,b⟩
    · exact .inl ((h.append f).mono (by decide))
    · exact .inr ⟨Z,A,B++W,ez,z,by rw [eg,List.append_assoc],a,(b.append f).mono (by decide)⟩
  · have b := remainder hn sel rt pre small e
    exact ⟨P,W,Q,res.trans h,List.prefix_refl _,List.suffix_refl _,b.mono (by decide),
      .inl (b.mono (by decide))⟩

/-- Even if the original occurrence leaves less than 31 periods for
the complement, its maximal extension is controlled whenever eleven
periods survive in the cut itself. -/
theorem surviving (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Strip T D 86 (T.can k (P++invRev S++Q)) := by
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
  rw [← setData_Can_of_le T D le_rfl] at can
  have la := ax.cost_left ha can occ hc l u cut ⟨X,hp.symm⟩ pref
  have lb := ax.cost_right ha can occ hc l u cut ⟨Y,hq.symm⟩ suff
  change A.length < 10*a.length at la
  change B.length < 10*a.length at lb
  have result : Corresponds T D P Q S X (A++G++B) Y :=
    ⟨hm,L,d₁,d₂,d₃,G,e₁,e₂,e₃,R,A,B,cut,hp,hq,rfl⟩
  refine ⟨T.toTower.can_mem k le_rfl _,?_⟩
  rw [result.result,show n+86=n+44+20+22 by omega]
  have fl := left.infix (show L <:+: P from ⟨[],d₁,by simp [cut.hL]⟩)
  have fr := right.infix (show R <:+: Q from ⟨e₂,[],by simp [cut.hR]⟩)
  have ld := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have re := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  apply fit_occ pos sel ((fl.append ld).infix ⟨[],A,by rw [List.nil_append,hp]⟩)
    ((re.append fr).infix ⟨B,[],by rw [List.append_nil,hq]⟩ |>.mono (by omega))
    hm (rt.inverse le_rfl) fg
  · rw [FreeGroup.invRev_length,List.length_append,List.length_append];omega
  rw [FreeGroup.invRev_length,List.length_append,List.length_append]
  have := Nat.mul_le_mul_right a.length (show 186 ≤ n+44+20+22 by omega)
  omega


theorem forms (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots D n) (n+44) P) (right : Fits (roots D n) (n+44) Q)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Strip T D 86 (T.can k (P++V++Q)) ∨ Renew D n P Q (T.can k (P++V++Q)) := by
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
    have short : Fits (roots D n) 22 W ∨ Strip T D 86 (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          exact surviving hn sel rt can occ long left right eq cut len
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
    · exact .inl done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact .inr ⟨L,D₃++W++E₃,R,by rw [res]; simp only [List.append_assoc],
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
    exact .inr (renew_tail pos sel rt can occ pre large hv small res h.tail ⟨_,h.hL.symm⟩
      (s.append e) (.inr ⟨D₁,H,E₃,h.hL,side_fit pos sel ⟨_,_,_,td,.inl rfl⟩,rfl,s,e⟩))
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T D).can k _ = _ at res
    rw [setData_can_of_le T D le_rfl] at res
    exact .inr (renew_tail pos sel rt can occ pre large hv small res h.tail h.hL
      (e.mono (by decide)) (.inl e))

end Burnside253.Paths.WindowTurn
