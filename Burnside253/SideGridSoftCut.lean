-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridSoft

/-! Refine Section44b retaining reducedness and both equations of the
second cancellation. -/
namespace BurnsideOdd
variable {m n τ δ : ℕ} {R : ℕ∞}
namespace Tower
theorem soft_ih10_ge (T : Tower m n τ δ R) {i : ℕ} (hi : (i : ℕ∞) ≤ R) {P W Q : Wd m}
    (h1 : P ++ W ∈ T.Can i) (h2 : FreeGroup.invRev W ++ Q ∈ T.Can i) :
    ∃ x A' D₁ D₂ D₃ B' : Wd m, T.Tri i D₁ D₂ D₃ ∧ P = A' ++ D₁ ++ x ∧
      Q = FreeGroup.invRev x ++ D₂ ++ B' ∧
      FreeGroup.reduce (P++Q) = (A'++D₁)++(D₂++B') ∧
      T.can i ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) = A' ++ D₃ ++ B' := by
  obtain ⟨A', D₁, D₂, D₃, B', X, tri, eA, eB, ered, ecan⟩ := T.ih10_exists hi h1 h2
  have hred : FreeGroup.reduce ((P ++ W) ++ (FreeGroup.invRev W ++ Q)) =
      FreeGroup.reduce (P ++ Q) := by
    apply FreeGroup.reduce.sound
    simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
    group
  have hle : (FreeGroup.reduce (P ++ Q)).length ≤ (P ++ Q).length :=
    FreeGroup.reduce.red.length_le
  rw [← hred, ered] at hle
  have l1 := congrArg List.length eA
  have l2 := congrArg List.length eB
  simp only [List.length_append, FreeGroup.invRev_length] at hle l1 l2
  have hWX : W <:+ X :=
    List.suffix_of_suffix_length_le (List.suffix_append P W) (by rw [eA]; exact List.suffix_append _ _)
      (by omega)
  obtain ⟨x, hx⟩ := hWX
  refine ⟨x, A', D₁, D₂, D₃, B', tri, ?_, ?_, hred.symm.trans ered, ecan⟩
  · rw [← hx, ← List.append_assoc] at eA
    exact List.append_cancel_right eA
  · rw [← hx, FreeGroup.invRev_append] at eB
    simp only [List.append_assoc] at eB
    have e2 := List.append_cancel_left eB
    simpa only [List.append_assoc] using e2


end Tower

namespace TowerFull
variable {T : TowerFull m n τ δ R} {i : ℕ} {a L A₁ D₁ D₂ D₃ v₀ Y : Wd m}
theorem TurnP1.soft_caseB (hi : (i : ℕ∞) ≤ R) (P : T.TurnP1 i a L A₁ D₁ D₂ D₃ v₀ Y) {u Rr s : Wd m}
    (hpre : (List.replicate τ a).flatten <+: u) (hA : L ++ u ++ Rr ∈ T.Can i)
    (hs : u = FreeGroup.invRev v₀ ++ s) :
    ∃ x A' E₁ E₂ E₃ B' : Wd m, T.toTower.Tri i E₁ E₂ E₃ ∧ A₁ ++ D₃ = A' ++ E₁ ++ x ∧
      s ++ Rr = FreeGroup.invRev x ++ E₂ ++ B' ∧
      FreeGroup.reduce ((A₁++D₃)++(s++Rr)) = (A'++E₁)++(E₂++B') ∧
      T.can i (L ++ (List.replicate n (FreeGroup.invRev a)).flatten ++ u ++ Rr) =
        A' ++ E₃ ++ B' := by
  obtain ⟨hZ3, hcan⟩ := P.hZ3 u Rr hpre hA
  have h1 : (A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y) ∈ T.Can i := by
    simpa only [List.append_assoc] using P.hZ
  have h2 : FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr) ∈ T.Can i := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
    rw [hs] at hZ3
    simpa only [List.append_assoc] using hZ3
  obtain ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, red, hc⟩ := T.toTower.soft_ih10_ge hi h1 h2
  refine ⟨x, A', E₁, E₂, E₃, B', tri, hP, hQ, red, ?_⟩
  have e : (A₁ ++ D₃ ++ v₀ ++ FreeGroup.invRev Y) ++ (Y ++ u ++ Rr) =
      ((A₁ ++ D₃) ++ (v₀ ++ FreeGroup.invRev Y)) ++
        (FreeGroup.invRev (v₀ ++ FreeGroup.invRev Y) ++ (s ++ Rr)) := by
    rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev, hs]
    simp only [List.append_assoc]
  rw [hcan, e]
  exact hc


end TowerFull
end BurnsideOdd

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem absorb_split {D₁ D₃ K A' : Wd m}
    (same : A++D₃=A'++K) (lp : P=A++D₁) :
    ∃ L H e t, A'=L++H ∧ P=L++e++D₁ ∧ D₃=H++t ∧
      (H=[] ∨ e=[]) ∧ e++t=K := by
  rcases List.append_eq_append_iff.mp same with ⟨H,h,j⟩|⟨e,h,j⟩
  · exact ⟨A,H,[],K,h,by simpa using lp,j,.inr rfl,by simp⟩
  · exact ⟨A',[],e,D₃,by simp,by rw [lp,h],by simp,.inl rfl,j.symm⟩


theorem soft_cut {T₀ : TowerFull m n 10 0 (k : ℕ∞)}
    {L u R v : Wd m} {N : ℕ}
    (hn : 150 ≤ n) (rt : Selection.Root T₀ k a) (can : L++u++R ∈ T₀.Can k)
    (occ : ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).MaxOcc L u R)
    (hu : u <+: (List.replicate N a).flatten)
    (hτu : 10*a.length ≤ u.length) (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
      ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R') ∨
    (∃ L' H E₃ Z, T₀.can k (L++v++R) = L'++(H++E₃)++Z ∧ TurnTail n 10 a u R Z ∧
      n*a.length < u.length+20*a.length ∧ SoftLoss T₀ L u R a L' H E₃ Z) := by
  let T := setData T₀ (withRoots T₀)
  let τ := 10
  let i := k
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T₀).Rel = Selection.nextRel T₀ k := rfl
  have ha := (at_root sel pos).mpr rt
  have hA : L++u++R ∈ T.Can k := by
    unfold T;rw [setData_Can_of_le T₀ (withRoots T₀) le_rfl];exact can
  have hi : (i : ℕ∞) ≤ (k : ℕ∞) := le_rfl
  have h3 := selected_ih3 T₀ (withRoots T₀) pos sel
  have hS := T.toTower.sideFree_zero k h3
  have hτn : τ ≤ n := by unfold τ;omega
  have hmL : ∀ (L₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → ¬ FracPower a ([c] ++ u) := by
    intro X c h f
    have := (occ.2 [c] [] X R h (by simp) ⟨a,ha,by simpa using f⟩).1
    contradiction
  have hmR : ∀ (R₀ : Wd m) (c : Fin m × Bool), R = [c] ++ R₀ → ¬ FracPower a (u ++ [c]) := by
    intro X c h f
    have := (occ.2 [] [c] L X (by simp) h ⟨a,ha,by simpa using f⟩).2
    contradiction
  rcases lt_or_ge (n*a.length) (u.length+20*a.length) with price|low
  swap
  · rcases hv with eq|eq
    · let S := invRev v
      have e : v = invRev S := FreeGroup.invRev_invRev.symm
      have hc : (T.toTower.ctxS (k+1) 10).IsCompl a u v :=
        ⟨S,eq,by exact (show winv TowerGlue.linv S = v from by rw [TowerGlue.winv_linv];exact e.symm).symm⟩
      exact .inl ((selected_axioms pos sel).lemma_4_25 a ha L u R v hA occ hc hτu (by change u.length+2*(10*a.length) ≤ n*a.length;omega))
    have := rt.prim.length_pos
    rw [eq,List.length_append,length_flatten_replicate] at low;omega
  obtain ⟨hal, hn, hpr, hcr, hrel⟩ := T.toTower.root_facts h3 ha
  have hul : u.length ≤ N * a.length := by
    have h := hu.length_le
    rw [length_flatten_replicate] at h
    exact h
  have hτN : τ ≤ N := Nat.le_of_mul_le_mul_right (by omega) hal
  have hpre : (List.replicate τ a).flatten <+: u :=
    List.prefix_of_prefix_length_le (TowerFull.pow_prefix_le hτN) hu
      (by rw [length_flatten_replicate]; exact hτu)
  have hcanv := T.can_turn_eq hi (L := L) (Rr := R) hv
  have hmL' : ∀ (L₀ a₀ : Wd m) (c : Fin m × Bool), L = L₀ ++ [c] → a ≠ a₀ ++ [c] := by
    intro L₀ a₀ c hL hac
    apply hmL L₀ c hL
    obtain ⟨t, ht⟩ := hu
    refine ⟨N + 1, a₀, t, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← ht, hac]
    simp only [List.append_assoc]
  obtain ⟨u₁, hu₁⟩ := hpre
  have hLw : L ++ (List.replicate τ a).flatten ++ (u₁ ++ R) ∈ T.Can i := by
    rw [← hu₁] at hA
    simpa only [List.append_assoc] using hA
  have hpre : (List.replicate τ a).flatten <+: u := ⟨u₁, hu₁⟩
  obtain ⟨A₁, D₁, D₂, D₃, v₀, Y, P⟩ := T.turnP1_exists hi h3 hS hτn ha hLw hmL'
  have hlen := P.len
  have hD₂ := P.hD₂
  rcases Nat.lt_or_ge u.length v₀.length with hlt | hge
  ·
    have hpu : u <+: FreeGroup.invRev v₀ :=
      S44b.prefix_pow_comparable hu P.inv_v₀ (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨t, ht⟩ := hpu
    have htl : u.length + t.length = v₀.length := by
      have := congrArg List.length ht
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    have htne : t ≠ [] := by
      intro e
      rw [e] at htl
      simp only [List.length_nil] at htl
      omega
    obtain ⟨A', E₁, E₂, E₃, B', triE, hRE, hPE, hc⟩ := P.caseA hi hpre hA hmR ht htne
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have htl' : (FreeGroup.invRev t).length = t.length := FreeGroup.invRev_length
    rcases Nat.lt_or_ge E₁.length t.length with hE | hE
    ·
      left
      have hEs : E₁ <:+ FreeGroup.invRev t :=
        List.suffix_of_suffix_length_le (by rw [hPE]; exact List.suffix_append _ _)
          (List.suffix_append _ _) (by omega)
      obtain ⟨v', hv'⟩ := hEs
      have hv'l : v'.length + E₁.length = t.length := by
        have := congrArg List.length hv'
        rw [List.length_append] at this
        omega
      have hv'ne : v' ≠ [] := by
        intro e
        rw [e] at hv'l
        simp only [List.length_nil] at hv'l
        omega
      have hA'e : A' = A₁ ++ D₃ ++ v' := by
        rw [← hv', ← List.append_assoc] at hPE
        exact (List.append_cancel_right hPE).symm
      have hvD : v = D₂ ++ v' ++ E₁ := by
        rcases hv with hv | hv
        · have hb := Tower.invRev_pow_eq hv
          rw [FreeGroup.invRev_invRev] at hb
          have hv₀ : v₀ = FreeGroup.invRev t ++ FreeGroup.invRev u := by
            have h := congrArg FreeGroup.invRev ht
            rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev] at h
            exact h.symm
          have h5 := P.hv₀
          rw [hb, hv₀, ← hv'] at h5
          simp only [← List.append_assoc] at h5
          exact (List.append_cancel_right h5).symm
        · exfalso
          have := congrArg List.length hv
          rw [List.length_append, length_flatten_replicate] at this
          omega
      exact ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hA'e] at hres;exact hres, hv'ne, P.tri, triE⟩⟩
    ·
      right
      have hts : FreeGroup.invRev t <:+ E₁ :=
        List.suffix_of_suffix_length_le (List.suffix_append _ _)
          (by rw [hPE]; exact List.suffix_append _ _) (by omega)
      obtain ⟨e, he⟩ := hts
      have hAe : A₁ ++ D₃ = A' ++ e := by
        rw [← he, ← List.append_assoc] at hPE
        exact List.append_cancel_right hPE
      have tail : TurnTail n τ a u R B' :=
        ⟨[], List.nil_suffix, Or.inl rfl, by rw [hRE, List.nil_append]; exact List.suffix_append _ _⟩
      obtain ⟨L',H,K,t',eqL,lp,ld,opt,kk⟩ := absorb_split hAe P.hL
      have same : T.can i (L++v++R) = T₀.can k (L++v++R) :=
        congrFun (setData_can_of_le T₀ (withRoots T₀) le_rfl) _
      refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
        D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inl ⟨?_,hRE⟩⟩
      exact ⟨_,by rw [kk];exact he⟩
  ·
    right
    have hpv : FreeGroup.invRev v₀ <+: u :=
      S44b.prefix_pow_comparable P.inv_v₀ hu (by rw [FreeGroup.invRev_length]; omega)
    obtain ⟨s, hs⟩ := hpv
    have hsl : v₀.length + s.length = u.length := by
      have := congrArg List.length hs
      rw [List.length_append, FreeGroup.invRev_length] at this
      exact this
    obtain ⟨x, A', E₁, E₂, E₃, B', triE, hPE, hQE, red, hc⟩ := P.soft_caseB hi hpre hA hs.symm
    have hres : T.can i (L ++ v ++ R) = A' ++ E₃ ++ B' := hcanv.trans hc
    have tail : TurnTail n τ a u R B' :=
      ⟨s, ⟨_, hs⟩, Or.inr (by omega), ⟨FreeGroup.invRev x ++ E₂, hQE.symm⟩⟩
    have join : A₁++D₃=A'++(E₁++x) := by rw [hPE,List.append_assoc]
    obtain ⟨L',H,K,t',eqL,lp,ld,opt,kk⟩ := absorb_split join P.hL
    have same : T.can i (L++v++R) = T₀.can k (L++v++R) :=
      congrFun (setData_can_of_le T₀ (withRoots T₀) le_rfl) _
    refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
      D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inr ⟨s,x,⟨_,hs⟩,by omega,kk,hQE,?_,v₀,Y,N,A₁,P,hs.symm,hu,can,by omega⟩⟩
    rwa [←eqL,←hPE]

end Burnside253.Paths.Track


