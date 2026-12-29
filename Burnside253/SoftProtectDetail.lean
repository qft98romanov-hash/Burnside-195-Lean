import Burnside253.SoftProtectThird
import Burnside253.SideGridSoftCut
-- SPDX-License-Identifier: GPL-3.0-only

/-! Keep the actual first product even for large complementary turns.
In the absorption case remember both ends of the free cancellation. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

def Type2Info (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L M R : Wd m) : Prop :=
  ∃ v d₁ d₂ d₃ H e₁ e₂ e₃ v₀ Y, M=d₃++H++e₃ ∧ u++invRev v=(List.replicate n a).flatten ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q v L d₁ d₂ d₃ H e₁ e₂ e₃ R ∧
    (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y

def Type3Info (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L H Y : Wd m) : Prop :=
  ∃ d₁ d₂ d₃ e₁ e₂ v₀ Y₀ K,
    (setData T (withRoots T)).TurnP1 k a P L d₁ d₂ d₃ v₀ Y₀ ∧
    d₃=H++e₁++K ∧ u=invRev v₀++invRev K++e₂++Y ∧
    FreeGroup.reduce ((L++H++e₁)++(e₂++(Y++Q)))=(L++H++e₁)++(e₂++(Y++Q))

def Detail (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a L M R : Wd m) : Prop :=
  (L=P ∧ R=Q ∧ FracPower a M) ∨
  Type2Info T P u Q a L M R ∨
  ∃ H E Y, M=H++E++Y ∧ Y <:+ u ∧
    Sec72.Free (nextRoots T one).set 10 H ∧
    Sec72.Free (nextRoots T one).set 10 E ∧
    Sec72.Free (nextRoots T one).set 10 Y ∧
    (H≠[] → Y≠[] → R=Q ∧ Type3Info T P u Q a L H Y)

def ExactSpans (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (P u Q a X : Wd m) : Prop :=
  ∃ L M R, X=L++M++R ∧ L <+: P ∧ R <:+ Q ∧ Seam (nextRoots T one) L M R ∧
    SoftParts T P u Q a L M R ∧ Detail T one P u Q a L M R

def DetailedShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (X Z U M V : Wd m) : Prop :=
  Sec72.Free (nextRoots T one).set 10 M ∨
  (∃ P x E y Q a i, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ (x++E++y) <+: (List.replicate i a).flatten ∧
    P++(x++E++y)++Q ∈ T.Can k ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SoftParts T P (x++E++y) Q a U M V ∧ Detail T one P (x++E++y) Q a U M V)

theorem exact_cut {T₀ : TowerFull m n 10 0 (k : ℕ∞)}
    {L u R v : Wd m} {N : ℕ}
    (hn : 150 ≤ n) (rt : Selection.Root T₀ k a) (can : L++u++R ∈ T₀.Can k)
    (occ : ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).MaxOcc L u R)
    (hu : u <+: (List.replicate N a).flatten)
    (hτu : 10*a.length ≤ u.length) (hv : TurnCompl n a u v) :
    (∃ L' D₁ D₂ D₃ v' E₁ E₂ E₃ R',
      ((setData T₀ (withRoots T₀)).toTower.ctxS (k+1) 10).Type2 L R v L' D₁ D₂ D₃ v' E₁ E₂ E₃ R' ∧
      u++invRev v=(List.replicate n a).flatten ∧
      ∃ v₀ Y, (setData T₀ (withRoots T₀)).TurnP1 k a L L' D₁ D₂ D₃ v₀ Y) ∨
    (∃ L' H E₃ Z, T₀.can k (L++v++R) = L'++(H++E₃)++Z ∧ TurnTail n 10 a u R Z ∧
      n*a.length < u.length+20*a.length ∧ SoftLoss T₀ L u R a L' H E₃ Z ∧
      (∀ Y, H ≠ [] → Y ≠ [] → Z=Y++R → Type3Info T₀ L u R a L' H Y)) := by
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
      refine ⟨A₁, D₁, D₂, D₃, v', E₁, E₂, E₃, B',
        ⟨P.hL, hRE, hvD, by rw [hA'e] at hres;exact hres, hv'ne, P.tri, triE⟩,?_,v₀,Y,P⟩
      rcases hv with hv|hv
      · exact hv
      have := congrArg List.length hv
      rw [List.length_append,length_flatten_replicate] at this
      omega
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
      have price : n*a.length < u.length+20*a.length := by
        have htfrac : FracPower (invRev a) (invRev t) := by
          have sub := fracPower_invRev (show FracPower a t from ⟨n,
            List.infix_append_right.trans (show u++t <+: (List.replicate n a).flatten by
             rw [ht];exact P.inv_v₀).isInfix⟩)
          exact sub
        have hf := soft_side (one:=pos) (T:=T₀) (A:=E₁) ⟨_,_,_,triE,.inl rfl⟩
        have lt := Sec72.Free.bnd (nextRoots T₀ pos).rotate
          (show invRev a ∈ (nextRoots T₀ pos).set from rt.inverse le_rfl) hf _ (show invRev t <:+ E₁ from ⟨e,he⟩).isInfix htfrac
        rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at lt
        omega
      refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
        ⟨D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inl ⟨?_,hRE⟩⟩,?_⟩
      · exact ⟨_,by rw [kk];exact he⟩
      intro J _ ne e
      have len := congrArg List.length hRE
      rw [e,List.length_append,List.length_append] at len
      exact False.elim (ne (List.eq_nil_of_length_eq_zero (by omega)))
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
    have price : n*a.length < u.length+20*a.length := by
      omega
    refine ⟨L',H,E₃,B',by rw [←same,hres,eqL,List.append_assoc L' H E₃],tail,price,
      ⟨D₁,D₂,D₃,E₁,E₂,K,t',P.tri,triE,lp,ld,opt,.inr ⟨s,x,⟨_,hs⟩,by omega,kk,hQE,?_,v₀,Y,N,A₁,P,hs.symm,hu,can,by omega⟩⟩,?_⟩
    · rwa [←eqL,←hPE]
    intro J nh _ e
    have en := opt.resolve_left nh
    rw [en,List.nil_append] at kk
    have le : L'=A₁ := by
      rw [en,List.append_nil] at lp
      exact (List.append_cancel_right (lp.symm.trans P.hL))
    subst L'
    rw [e,←List.append_assoc _ J] at hQE
    have sc := List.append_cancel_right hQE
    refine ⟨_,_,_,E₁,E₂,_,_,x,P,by rw [ld,kk,List.append_assoc],?_,?_⟩
    · rw [←hs,sc];simp only [List.append_assoc]
    rw [hPE,hQE,eqL,e] at red
    rw [List.append_assoc _ J R] at red
    refine Eq.trans ?_ red
    apply FreeGroup.reduce.sound
    simp only [←FreeGroup.mul_mk,←FreeGroup.inv_mk]
    group

end Protect
end Burnside253.Paths.Track





