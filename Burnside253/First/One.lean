-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only
Parts adapted from M. Matveeva's LowRank.lean and LowRankB.lean. -/
import Burnside253.First.Action
import Burnside253.First.NFPow
namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d Burnside253.Stage
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
variable {m n τ : ℕ} (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞))
theorem rel1_letter (c : Fin m × Bool) : List.replicate n c ∈ relDef T := by
  unfold relDef
  refine ⟨[c], by rw [List.flatten_replicate_singleton], ?_, rfl⟩
  show FreeGroup.IsReduced (List.replicate n c ++ List.replicate n c)
  rw [← List.replicate_add]
  exact isReduced_rep _ _

theorem relN_normal (D : RankData m) : (relN (setData T D).Rel (0 + 1)).Normal := by
  unfold relN
  exact Subgroup.normalClosure_normal

theorem relN_letter (D : RankData m) (hD : D.Rel = relDef T) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate n c) ∈ relN (setData T D).Rel (0 + 1) := by
  apply Subgroup.subset_normalClosure
  refine ⟨_, ⟨0 + 1, le_rfl, ?_⟩, rfl⟩
  rw [setData_rel_succ, hD]
  exact rel1_letter T c
theorem fr_run (D : RankData m) (hD : D.Rel = relDef T) {α : ℕ} (hα : 1 ≤ α) (p : ℕ)
    (e : Fin m × Bool) : FreeMod n (setData T D).Rel α (0 + 1) (List.replicate p e) := by
  refine ⟨isReduced_rep p e, fun V hV hVr hin => ?_⟩
  have hV0 : V ≠ [] := by
    rintro rfl
    exact absurd (hV [] 0 rfl) (by omega)
  have hVe : ∀ x ∈ V, x = e := by
    intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, α = j + 1 := ⟨α - 1, by omega⟩
    have : x ∈ (List.replicate (j + 1) V).flatten := by
      rw [List.replicate_succ, List.flatten_cons]
      exact List.mem_append_left _ hx
    exact eq_of_mem_rep (hin.subset this)
  have hVr' : V = (List.replicate V.length [e]).flatten := by
    rw [List.flatten_replicate_singleton]
    exact List.eq_replicate_iff.mpr ⟨rfl, hVe⟩
  have h1 : V.length = 1 := hV _ _ hVr'
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp h1
  have hxe : x = e := hVe x (by simp)
  apply hVr 1 le_rfl le_rfl
  rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hD, List.flatten_replicate_singleton, hxe]
  exact rel1_letter T e


theorem NF.reverse {X : Wd m} (h : NF n X) : NF n (FreeGroup.invRev X) := by
  refine ⟨BurnsideOdd.isReduced_invRev h.1, fun c k hk => ?_⟩
  have h' := BurnsideOdd.infix_invRev hk
  rw [invRev_rep] at h'
  exact h.2 _ _ h'

variable (hτ : 5 ≤ τ) (hn : 3 ≤ n) (hodd : n % 2 = 1) (hT : T.toTower.RelSpecUpTo 0)
include hτ hn hodd hT

theorem mem_can1_iff {A : Wd m} : A ∈ (base T).Can ↔ NF n A := Iff.rfl
theorem can_self_of_nf {A : Wd m} (h : NF n A) : (base T).can A = A := can1_fix h

theorem comp_ih8 (A B : Wd m) :
    (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ relN (setData T (base T)).Rel (0 + 1) ↔
       (base T).can A = (base T).can B := by
  have hNn := relN_normal T (base T)
  have hN := relN_letter T (base T) rfl
  change _ ↔ can1 n A = can1 n B
  constructor
  · intro h
    have hh := MonoidHom.mem_ker.mp (le_kernel hn hodd T h)
    rw [map_mul,map_inv,inv_mul_eq_one] at hh
    rw [← eval_nil hn hodd A, ← eval_nil hn hodd B, hh]
  · intro h
    have ha := pi_eq_iff.mpr (can1_mem hodd hN A)
    have hb := pi_eq_iff.mpr (can1_mem hodd hN B)
    rw [h] at ha
    exact pi_eq_iff.mp (ha.trans hb.symm)

theorem canon : Canonical T (base T) := by
  have h8 := comp_ih8 T hτ hn hodd hT
  have sub : (base T).Can ⊆ T.Can 0 :=
    fun _ h => T.toTower.mem_can_zero_of_isReduced ((mem_can1_iff T hτ hn hodd hT).mp h).1
  refine ⟨relSpec_of T _ rfl, ?_, ?_, sub, ?_, fun _ h => can1_fix h, ?_, h8, ?_⟩
  · intro A
    apply (h8 A _).mp
    rw [T.can_zero, FreeGroup.reduce.self, inv_mul_cancel]
    exact one_mem _
  · ext A
    exact ⟨fun h => ⟨A, sub h, can1_fix h⟩, by
      rintro ⟨B,_,rfl⟩
      exact nf_can1 hn hodd B⟩
  · intro A hA hb
    refine ⟨T.toTower.mem_can_isReduced le_rfl hA, fun c j hj => ?_⟩
    have hr : (List.replicate n [c]).flatten ∈ (base T).Rel := by
      rw [List.flatten_replicate_singleton]
      exact rel1_letter T c
    have he := hb [c] (List.replicate j c) hr
      ⟨j, by rw [List.flatten_replicate_singleton]⟩ hj
    simp only [List.length_replicate,List.length_singleton,mul_one] at he
    omega
  · intro A
    have hnrm := relN_normal T (base T)
    have hx := pi_eq_iff.mpr (can1_mem hodd (relN_letter T (base T) rfl) A)
    have hy : (base T).can (FreeGroup.invRev (can1 n A)) = FreeGroup.invRev (can1 n A) :=
      can1_fix (nf_can1 hn hodd A).reverse
    refine Eq.trans ((h8 _ _).mp ?_) hy
    rw [← pi_eq_iff, ← FreeGroup.inv_mk, ← FreeGroup.inv_mk, map_inv, map_inv,hx]
  · intro A u hA hu hne hmem
    have h := (h8 [] u).mp (by
      rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, inv_one,one_mul]
      exact hmem)
    change [] = can1 n u at h
    exact hne ((can1_fix ((show NF n A from hA).infix hu)).symm.trans h.symm)
theorem tailFree_rank1 : Ind12.TailFree T (base T) := by
  intro A A₁ hA hpre
  rw [mem_can1_iff T hτ hn hodd hT] at hA
  refine ⟨A₁, [], List.prefix_refl _, ?_, S71d.freeMod_nil' _ (by omega)⟩
  rw [List.append_nil]
  exact can_self_of_nf T hτ hn hodd hT (hA.infix hpre.isInfix)

theorem prop719Nil_rank1 :
    S71d.Prop719Nil T (base T) (S71d.Fr1 T (base T)) := by
  intro A B A'' B'' hA hB hA'' hB'' hW
  rw [mem_can1_iff T hτ hn hodd hT] at hA hB
  have nA := hA.infix hA''.isInfix
  have nB := hB.infix hB''.isInfix
  have hWr : FreeGroup.IsReduced (A'' ++ B'') := T.toTower.mem_can_isReduced le_rfl hW
  have hτ1 : 1 ≤ τ - 1 := by omega
  by_cases hnf : NF n (A'' ++ B'')
  · refine ⟨A'', [], B'', List.prefix_refl _, List.suffix_refl _, ?_,
      S71d.freeMod_nil' _ hτ1, fun _ _ => can_self_of_nf T hτ hn hodd hT hnf⟩
    rw [List.append_nil]
    exact can_self_of_nf T hτ hn hodd hT hnf
  · have : ∃ c k, List.replicate k c <:+: A'' ++ B'' ∧ n ≤ 2 * k := by
      by_contra hno
      apply hnf
      refine ⟨hWr, fun c k hk => ?_⟩
      by_contra h2
      exact hno ⟨c, k, hk, by omega⟩
    obtain ⟨c, k, hk, hkn⟩ := this
    obtain ⟨A₀, a, eA, hA₀⟩ := exists_run_suffix c A''
    obtain ⟨b, B₀, eB, hB₀⟩ := exists_run_prefix c B''
    have eW : A'' ++ B'' = A₀ ++ List.replicate (a + b) c ++ B₀ := by
      rw [eA, eB, List.replicate_add]
      simp only [List.append_assoc]
    have ha : 2 * a < n := nA.2 c a (by rw [eA]; exact List.infix_append_right)
    have hb : 2 * b < n := nB.2 c b (by rw [eB]; exact List.infix_append_left)
    have hk1 : 1 ≤ k := by omega
    rw [eW] at hk
    have hab : k ≤ a + b := by
      rcases run_split hA₀ hB₀ hk with h | h | h
      · have := nA.2 c k (by rw [eA]; exact h.trans List.infix_append_left); omega
      · have := nB.2 c k (by rw [eB]; exact h.trans List.infix_append_right); omega
      · exact h
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    set p := n - (a + b) with hp
    have hp1 : 1 ≤ p := by omega
    have hp2 : 2 * p < n := by omega
    have jA : ∀ x ∈ A₀.getLast?, ∀ y ∈ (List.replicate p (li c)).head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hy' : y = li c := eq_of_mem_rep (List.mem_of_head? hy)
      rw [hy'] at exy
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have hred : FreeGroup.IsReduced (A₀.dropLast ++ x :: c :: List.replicate a' c) := by
        have e1 : A₀ = A₀.dropLast ++ [x] :=
          (List.dropLast_append_getLast? x hx).symm
        have := hA''.isInfix
        have h2 := FreeGroup.IsReduced.infix hA.1 hA''.isInfix
        rw [eA, e1] at h2
        simpa [List.replicate_succ] using h2
      have := adj_eq hred exy
      rw [this] at hx
      exact hA₀ hx
    have jB : ∀ x ∈ (A₀ ++ List.replicate p (li c)).getLast?, ∀ y ∈ B₀.head?, x.1 ≠ y.1 := by
      intro x hx y hy exy
      have hx' : x = li c := by
        rw [List.getLast?_append, List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))] at hx
        simp at hx
        exact hx.symm
      rw [hx'] at exy
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain ⟨B₁, rfl⟩ : ∃ B₁, B₀ = y :: B₁ := by
        cases B₀ with
        | nil => simp at hy
        | cons y' B₁ => simp at hy; exact ⟨B₁, by rw [hy]⟩
      have hred : FreeGroup.IsReduced (List.replicate b' c ++ c :: y :: B₁) := by
        have h2 := FreeGroup.IsReduced.infix hB.1 hB''.isInfix
        rw [eB] at h2
        simpa [List.replicate_succ'] using h2
      have := adj_eq hred exy
      rw [← this] at hB₀
      exact hB₀ rfl
    have nW' : NF n (A₀ ++ List.replicate p (li c) ++ B₀) :=
      NF.append (NF.append (nA.infix (by rw [eA]; exact List.infix_append_left))
        (nf_rep _ hp2) jA) (nB.infix (by rw [eB]; exact List.infix_append_right)) jB
    have hcan : (base T).can (A'' ++ B'') =
        A₀ ++ List.replicate p (li c) ++ B₀ := by
      rw [← can_self_of_nf T hτ hn hodd hT nW']
      have h8 := comp_ih8 T hτ hn hodd hT (A'' ++ B'')
        (A₀ ++ List.replicate p (li c) ++ B₀)
      have := relN_normal T (base T)
      refine h8.mp ?_
      rw [eW]
      exact flip_mem (relN_letter T _ rfl) A₀ B₀ c (by omega)
    refine ⟨A₀, List.replicate p (li c), B₀, ⟨_, eA.symm⟩, ⟨_, eB.symm⟩, hcan,
      fr_run T _ rfl hτ1 p (li c), fun h1 _ => ?_⟩
    exfalso
    have := congrArg List.length eA
    rw [h1, List.length_append, List.length_replicate] at this
    omega

theorem ih11_rank1 : ∀ (A L₁ R₁ L₂ R₂ : Wd m), Primitive A → CycRed A →
    (∀ j, j ≤ 0 + 1 → (List.replicate n A).flatten ∉
      (setData T (base T)).Rel j) →
    L₁ ++ (List.replicate τ A).flatten ++ R₁ ∈ (base T).Can →
    L₂ ++ (List.replicate τ A).flatten ++ R₂ ∈ (base T).Can →
    ∀ N, τ ≤ N → L₁ ++ (List.replicate N A).flatten ++ R₂ ∈ (base T).Can := by
  intro A L₁ R₁ L₂ R₂ hp hc hrel h1 h2 N hN
  rw [mem_can1_iff T hτ hn hodd hT] at h1 h2 ⊢
  have hAr : FreeGroup.IsReduced A := FreeGroup.IsReduced.infix hc List.infix_append_left
  obtain ⟨a₀, A', rfl⟩ : ∃ a₀ A', A = a₀ :: A' := by
    cases A with
    | nil => exact absurd (hp [] 0 rfl) (by omega)
    | cons a₀ A' => exact ⟨a₀, A', rfl⟩
  have hbr : ∃ x y, [x, y] <:+: a₀ :: A' ∧ x.1 ≠ y.1 := by
    by_contra hno
    have hno' : ∀ x y, [x, y] <:+: a₀ :: A' → x.1 = y.1 := by
      intro x y hxy
      by_contra h3
      exact hno ⟨x, y, hxy, h3⟩
    have hall := all_eq_of_no_break hAr hno'
    have e : a₀ :: A' = (List.replicate (a₀ :: A').length [a₀]).flatten := by
      rw [List.flatten_replicate_singleton]
      exact List.eq_replicate_iff.mpr ⟨rfl, hall⟩
    have hl := hp _ _ e
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl
    apply hrel 1 le_rfl
    rw [show (1 : ℕ) = 0 + 1 from rfl, setData_rel_succ, hx]
    show List.flatten (List.replicate n [x]) ∈ relDef T
    rw [List.flatten_replicate_singleton]
    exact rel1_letter T x
  obtain ⟨x, y, hxy, hne⟩ := hbr
  set A := a₀ :: A'
  have hτ2 : 2 ≤ τ := by omega
  have hAA : NF n (A ++ A) := by
    refine h1.infix ?_
    have := pow_prefix L₁ R₁ A (j := 2) (t := τ) (by omega)
    rw [flatten_rep_two] at this
    exact List.infix_append_right.trans this
  have hL : ∀ j, NF n (L₁ ++ (List.replicate (j + 1) A).flatten) := by
    intro j
    induction j with
    | zero => exact h1.infix (pow_prefix L₁ R₁ A (by omega))
    | succ i ih =>
      have e : L₁ ++ (List.replicate (i + 1 + 1) A).flatten =
          (L₁ ++ (List.replicate i A).flatten) ++ A ++ A := by
        rw [flatten_rep_succ, flatten_rep_succ]
        simp only [List.append_assoc]
      rw [e]
      refine NF.glue ?_ hAA hxy hne
      rw [flatten_rep_succ] at ih
      simpa only [List.append_assoc] using ih
  obtain ⟨i, rfl⟩ : ∃ i, N = i + 1 := ⟨N - 1, by omega⟩
  have e : L₁ ++ (List.replicate (i + 1) A).flatten ++ R₂ =
      (L₁ ++ (List.replicate i A).flatten) ++ A ++ R₂ := by
    rw [flatten_rep_succ]
    simp only [List.append_assoc]
  rw [e]
  refine NF.glue ?_ ?_ hxy hne
  · have := hL i
    rw [flatten_rep_succ] at this
    simpa only [List.append_assoc] using this
  · refine h2.infix ?_
    have := pow_suffix L₂ R₂ A (j := 1) (t := τ) (by omega)
    rwa [flatten_rep_one] at this

theorem ih13_rank1 : ∀ (A : Wd m),
    FreeGroup.mk A ^ n ∉ relN (setData T (base T)).Rel (0 + 1) →
    ∃ (K M₀ : ℕ) (W Z At : Wd m), K ≤ M₀ ∧
      (∀ M, M₀ ≤ M → (base T).can (List.replicate M A).flatten =
        W ++ (List.replicate (M - K) At).flatten ++ Z) ∧
      ∃ g : FreeGroup (Fin m), g * FreeGroup.mk A * g⁻¹ * (FreeGroup.mk At)⁻¹ ∈
        relN (setData T (base T)).Rel (0 + 1) := by
  intro A hA
  have hNn := relN_normal T (base T)
  have hN := relN_letter T (base T) rfl
  have hAB : QuotientGroup.mk' (relN (setData T (base T)).Rel (0 + 1))
      (FreeGroup.mk A) = QuotientGroup.mk' _ (FreeGroup.mk (can1 n A)) :=
    pi_eq_iff.mpr (can1_mem hodd hN A)
  have hpow : QuotientGroup.mk' (relN (setData T (base T)).Rel (0 + 1))
      (FreeGroup.mk (can1 n A)) ^ n ≠ 1 := by
    rw [← hAB, ← map_pow]
    intro h
    exact hA (pi_one_iff.mp h)
  obtain ⟨K, M₀, W, Z, At, hK, hM, g, hg⟩ := ih13_core hodd hN (nf_can1 (by omega) hodd A) hpow
  refine ⟨K, M₀, W, Z, At, hK, fun M hM' => ?_, g, ?_⟩
  · obtain ⟨hnf, heq⟩ := hM M hM'
    rw [← can_self_of_nf T hτ hn hodd hT hnf]
    refine (comp_ih8 T hτ hn hodd hT _ _).mp ?_
    rw [← pi_eq_iff, heq, mk_pow_flatten, map_pow, hAB]
  · rw [← pi_one_iff]
    simp only [map_mul, map_inv]
    rw [hAB, mul_inv_eq_one, ← hg]
    simp only [map_mul, map_inv]

end Burnside253.First
