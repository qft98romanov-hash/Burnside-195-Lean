-- Adapted from Burnside367.Limit. GPL-3.0-only. Changes in CHANGES.md.
import Burnside253.Powers
import Burnside253.Rotation
import Burnside253.Tight
import Burnside253.Subword

/-! Stabilisation and the Burnside quotient. No inter-rank
refinement of triangles. The inherited rank-two restriction in RelSpecAt
is deliberately excluded. -/
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}

open Packing in
theorem period_estimate (T : Tower m n 10 0 R) (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K-γ) At).flatten ++ S) :
    ∀ q, score (Rt T (i+1)) (At.rotate q) ≤ score (Rt T (i+1)) (T.can i A) + 31 :=
  period_bound T hn hi h3 (score _) (mono _) (cut (rt_rot T h3))
    (fun h => Packing.right (rt_rot T h3) h) (Packing.add _) hcan

open Tight

theorem tight_period (T : Tower m n 10 0 R) (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h3 : T.IH3At (i+1))
    {A Tw At S : Wd m} {γ : ℕ}
    (hcan : ∀ K, γ ≤ K → T.can i (List.replicate K A).flatten =
      Tw ++ (List.replicate (K-γ) At).flatten ++ S) :
    ∀ q, score (Rt T (i+1)) (At.rotate q) ≤ score (Rt T (i+1)) (T.can i A) + 20 :=
  period_bound T hn hi h3 (score _) (mono _) (cut (S:=Rt T (i+1)))
    (fun h => Tight.right (rt_rot T h3) h) (Tight.add _) hcan

variable (T : TowerFull m n 10 0 ⊤)

theorem eventual_zero (U : Wd m) :
    ∃ i₀, ∀ j, i₀ ≤ j → score (Rt T.toTower (j+1)) U = 0 := by
  obtain ⟨r, hr⟩ := S8b.exists_bound (List.finite_length_le (Fin m × Bool) U.length)
    (fun b k => ∀ j, (List.replicate n b).flatten ∈ T.Rel j → j ≤ k)
    (by
      intro b _
      by_cases h : ∃ j₀, (List.replicate n b).flatten ∈ T.Rel j₀
      · obtain ⟨j₀, hj₀⟩ := h
        refine ⟨j₀, fun j hj => ?_⟩
        by_contra hlt
        exact Set.disjoint_left.mp (T.ih3_disj j j₀ le_top le_top (by omega)) hj hj₀
      · exact ⟨0, fun j hj => absurd ⟨j, hj⟩ h⟩)
  refine ⟨r, fun j hj => ?_⟩
  have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
  apply Tight.zero (rt_rot T.toTower h3) (le_refl 10)
  intro b hb hin
  have hl := hin.length_le
  rw [length_flatten_replicate] at hl
  obtain ⟨k, hk, hP⟩ := hr b (show b.length ≤ U.length by omega)
  have := hP (j + 1) hb
  omega

/-- New proof without inter-rank refinement of dec. -/
theorem stable_product (hn : 164 ≤ n) {A B : Wd m}
    (hA : ∀ i, A ∈ T.Can i) (hB : ∀ i, B ∈ T.Can i) :
    ∃ r, T.toTower.Stable (A ++ B) r := by
  obtain ⟨a,ha⟩ := eventual_zero T A
  obtain ⟨b,hb⟩ := eventual_zero T B
  refine ⟨max a b, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    have h3 := T.toTower.ih3At (by omega : 1 ≤ j+1) le_top
    have rot := rt_rot T.toTower h3
    have scoreAB := product_bound T.toTower (rk_top j) h3 (score _) (mono _) (cut (S:=Rt T.toTower (j+1)))
      (fun h => Tight.right rot h) A B
    rw [T.ih6 j le_top _ (hA j), T.ih6 j le_top _ (hB j),
        ha j (by omega), hb j (by omega)] at scoreAB
    have keep : T.can j (A ++ B) ∈ T.Can (j+1) := by
      apply T.ih4 j le_top _ (T.toTower.can_mem j le_top _)
      intro u v hu hf hv
      have up := Tight.mono (Rt T.toTower (j+1)) hv
      have hlen := block_lt (S := Rt T.toTower (j+1)) hu
        (rt_prim T.toTower h3 _ hu).length_pos hf
      have z := Nat.mul_le_mul_right u.length
        (show score (Rt T.toTower (j+1)) v + 10 ≤ 30 by omega)
      have z' := Nat.mul_le_mul_right u.length hn
      omega
    rw [T.can_succ j le_top, T.ih6 (j+1) le_top _ keep, ih]

theorem stabilize (hn : 164 ≤ n) :
    ∀ A : Wd m, ∃ r, T.toTower.Stable A r := by
  intro A
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨0, T.toTower.stable_of_can_mem (fun i => ?_)⟩
    rw [T.can_zero, FreeGroup.IsReduced.nil.reduce_eq]
    exact T.toTower.mem_can_of_cubeFree (by omega) FreeGroup.IsReduced.nil
      (Tower.cubeFree_of_length_lt (by simp)) i le_top
  | append_singleton A x ih =>
    obtain ⟨s, hs⟩ := ih
    have hA1 := T.toTower.stable_mem hs
    have hx : ∀ i, [x] ∈ T.Can i := fun i =>
      T.toTower.mem_can_of_cubeFree (by omega) FreeGroup.IsReduced.singleton (Tower.cubeFree_of_length_lt (by simp))
        i le_top
    obtain ⟨r₀, hr₀⟩ := stable_product T hn hA1 hx
    have key : ∀ i, s ≤ i → T.can i (A ++ [x]) = T.can i (T.can s A ++ [x]) := by
      intro i hi
      rw [← T.toTower.can_append_left (rk_top i) A [x], hs i hi]
    refine ⟨max r₀ s, ?_⟩
    intro i hi
    rw [key i (by omega), key (max r₀ s) (Nat.le_max_right _ _), hr₀ i (by omega),
      hr₀ (max r₀ s) (Nat.le_max_left _ _)]

variable (hn : 188 ≤ n)
include hn

/-- No change of literal period in the tail of the tower. -/
theorem keep_period {i γ : ℕ} {U L A Z : Wd m} (hu : U ∈ T.Can i)
    (hz : score (Rt T.toTower (i+1)) U = 0)
    (hne : FreeGroup.mk U ^ n ∉ T.toTower.N (i+1))
    (hc : Conj (T.toTower.N (i+1)) U A)
    (hshape : ∀ K, γ ≤ K → T.can i (List.replicate K U).flatten =
      L ++ (List.replicate (K-γ) A).flatten ++ Z) :
    ∃ (b : ℕ) (P Q : Wd m), ∀ K, b ≤ K → T.can (i+1) (List.replicate K U).flatten =
      P ++ (List.replicate (K-b) A).flatten ++ Q := by
  have h3 := T.toTower.ih3At (by omega : 1 ≤ i+1) le_top
  have ha : FreeGroup.mk A ^ n ∉ T.toTower.N (i+1) := fun h => hne (conj_pow_mem hc h)
  have hA := cycl_of_ihUpper T.toTower (rk_top i) le_rfl hshape
    (fun h => ha (T.toTower.N_mono (Nat.le_succ i) h))
  have bd : ∀ N, Bounded T.toTower (i+1) 32 (List.replicate N A).flatten := by
    intro N a v hrt hf hv
    by_contra! bad
    obtain ⟨q,b,hb,hp⟩ := large_rotation T.toTower h3 (k := 31) ha hrt hf hv bad
    have p := tight_period T.toTower (by omega) (rk_top i) h3 hshape q
    change score (Rt T.toTower (i+1)) (A.rotate q) ≤
      score (Rt T.toTower (i+1)) (T.can i U) + 20 at p
    rw [T.ih6 i le_top _ hu, hz] at p
    have e : Earn (Rt T.toTower (i+1)) (List.replicate 31 b).flatten 22 :=
      .block hb (rt_prim T.toTower h3 _ hb).length_pos ⟨31, List.infix_refl _⟩
        (by rw [length_flatten_replicate])
    have he := e.le.trans (Tight.mono _ hp.isInfix)
    omega
  obtain ⟨b,P,Q,h⟩ := fixed_period T.toTower (by decide : 32 ≤ 32) hn T.ih7 T.ih11 T.ih12 le_top hA ha bd
  exact shape_of_conj T.toTower T.ih7 T.ih11 T.ih12 (rk_top (i+1)) h ha hc

theorem stable_power (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) {U : Wd m} (hall : ∀ j, U ∈ T.Can j) :
    ∃ r, FreeGroup.mk U ^ n ∈ T.toTower.N r := by
  by_contra! hno
  obtain ⟨i₀,hz⟩ := eventual_zero T U
  obtain ⟨K,M,W,Z,A,hKM,hdisp,hconj⟩ := T.ih13 i₀ le_top U (hno i₀)
  have hc : Conj (T.toTower.N i₀) U A := hconj
  have hA : FreeGroup.mk A ^ n ∉ T.toTower.N i₀ := fun h => hno i₀ (conj_pow_mem hc h)
  have step : ∀ k, ∃ (b : ℕ) (P Q : Wd m), ∀ j, b ≤ j →
      T.can (i₀+k) (List.replicate j U).flatten = P ++ (List.replicate (j-b) A).flatten ++ Q := by
    intro k
    induction k with
    | zero =>
      refine ⟨M,W ++ (List.replicate (M-K) A).flatten,Z,fun j hj => ?_⟩
      rw [Nat.add_zero, hdisp j hj, show j-K = (M-K)+(j-M) by omega, flatten_replicate_add,
        List.append_assoc W]
      simp only [List.append_assoc]
    | succ k ih =>
      obtain ⟨b,P,Q,h⟩ := ih
      exact keep_period T hn (i := i₀+k) (hall (i₀+k)) (hz (i₀+k) (Nat.le_add_right _ _)) (hno ((i₀+k)+1))
        (conj_mono (T.toTower.N_mono (show i₀ ≤ i₀+k+1 by omega)) hc) h
  obtain ⟨c,k,hp,hk,he⟩ := S41.exists_primitive_root _ A le_rfl (ne_nil_of_pow_not_mem hA)
  have occ : ∀ i, ∃ B ∈ T.Can i, (List.replicate 10 c).flatten <:+: B := by
    intro i
    obtain ⟨b,P,Q,h⟩ := step i
    have hm := T.toTower.can_mem (i₀+i) le_top (List.replicate (b+10) U).flatten
    rw [h _ (by omega), Nat.add_sub_cancel_left] at hm
    have p : (List.replicate 10 c).flatten <+: (List.replicate 10 A).flatten := by
      rw [he, S41.pow_mul]
      exact S41.pow_prefix_pow c (Nat.le_mul_of_pos_right _ hk)
    exact ⟨_, T.toTower.can_mono_mem (by omega : i ≤ i₀+i) le_top hm,
      p.isInfix.trans ⟨P,Q,rfl⟩⟩
  obtain ⟨r,hr⟩ := T.lemma_8_5 hspec (by decide) (by omega) c hp occ
  apply hno (max i₀ r)
  apply conj_pow_mem (conj_mono (T.toTower.N_mono (Nat.le_max_left i₀ r)) hc)
  rw [he]
  exact pow_mem_of_root (Nat.le_max_right i₀ r) hr

theorem all_powers (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) : T.toTower.Prop86 := by
  intro g
  obtain ⟨r,hr⟩ := stabilize T (by omega) g.toWord
  obtain ⟨k,hk⟩ := stable_power T hn hspec (T.toTower.stable_mem hr)
  have e := T.toTower.can_equiv (rk_top r) g.toWord
  rw [FreeGroup.mk_toWord] at e
  exact ⟨max r k, S8b.pow_mem_of_equiv (T.toTower.N_mono (Nat.le_max_left r k) e)
    (T.toTower.N_mono (Nat.le_max_right r k) hk)⟩

set_option maxRecDepth 4096 in
/-- Equality (17.J), both inclusions. -/
theorem kernel_union (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    T.toTower.K = Subgroup.normalClosure (powers m n) := by
  apply le_antisymm
  · rintro g ⟨j,hg⟩
    change g ∈ relN T.Rel j at hg
    suffices hle : relN T.Rel j ≤ Subgroup.normalClosure (powers m n) from hle hg
    apply Subgroup.normalClosure_le_normal
    rintro x ⟨w,⟨k,_,hw⟩,rfl⟩
    cases k with
    | zero =>
      rw [T.ih3_zero] at hw
      obtain rfl := Set.mem_singleton_iff.mp hw
      exact one_mem _
    | succ k =>
      obtain ⟨a,_,_,rfl⟩ := T.ih3_pow _ le_top (by omega) _ hw
      exact Subgroup.subset_normalClosure ⟨_, Tower.mk_flatten_replicate n a⟩
  · apply Subgroup.normalClosure_le_normal
    intro g hg
    obtain ⟨w,hw⟩ := (show ∃ w : FreeGroup (Fin m), g = w ^ n from hg)
    rw [hw]
    exact all_powers T hn hspec w

theorem infinite_of_tower (hm : 2 ≤ m) (hspec : ∀ r, r ≠ 2 → T.toTower.RelSpecAt r) :
    Infinite (Burnside m n) :=
  T.toTower.infinite_burnside hm (by omega) (all_powers T hn hspec)

end Burnside253
