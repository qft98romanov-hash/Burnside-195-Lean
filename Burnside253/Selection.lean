-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. Uses the list lemmas in BurnsideOdd.Section41.
import BurnsideOdd.Section41
import BurnsideOdd.Section3
import BurnsideOdd.Section44b
import BurnsideOdd.Section72Words
/-! The same rule at every rank after the first. In particular, a cyclic
tenth power of a letter is allowed when that letter has already been
listed. No assumption of the inherited RelSpecAt 2 is made. -/

namespace Burnside253.Selection
open BurnsideOdd

variable {m n i : ℕ} {R : ℕ∞} (T : TowerFull m n 10 0 R)

def Fresh (i : ℕ) (a : Wd m) : Prop :=
  ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j

def Resolved (i : ℕ) (a : Wd m) : Prop :=
  ∀ b : Wd m, Primitive b → CycContains a (List.replicate 10 b).flatten →
    ∃ j, 1 ≤ j ∧ j ≤ i ∧ (List.replicate n b).flatten ∈ T.Rel j

/-- The three clauses of the uniform rule. -/
structure Root (i : ℕ) (a : Wd m) : Prop where
  prim : Primitive a
  red : CycRed a
  fresh : Fresh T i a
  long : ∃ W ∈ T.Can i, (List.replicate (10*n) a).flatten <:+: W
  resolved : Resolved T i a

def nextRel (i : ℕ) : Set (Wd m) :=
  {w | ∃ a, Root T i a ∧ w = (List.replicate n a).flatten}

variable {T} {a b V W x y c : Wd m}

theorem root_iff (hn : 1 ≤ n) :
    (List.replicate n a).flatten ∈ nextRel T i ↔ Root T i a := by
  constructor
  · rintro ⟨b,hb,he⟩
    rw [TowerGlue.flatten_replicate_inj hn he]
    exact hb
  · exact fun h => ⟨a,h,rfl⟩

theorem fresh_of_positive (hn : 1 ≤ n) (hp : Primitive a)
    (h : ∀ j, 1 ≤ j → j ≤ i → (List.replicate n a).flatten ∉ T.Rel j) :
    Fresh T i a := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | pos
  · rw [T.ih3_zero]
    exact fun hmem => S41.pow_ne_nil (List.length_pos_iff.mp hp.length_pos) hn
      (Set.mem_singleton_iff.mp hmem)
  · exact h _ pos hj

theorem square (a : Wd m) : a ++ a <:+: (List.replicate 10 a).flatten := by
  have h := S41.pow_prefix_pow a (by decide : 2 ≤ 10)
  rw [S41.pow_two] at h
  exact h.isInfix

theorem Root.short (h : Root T i a) (hn : 1 ≤ n) :
    ∃ U ∈ T.Can i, (List.replicate 10 a).flatten <:+: U := by
  obtain ⟨U,hu,hin⟩ := h.long
  exact ⟨U,hu,(S41.pow_prefix_pow a (by omega)).isInfix.trans hin⟩

theorem root_of_resolved (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W)
    (hr : Resolved T i V) : Root T i V := by
  have hc : CycRed V :=
    FreeGroup.IsReduced.infix (T.toTower.mem_can_isReduced hi hw) ((square V).trans hin)
  refine ⟨hp,hc,hf,?_,hr⟩
  obtain ⟨L,U,rfl⟩ := hin
  have h := T.pow_mem_can hi hp hc hf hw (N := 10*n) (by omega)
  exact ⟨_,h,L,U,rfl⟩

/-- Descent on the length of the primitive word. At each step, the
smaller tenth power occurs literally in the same canonical word W. -/
theorem root_or_mark (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hw : W ∈ T.Can i)
    (hp : Primitive V) (hf : Fresh T i V) (hin : (List.replicate 10 V).flatten <:+: W) :
    Root T i V ∨ ∃ b, Root T i b ∧ CycContains V (List.replicate 10 b).flatten := by
  suffices aux : ∀ d, ∀ v : Wd m, v.length ≤ d → Primitive v → Fresh T i v →
      (List.replicate 10 v).flatten <:+: W →
      Root T i v ∨ ∃ b, Root T i b ∧ CycContains v (List.replicate 10 b).flatten from
    aux V.length V le_rfl hp hf hin
  intro d
  induction d with
  | zero =>
    intro v hv hprim
    have := hprim.length_pos
    omega
  | succ d ih =>
    intro v hv hprim hfresh hvw
    by_cases hr : Resolved T i v
    · exact .inl (root_of_resolved hn hi hprim hfresh hw hvw hr)
    unfold Resolved at hr
    push Not at hr
    obtain ⟨b,hb,hcy,hno⟩ := hr
    have hlen := hcy.length_le
    rw [length_flatten_replicate] at hlen
    have hpos := hb.length_pos
    have hbw := hcy.infix_double.trans ((square v).trans hvw)
    rcases ih b (by omega) hb (fresh_of_positive hn hb hno) hbw with h | ⟨u,hu,huv⟩
    · exact .inr ⟨b,h,hcy⟩
    · exact .inr ⟨u,hu,cycContains_trans (by decide : 2 ≤ 10) hcy huv⟩

/-- Lemma rk:mark. Hypotheses hf and hnext separately exclude all old
lists and the new list. The conclusion gives a new root, including
when the old rank is one. -/
theorem mark (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hnext : (List.replicate n V).flatten ∉ nextRel T i)
    (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W) :
    ∃ b, Root T i b ∧ CycContains V (List.replicate 10 b).flatten := by
  exact (root_or_mark hn hi hw hp hf hin).resolve_left
    (fun h => hnext ((root_iff hn).mpr h))

theorem Root.excludes (hx : Root T i x) (hy : Root T i y) :
    ¬ CycContains y (List.replicate 10 x).flatten := by
  intro h
  obtain ⟨j,_,hj,hm⟩ := hy.resolved x hx.prim h
  exact hx.fresh _ hj hm

/-- A root survives cyclic phase changes at rank i+1. -/
theorem Root.rotate (h : Root T i a) (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (k : ℕ) :
    Root T i (a.rotate k) := by
  have hp := h.prim.length_pos
  refine ⟨L515.primitive_rotate h.prim k, S41.cycRed_rotate h.red k, ?_, ?_, ?_⟩
  · intro j hj hm
    have hrot : List.IsRotated (a.rotate k) a := List.IsRotated.symm ⟨k,rfl⟩
    obtain ⟨u,hu⟩ := hrot
    have hh := T.ih3_shift j (rk_mono hj hi) _ hm u
    rw [L515.pow_rotate (by simpa using hp : 0 < (a.rotate k).length), hu] at hh
    exact h.fresh _ hj hh
  · obtain ⟨_,hw,L,U,rfl⟩ := h.short hn
    have hbig := T.pow_mem_can hi h.prim h.red h.fresh hw
      (N := 10*n+10*n) (by omega)
    have hcopy := S41.rotate_infix_double (List.replicate (10*n) a).flatten k
    rw [← flatten_replicate_add, L515.pow_rotate hp] at hcopy
    exact ⟨_,hbig,hcopy.trans ⟨L,U,rfl⟩⟩
  · exact fun b hb hcy => h.resolved b hb (cycContains_rotate hcy)

theorem Root.inverse (h : Root T i a) (hi : (i : ℕ∞) ≤ R) :
    Root T i (FreeGroup.invRev a) := by
  refine ⟨S41.primitive_invRev h.prim, S41.cycRed_invRev h.red, ?_, ?_, ?_⟩
  · intro j hj hm
    have h' := T.ih3_inv j (rk_mono hj hi) _ hm
    rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h'
    exact h.fresh _ hj h'
  · obtain ⟨U,hu,hin⟩ := h.long
    refine ⟨_,T.invRev_mem_can hi hu,?_⟩
    rw [← S41.invRev_pow]
    exact S41.infix_invRev hin
  · intro b hb hc
    have h' := cycContains_invRev hc
    rw [FreeGroup.invRev_invRev, S41.invRev_pow] at h'
    obtain ⟨j,hj,hji,hm⟩ := h.resolved _ (S41.primitive_invRev hb) h'
    have h'' := T.ih3_inv j (rk_mono hji hi) _ hm
    rw [S41.invRev_pow, FreeGroup.invRev_invRev] at h''
    exact ⟨j,hj,hji,h''⟩

/-- IH 3 for any underlying tower whose newly specified list agrees with
the selection, independently of how its new canonical map is chosen. -/
theorem next_ih3 {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R)
    (hold : ∀ j, j ≤ i → U.Rel j = T.Rel j) (hnew : U.Rel (i+1) = nextRel T i) :
    U.IH3At (i+1) := by
  unfold Tower.IH3At
  rw [hnew]
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨a,ha.prim,ha.red,rfl⟩
  · rintro _ ⟨a,ha,rfl⟩ k
    exact ⟨_,ha.rotate hn hi k,L515.pow_rotate ha.prim.length_pos n k⟩
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨_,ha.inverse hi,S41.invRev_pow a n⟩
  · intro j hj
    rw [hold _ (by omega)]
    apply Set.disjoint_left.mpr
    rintro _ hw ⟨a,ha,rfl⟩
    exact ha.fresh j (by omega) hw

/-- Same-rank part of IH 5, with a sharper bound on the shorter
period. The shorter root cannot occur ten times in one rotation
of the longer root. -/
theorem same_overlap (hx : Root T i x) (hy : Root T i y) (hne : x ≠ y)
    (hle : x.length ≤ y.length) {N M : ℕ}
    (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length < min (11*x.length) (2*y.length) ∧
    c.length < x.length+y.length - Nat.gcd x.length y.length := by
  have hnc : x ++ y ≠ y ++ x := fun h => hne (S41.primitive_comm_eq hx.prim hy.prim h)
  have hs := lemma_4_9_list' hnc hcx hcy
  have hc : c.length < 11*x.length := by
    by_contra bad
    have hp := hx.prim.length_pos
    have hcl := hcx.length_le
    rw [length_flatten_replicate] at hcl
    have hN : 10 ≤ N := by
      by_contra hn
      have := Nat.mul_le_mul_right x.length (show N ≤ 9 by omega)
      omega
    have hpre : (List.replicate 10 x).flatten <+: c :=
      List.prefix_of_prefix_length_le (S41.pow_prefix_pow x hN) hcx
        (by rw [length_flatten_replicate]; omega)
    have hfrac : FracPower y (List.replicate 10 x).flatten :=
      ⟨M,(hpre.trans hcy).isInfix⟩
    obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by rw [length_flatten_replicate]; omega)
    exact hx.excludes hy ⟨q,hq.isInfix⟩
  exact ⟨by omega,hs⟩

/-- Uniform selection for old ranks. Rank one contains just letter
powers. No stricter exclusion is imposed at rank two. -/
structure UpTo (T : TowerFull m n 10 0 R) (i : ℕ) : Prop where
  letters : 1 ≤ i → T.toTower.RelSpecAt 1
  later : ∀ k, 1 ≤ k → k+1 ≤ i → T.Rel (k+1) = nextRel T k

/-- IH 5 for an old and a new root. This proof uses the rule at the
old rank directly, without requiring earlier cycles to be complete. -/
theorem cross_overlap (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hold : UpTo T i)
    {j : ℕ} (hj : 1 ≤ j) (hji : j ≤ i)
    (hx : (List.replicate n x).flatten ∈ T.Rel j) (hy : Root T i y)
    (hcx : c <+: (List.replicate n x).flatten)
    (hcy : c <+: (List.replicate n y).flatten) :
    c.length < 2*y.length := by
  have hxpr : Primitive x := T.toTower.root_primitive
    (T.toTower.ih3At hj (rk_mono hji hi)) hn hx
  have hne : x ≠ y := by
    rintro rfl
    exact hy.fresh j hji hx
  have hnc : x ++ y ≠ y ++ x := fun h => hne (S41.primitive_comm_eq hxpr hy.prim h)
  have hbound := lemma_4_9_list' hnc hcx hcy
  by_contra bad
  have hlt : y.length < x.length := by omega
  have hp := hy.prim.length_pos
  have hn2 : 2 ≤ n := by
    have hcl := hcy.length_le
    rw [length_flatten_replicate] at hcl
    by_contra hs
    have h1 : n = 1 := by omega
    rw [h1] at hcl
    omega
  have hpre := S41.pow_prefix_pow y hn2
  rw [S41.pow_two] at hpre
  have hyy : y ++ y <+: (List.replicate n x).flatten :=
    (List.prefix_of_prefix_length_le hpre hcy
      (by rw [List.length_append]; omega)).trans hcx
  by_cases h1 : j = 1
  · subst j
    rw [(hold.letters hji).1 rfl] at hx
    obtain ⟨u,hu,_,hl⟩ := hx
    rw [TowerGlue.flatten_replicate_inj hn hu] at hlt
    omega
  obtain ⟨k,rfl⟩ : ∃ k, j = k+1 := ⟨j-1,by omega⟩
  rw [hold.later k (by omega) hji, root_iff hn] at hx
  have hres : Resolved T k y := by
    intro a ha hcyc
    have hlen := hcyc.length_le
    have hfrac : FracPower x (List.replicate 10 a).flatten :=
      ⟨n,hcyc.infix_double.trans hyy.isInfix⟩
    obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by omega)
    exact hx.resolved a ha ⟨q,hq.isInfix⟩
  have hyk : Root T k y := by
    obtain ⟨U,hU,hin⟩ := hy.long
    exact ⟨hy.prim,hy.red,fun t ht => hy.fresh t (by omega),
      ⟨U,T.toTower.can_mono_mem (by omega) hi hU,hin⟩,hres⟩
  apply hy.fresh (k+1) hji
  rw [hold.later k (by omega) hji]
  exact (root_iff hn).mpr hyk

/-- Reformulation using Cycl, useful for the limit argument. For old
rank i ≥ 1 the uniform rule is the old rank ≥ 3 clause used verbatim,
including when the new rank is 2. -/
theorem root_iff_cycl (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hi1 : 1 ≤ i) :
    Root T i a ↔
      (List.replicate n a).flatten ∈ T.toTower.Cycl i ∧ Primitive a ∧
      (∀ b : Wd m, CycRed b → Primitive b → CycContains a (List.replicate 10 b).flatten →
        ∃ j, 1 ≤ j ∧ j ≤ i ∧ (List.replicate n b).flatten ∈ T.Rel j) := by
  obtain ⟨k,rfl⟩ : ∃ k, i = k+1 := ⟨i-1,by omega⟩
  constructor
  · intro h
    refine ⟨?_,h.prim,fun b _ hb hc => h.resolved b hb hc⟩
    refine ⟨S41.cycRed_pow h.red n,?_,a,n,hn,h.prim,rfl,h.fresh⟩
    rw [S41.pow_mul]
    exact h.long
  · rintro ⟨hcy,hp,hr⟩
    have hred : CycRed a := S41.cycRed_of_pow hn (T.toTower.cycl_cycRed hcy)
    have hf : Fresh T (k+1) a :=
      fun j hj => T.toTower.cycl_not_rel hn hi hcy hj
    refine ⟨hp,hred,hf,?_,?_⟩
    · have hlong := hcy.2.1
      rw [S41.pow_mul] at hlong
      exact hlong
    · intro b hb hcb
      have hredb : CycRed b :=
        FreeGroup.IsReduced.infix hred ((square b).trans hcb.infix_double)
      exact hr b hredb hb hcb

theorem UpTo.compatible (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (h : UpTo T i)
    {r : ℕ} (hr : r ≤ i) (hne : r ≠ 2) : T.toTower.RelSpecAt r := by
  by_cases h1 : r = 1
  · subst r
    exact h.letters hr
  refine ⟨fun he => (h1 he).elim, fun he => (hne he).elim, ?_⟩
  intro h3
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := ⟨r-1,by omega⟩
  rw [h.later k (by omega) hr, Nat.add_sub_cancel]
  ext w
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,rfl,(root_iff_cycl hn (rk_mono (by omega : k ≤ i) hi)
      (by omega : 1 ≤ k)).mp ha⟩
  · rintro ⟨a,rfl,hrest⟩
    exact ⟨a,(root_iff_cycl hn (rk_mono (by omega : k ≤ i) hi)
      (by omega : 1 ≤ k)).mpr hrest,rfl⟩

/-- The old-rank rule depends only on Can i and the lists through i. -/
theorem next_congr {R' : ℕ∞} {U : TowerFull m n 10 0 R'}
    (hcan : U.Can i = T.Can i) (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j) :
    nextRel U i = nextRel T i := by
  have eq : ∀ a : Wd m, Root U i a ↔ Root T i a := by
    intro a
    constructor
    · intro ha
      refine ⟨ha.prim,ha.red,?_,by rw [← hcan]; exact ha.long,?_⟩
      · intro j hj
        rw [← hrel j hj]
        exact ha.fresh j hj
      · intro b hb hc
        obtain ⟨j,h1,hj,hm⟩ := ha.resolved b hb hc
        exact ⟨j,h1,hj,by rw [← hrel j hj]; exact hm⟩
    · intro ha
      refine ⟨ha.prim,ha.red,?_,by rw [hcan]; exact ha.long,?_⟩
      · intro j hj
        rw [hrel j hj]
        exact ha.fresh j hj
      · intro b hb hc
        obtain ⟨j,h1,hj,hm⟩ := ha.resolved b hb hc
        exact ⟨j,h1,hj,by rw [hrel j hj]; exact hm⟩
  ext w
  constructor
  · rintro ⟨a,h,he⟩
    exact ⟨a,(eq a).mp h,he⟩
  · rintro ⟨a,h,he⟩
    exact ⟨a,(eq a).mpr h,he⟩

theorem UpTo.step {R' : ℕ∞} {U : TowerFull m n 10 0 R'} (h : UpTo T i)
    (hi1 : 1 ≤ i) (hcan : ∀ j, j ≤ i → U.Can j = T.Can j)
    (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnext : U.Rel (i+1) = nextRel T i) : UpTo U (i+1) := by
  constructor
  · intro _
    refine ⟨fun _ => ?_,fun h => absurd h (by omega),fun h => absurd h (by omega)⟩
    rw [hrel 1 hi1,(h.letters hi1).1 rfl]
    rfl
  · intro k hk hki
    rw [next_congr (hcan k (by omega)) (fun j hj => hrel j (by omega))]
    by_cases he : k = i
    · subst k
      exact hnext
    · rw [hrel _ (by omega),h.later k hk (by omega)]

/-- Complete new-rank branch of TowerFull.ih5. -/
theorem next_ih5 {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R)
    (h : UpTo T i) (hrel : ∀ j, j ≤ i → U.Rel j = T.Rel j)
    (hnext : U.Rel (i+1) = nextRel T i) (j : ℕ) (x y c : Wd m)
    (hj : 1 ≤ j) (hji : j ≤ i+1)
    (hx : (List.replicate n x).flatten ∈ U.Rel j)
    (hy : (List.replicate n y).flatten ∈ U.Rel (i+1))
    (hcx : c <+: (List.replicate n x).flatten)
    (hcy : c <+: (List.replicate n y).flatten) :
    (j < i+1 → c.length < 2*y.length) ∧
    (j = i+1 → x ≠ y → x.length ≤ y.length →
        c.length < min ((10+1)*x.length) (2*y.length)) := by
  rw [hnext,root_iff hn] at hy
  constructor
  · intro hlt
    rw [hrel _ (by omega)] at hx
    exact cross_overlap hn hi h hj (by omega) hx hy hcx hcy
  · rintro rfl hne hle
    rw [hnext,root_iff hn] at hx
    exact (same_overlap hx hy hne hle hcx hcy).1

/-- A discrete refinement for actual words. If p ≥ 3 the overlap is
at most 11p−3, without supposing that the periods are comparable. -/
theorem same_overlap_letters (hx : Root T i x) (hy : Root T i y) (hne : x ≠ y)
    (hle : x.length ≤ y.length) {N M : ℕ}
    (hcx : c <+: (List.replicate N x).flatten)
    (hcy : c <+: (List.replicate M y).flatten) :
    c.length+min 2 (x.length-1) < 11*x.length := by
  have hp := hx.prim.length_pos
  have hsum := (same_overlap hx hy hne hle hcx hcy).2
  have hg := Nat.gcd_pos_of_pos_left y.length hp
  by_cases hq : y.length < 10*x.length
  · omega
  by_contra bad
  have hcl := hcx.length_le
  rw [length_flatten_replicate] at hcl
  have hN : 10 ≤ N := by
    by_contra hn
    have := Nat.mul_le_mul_right x.length (show N ≤ 9 by omega)
    omega
  have hpre : (List.replicate 10 x).flatten <+: c :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow x hN) hcx
      (by rw [length_flatten_replicate]; omega)
  have hfrac : FracPower y (List.replicate 10 x).flatten :=
    ⟨M,(hpre.trans hcy).isInfix⟩
  obtain ⟨q,hq⟩ := S41.fracPower_cycle hfrac (by rw [length_flatten_replicate]; omega)
  exact hx.excludes hy ⟨q,hq.isInfix⟩

/-- The remaining root-exclusion input to Windows.rootsAt. -/
theorem next_indep {R' : ℕ∞} (U : Tower m n 10 0 R') (hn : 1 ≤ n)
    (hnew : U.Rel (i+1) = nextRel T i) :
    ∀ b ∈ (U.ctxS (i+1) 10).Root, Sec72.Free (U.ctxS (i+1) 10).Root 10 b := by
  intro y hy x hx hin
  change (List.replicate n x).flatten ∈ U.Rel (i+1) at hx
  change (List.replicate n y).flatten ∈ U.Rel (i+1) at hy
  rw [hnew, root_iff hn] at hx hy
  exact hx.excludes hy ⟨0,by rw [List.rotate_zero]; exact hin⟩

/-- Corollary geo:two for any fractional reading, not just prefixes
of the unrotated roots. -/
theorem geo_two (hn : 1 ≤ n) (hi : (i : ℕ∞) ≤ R) (hp : Primitive V)
    (hf : Fresh T i V) (hnext : (List.replicate n V).flatten ∉ nextRel T i)
    (hw : W ∈ T.Can i) (hin : (List.replicate 10 V).flatten <:+: W)
    (hy : Root T i y) {U : Wd m} (hv : FracPower V U) (hu : FracPower y U) :
    U.length < V.length+y.length ∧ U.length < 2*V.length := by
  obtain ⟨r,N,hvr⟩ := S44b.frac_prefix_rot hp.length_pos hv
  obtain ⟨t,M,hyt⟩ := S44b.frac_prefix_rot hy.prim.length_pos hu
  have hrot := hy.rotate hn hi t
  have hback : List.IsRotated (V.rotate r) V := List.IsRotated.symm ⟨r,rfl⟩
  obtain ⟨u,he⟩ := hback
  have hne : V.rotate r ≠ y.rotate t := by
    intro eq
    rw [← eq] at hrot
    have h := hrot.rotate hn hi u
    rw [he] at h
    exact hnext ((root_iff hn).mpr h)
  have hnc : V.rotate r ++ y.rotate t ≠ y.rotate t ++ V.rotate r :=
    fun h => hne (S41.primitive_comm_eq (L515.primitive_rotate hp r) hrot.prim h)
  have hsum := lemma_4_9_list' hnc hvr hyt
  rw [List.length_rotate,List.length_rotate] at hsum
  refine ⟨by omega,?_⟩
  by_contra bad
  obtain ⟨z,hz,hzv⟩ := mark hn hi hp hf hnext hw hin
  have hzrot : CycContains (V.rotate r) (List.replicate 10 z).flatten := by
    have hc : CycContains ((V.rotate r).rotate u) (List.replicate 10 z).flatten :=
      by rw [he]; exact hzv
    exact cycContains_rotate hc
  have hpre : V.rotate r ++ V.rotate r <+: U := by
    have hpre := S44b.prefix_pow_comparable
      (List.prefix_refl (List.replicate 2 (V.rotate r)).flatten) hvr
      (by rw [length_flatten_replicate,List.length_rotate]; omega)
    rw [S41.pow_two] at hpre
    exact hpre
  have hfz : FracPower (y.rotate t) (List.replicate 10 z).flatten :=
    ⟨M,hzrot.infix_double.trans (hpre.trans hyt).isInfix⟩
  obtain ⟨q,hq⟩ := S41.fracPower_cycle hfz (by
    have := hzv.length_le
    rw [List.length_rotate]; omega)
  exact hz.excludes hrot ⟨q,hq.isInfix⟩

end Burnside253.Selection
