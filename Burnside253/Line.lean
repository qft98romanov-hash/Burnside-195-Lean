-- Parts of the two-triangle argument adapted from Burnside253/Subword.lean.
-- GPL-3.0-only. New line normalization proof, Dec 2026.
import Burnside253.Descent
import Burnside253.Packing
import Burnside253.Subword
import BurnsideOdd.Section44b

/-! # No gain of packing score for a normalized periodic segment

The interface exposes only old-rank canonical operations, current roots,
and their same-rank overlap estimate. In particular the theorem does not
use IH 13 or assume the construction of the next canonical map.
-/
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 Packing

variable {m n i : ℕ} {R : ℕ∞}

def RootOverlap (T : Tower m n 10 0 R) (i : ℕ) : Prop :=
  ∀ x y c, x ∈ Rt T (i+1) → y ∈ Rt T (i+1) →
    c <+: (List.replicate n x).flatten → c <+: (List.replicate n y).flatten →
    x ≠ y → x.length ≤ y.length → c.length < 11*x.length

private theorem match_of_le (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {a b U : Wd m}
    (ha : a ∈ Rt T (i+1)) (hb : b ∈ Rt T (i+1)) (fa : FracPower a U)
    (fb : FracPower b U) (le : a.length ≤ b.length) (len : 11*a.length ≤ U.length) :
    a.length = b.length := by
  have pa := (rt_prim T h3 _ ha).length_pos
  have pb := (rt_prim T h3 _ hb).length_pos
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix pa fa len
  obtain ⟨v,N,hv⟩ := S44b.frac_prefix_rot pb (S44.frac_infix fb hj.isInfix)
  have pref : (List.replicate 11 (a.rotate j)).flatten <+:
      (List.replicate n (b.rotate v)).flatten := by
    apply S44b.prefix_pow_comparable hv (List.prefix_refl _)
    rw [length_flatten_replicate,length_flatten_replicate,List.length_rotate,List.length_rotate]
    exact Nat.mul_le_mul (by omega) le
  by_contra h
  have neq : a.rotate j ≠ b.rotate v := fun e => h
    (by simpa only [List.length_rotate] using congrArg List.length e)
  have bad := h5 _ _ _ (rt_rot T h3 _ ha j) (rt_rot T h3 _ hb v)
    (S41.pow_prefix_pow _ (by omega)) pref neq (by simpa using le)
  rw [length_flatten_replicate] at bad
  omega

def towerLines (T : Tower m n 10 0 R) (hn : 110 ≤ n) (h3 : T.IH3At (i+1))
    (h5 : RootOverlap T i) : Descent.Lines (Fin m × Bool) where
  read p X := ∃ a ∈ Rt T (i+1), a.length = p ∧ FracPower a X
  pos := by
    rintro p X ⟨a,ha,rfl,_⟩
    exact (rt_prim T h3 _ ha).length_pos
  sub := by
    rintro p X Y ⟨a,ha,rfl,f⟩ h
    exact ⟨a,ha,rfl,S44.frac_infix f h⟩
  per := by
    rintro p X ⟨a,_,rfl,h⟩
    exact h.period
  overlap := by
    rintro p q X ⟨a,ha,rfl,f⟩ ⟨b,hb,rfl,g⟩ h
    rcases Nat.le_total a.length b.length with l|l
    · exact match_of_le T hn h3 h5 ha hb f g l (by omega)
    · exact (match_of_le T hn h3 h5 hb ha g f l (by omega)).symm

theorem score_le_energy (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) (X : Wd m) :
    score (Rt T (i+1)) X ≤ Descent.energy (towerLines T hn h3 h5) X := by
  suffices aux : ∀ {U : Wd m} {k}, Earn (Rt T (i+1)) U k →
      Descent.Pack (towerLines T hn h3 h5) U k from (aux (optimal _ _)).le
  intro U k e
  induction e with
  | skip => exact .empty _
  | @block a W k ha _ f l => exact .piece (p := a.length) ⟨a,ha,rfl,f⟩ l
  | join _ _ a b => exact .join a b

private theorem thin_of_free (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {X : Wd m}
    (free : T.Free i X) : Descent.Thin (towerLines T hn h3 h5) 10 X := by
  rintro _ U ⟨a,ha,rfl,f⟩ h
  exact Nat.le_of_lt (Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i _).mp free) U h f)

theorem raw_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i) {b : Wd m}
    (hb : b ∈ Rt T (i+1)) (k : ℕ) :
    score (Rt T (i+1)) (List.replicate k b).flatten ≤ k - 20 := by
  let S := towerLines T hn h3 h5
  let X := (List.replicate k b).flatten
  have rb : S.read b.length X := ⟨b,hb,rfl,k,List.infix_rfl⟩
  have win : Descent.Window S X b.length 0 0 := by
    intro d L U P e r l
    exact ⟨S.overlap r (S.sub rb ⟨L,P,e⟩) (by omega),Nat.zero_le _,Nat.zero_le _⟩
  have w := (Descent.optimum S X).in_window win [] [] (by simp)
  have len : X.length = k*b.length := length_flatten_replicate _ _
  refine Nat.le_trans (score_le_energy T hn h3 h5 X) ?_
  change Descent.energy S X ≤ k - 20
  rcases w with h|h
  · omega
  · have := Nat.le_of_mul_le_mul_right
      (show (Descent.energy S X+20)*b.length ≤ k*b.length by omega) (S.pos rb)
    omega

/-- Old IH 12 twice, and IH 9 once per side. A long segment cannot be
swallowed by the short input sides. -/
theorem trim_period (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {U A : Wd m} {p : ℕ}
    (hA : A ∈ T.Can i) (hin : U <:+: A) (r : (towerLines T hn h3 h5).read p U)
    (lo : 31*p ≤ U.length) :
    Descent.Trim (towerLines T hn h3 h5) U (T.can i U) := by
  let S := towerLines T hn h3 h5
  have hp := S.pos r
  have short : ∀ {X}, T.Free i X → Descent.Thin S 10 X := fun f =>
    thin_of_free T hn h3 h5 f
  have hs := T.sideFree_zero i h3
  obtain ⟨L,Rr,e⟩ := hin
  obtain ⟨P,D,F,t,e₁,e₂⟩ := h12 i hi A (L++U) hA ⟨Rr,e⟩
  obtain ⟨fd,_,ff⟩ := hs D [] F t
  rcases List.append_eq_append_iff.mp e₁ with ⟨M,ep,eu⟩|⟨Z,_,ed⟩
  · have cand : L ++ (M++F) ∈ T.Can i := by
      have h := T.can_mem i hi (L++U)
      rw [e₂,ep,List.append_assoc] at h
      exact h
    obtain ⟨B,G,W,s,e₃,e₄⟩ := T.ih12_suffix h7 h12 (i := i)
      (by rw [Nat.add_zero];exact hi) cand (List.suffix_append _ _)
    obtain ⟨_,fb,fg⟩ := hs [] B G s
    have df := T.triAt_cls t
    have bg := T.triAt_cls s
    rw [T.cls_nil,mul_one] at df
    rw [T.cls_nil,one_mul] at bg
    have eq : T.can i U = T.can i (M++F) := by
      apply (T.cls_eq_iff hi).mp
      rw [eu,T.cls_append,T.cls_append,df]
    rcases List.append_eq_append_iff.mp e₃ with ⟨Z,eb,_⟩|⟨V,em,ew⟩
    · have sm : Descent.Thin S 10 M := Descent.Thin.sub (short fb) (show M <:+: B from ⟨[],Z,eb.symm⟩)
      have su : Descent.Thin S 20 U := by rw [eu];exact Descent.Thin.join sm (short fd)
      have := su r List.infix_rfl
      omega
    · have ce : T.can i U = G++V++F := by rw [eq,e₄,ew,List.append_assoc]
      have can := T.can_mem i hi U
      rw [ce] at can
      refine .inl ⟨B,V,D,G,F,by rw [eu,em],ce,short fb,short fd,short fg,short ff,?_,?_⟩
      · rintro ⟨Z,ez⟩
        by_cases h : Z = []
        · rw [← ez,h,List.nil_append]
        have zi : Z <:+: G++V++F := ⟨[],B++V++F,by rw [← ez];simp [List.append_assoc]⟩
        have zc : T.cls i Z = 1 := by
          rw [← ez,T.cls_append] at bg
          exact mul_right_cancel (bg.symm.trans (one_mul _).symm)
        exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
      · rintro ⟨Z,ez⟩
        by_cases h : Z = []
        · rw [← ez,h,List.append_nil]
        have zi : Z <:+: G++V++F :=
          ⟨G++V++D,[],by rw [← ez,List.append_nil,List.append_assoc]⟩
        have zc : T.cls i Z = 1 := by
          rw [← ez,T.cls_append] at df
          exact mul_left_cancel (df.symm.trans (mul_one _).symm)
        exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  · have := short fd r (show U <:+: D from ⟨Z,[],by rw [List.append_nil,ed]⟩)
    omega

/-- No rounding loss, including a fractional right edge. -/
theorem line_bound_exact (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A U : Wd m}
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b U)
    (lo : 31*b.length ≤ U.length) (hA : A ∈ T.Can i) (hin : U <:+: A) :
    (score (Rt T (i+1)) (T.can i U) + 20)*b.length ≤ U.length := by
  have r : (towerLines T hn h3 h5).read b.length U := ⟨b,hb,rfl,hf⟩
  have t := trim_period T hn h7 h12 hi h3 h9 h5 hA hin r lo
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right
    (score_le_energy T hn h3 h5 (T.can i U)) 20)) (t.line_exact r lo)

/-- Fractional form of the line estimate. -/
theorem line_bound_frac (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A U : Wd m} {k : ℕ}
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b U)
    (lo : 31*b.length ≤ U.length) (upper : U.length ≤ k*b.length)
    (hA : A ∈ T.Can i) (hin : U <:+: A) :
    score (Rt T (i+1)) (T.can i U) ≤ k - 20 := by
  have h := line_bound_exact T hn h7 h12 hi h3 h9 h5 hb hf lo hA hin
  have := Nat.le_of_mul_le_mul_right (Nat.le_trans h upper) (rt_prim T h3 _ hb).length_pos
  omega

theorem line_bound (T : Tower m n 10 0 R) (hn : 110 ≤ n)
    (h7 : T.H7) (h12 : T.H12 0) {i : ℕ} (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1))
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (h5 : RootOverlap T i) {b A : Wd m} {k : ℕ}
    (hb : b ∈ Rt T (i+1)) (hk : 31 ≤ k)
    (hA : A ∈ T.Can i) (hin : (List.replicate k b).flatten <:+: A) :
    score (Rt T (i+1)) (T.can i (List.replicate k b).flatten) ≤ k-20 := by
  exact line_bound_frac T hn h7 h12 hi h3 h9 h5 hb ⟨k,List.infix_rfl⟩
    (by rw [length_flatten_replicate];exact Nat.mul_le_mul_right _ hk)
    (by rw [length_flatten_replicate]) hA hin

end Burnside253
