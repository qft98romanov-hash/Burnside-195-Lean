-- SPDX-License-Identifier: GPL-3.0-only
-- December 2026. The final power transfer follows Burnside253.Cyclic.
import Burnside253.InsideEnds

/-! # Choosing a cut inside a long reading

After cyclic descent one may rotate the primitive root. A cut with 21
current periods on each side suffices to remove the extra ten in the
domain of the two-row hypothesis. -/

namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n i k : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

private theorem turn_inside {A P : Wd m} (hs : FracPower A (P++P))
    (ha : 0 < A.length) (hp : P.length ≤ A.length) :
    ∃ j, P <+: A.rotate j ∧ P <:+ A.rotate j := by
  obtain ⟨q,N,hq⟩ := S44b.frac_prefix_rot ha hs
  have pair : P++P <+: A.rotate q ++ A.rotate q := by
    rw [← S41.pow_two (A.rotate q)]
    apply S44b.prefix_pow_comparable hq (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,List.length_append]
    omega
  obtain ⟨M,hm⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append _ _).trans pair) (List.prefix_append _ _) (by simpa using hp)
  refine ⟨q+P.length,?_⟩
  rw [← List.rotate_rotate, ← hm,List.rotate_append_length_eq]
  refine ⟨?_,List.suffix_append _ _⟩
  obtain ⟨Z,hz⟩ := pair
  rw [← hm] at hz
  simp only [List.append_assoc] at hz
  have e := List.append_cancel_left hz
  have h : P <+: M++P++M := ⟨Z,by rw [e,List.append_assoc]⟩
  exact List.prefix_of_prefix_length_le h (List.prefix_append _ _) (by simp)

theorem guard_or_small (h3 : T.IH3At (i+1)) {a : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)) :
    (∀ N, Bounded T (i+1) 42 (List.replicate N a).flatten) ∨
    ∃ (j : ℕ) (b P : Wd m), b ∈ Rt T (i+1) ∧ FracPower b P ∧
      P.length = 21*b.length ∧ P <+: a.rotate j ∧ P <:+ a.rotate j := by
  by_cases small : ∀ N, Bounded T (i+1) 42 (List.replicate N a).flatten
  · exact .inl small
  unfold Bounded at small
  push Not at small
  obtain ⟨N,b,u,hb,f,h,l⟩ := small
  have pb := rt_prim T h3 _ hb
  have lt : u.length < a.length + b.length := by
    by_contra! bad
    obtain ⟨c,s,e⟩ := fw_power pb (ne_nil_of_pow_not_mem hne) f h bad
    apply hne
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ hb c)
  obtain ⟨q,p⟩ := S44.rot_pow_prefix pb.length_pos f l.le
  let P := (List.replicate 21 (b.rotate q)).flatten
  have len : P.length = 21*b.length := by
    unfold P; rw [length_flatten_replicate,List.length_rotate]
  have full : P ++ P <+: u := by
    unfold P; rw [← flatten_replicate_add]; exact p
  have r := S44.frac_infix f ((List.prefix_append _ _).trans full).isInfix
  obtain ⟨j,pre,suf⟩ := turn_inside (A := a) (P := P)
    ⟨N,full.isInfix.trans h⟩ ha.length_pos (by omega)
  exact .inr ⟨j,b,P,hb,r,len,pre,suf⟩

/-- Old IH 11 provides the actual occurrences used for all large powers. -/
private theorem family (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    {a : Wd m} (ha : Primitive a) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W) :
    ∀ N, 10 ≤ N → ∃ W ∈ T.Can i, (List.replicate N a).flatten <:+: W := by
  obtain ⟨W,hW,L,Q,rfl⟩ := hw
  have red : FreeGroup.IsReduced (a++a) := by
    rw [← S41.pow_two]
    exact (T.mem_can_isReduced hi hW).infix
      ((S41.pow_prefix_pow a (by decide : 2 ≤ 10)).isInfix.trans (List.infix_append L _ Q))
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply hne
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  intro N hN
  exact ⟨_, h11 i hi _ _ _ _ _ ha red fresh hW hW N hN,L,Q,rfl⟩

/-- Keep an arbitrary bound k ≥ 52 after one choice of phase, with the
same two ends for all powers. The statement holds already for N ≥ 10. -/
theorem seam (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ k) {a : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : ∃ W ∈ T.Can i, (List.replicate 10 a).flatten <:+: W)
    (hbd : ∀ N, Bounded T (i+1) k (List.replicate N a).flatten) :
    ∃ (j : ℕ) (L U : Wd m), ∀ N, 10 ≤ N →
      T.can i (List.replicate (N+20) (a.rotate j)).flatten =
        L ++ (List.replicate N (a.rotate j)).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N (a.rotate j)).flatten ++ U) := by
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  rcases guard_or_small T h3 ha hne with sm|⟨j,b,P,hb,hf,size,pre,suf⟩
  · obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha hne hw (by decide : 32 ≤ 42) sm
    refine ⟨0,L,U,?_⟩
    intro N hN
    rw [List.rotate_zero]
    exact ⟨(h N hN).1, fun x v hx f occ => Nat.le_trans ((h N hN).2.2 x v hx f occ)
      (Nat.mul_le_mul_right _ hk)⟩
  have hne' : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun h => hne (conj_pow_mem (conj_rot a j) h)
  have ha' := L515.primitive_rotate ha j
  have fam := family T h11 (rk_pred hi) ha hne hw
  obtain ⟨W,hW,hsub⟩ := fam 11 (by decide)
  have hw' : ∃ W ∈ T.Can i, (List.replicate 10 (a.rotate j)).flatten <:+: W :=
    ⟨_,hW,(rotation_infix a j 10).trans hsub⟩
  have bd : ∀ N, Bounded T (i+1) k (List.replicate N (a.rotate j)).flatten :=
    fun N => bounded_infix (hbd (N+1)) (rotation_infix a j N)
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi ha' hne' hw' (by omega) bd
  refine ⟨j,L,U,?_⟩
  intro N hN
  refine ⟨(h N hN).1,?_⟩
  rw [← (h N hN).1]
  obtain ⟨V,hV,occ⟩ := family T h11 (rk_pred hi) ha' hne' hw' (N+20) (by omega)
  have start := S41.pow_prefix_pow (a.rotate j) (by omega : 1 ≤ N+20)
  rw [S41.pow_one] at start
  have stop : a.rotate j <:+ (List.replicate (N+20) (a.rotate j)).flatten :=
    ⟨(List.replicate (N+19) (a.rotate j)).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  have len := pre.length_le
  exact normalize T hn (rk_pred hi) h7 h12 h3 h5 h9 hV occ hb hf size
    (pre.trans start) (suf.trans stop)
    (by rw [length_flatten_replicate]; exact Nat.mul_le_mul (by omega) len)
    (by omega) (bd _)


/-- Only genuine old normalized powers need to have the two-row property.
The extra slot k+10 is not used. -/
def Rows (i k : ℕ) : Prop :=
  ∀ (a L U : Wd m), Primitive a → FreeGroup.mk a ^ n ∉ relN T.Rel (i+1) →
    (∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) →
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (s : ℕ), 10 ≤ s ∧ ∀ M, s ≤ M →
      T.can (i+1) (L ++ (List.replicate M a).flatten ++ U) = P ++ Q M ∧
      T.can (i+1) (L ++ (List.replicate (M+1) a).flatten ++ U) = P' ++ Q M

theorem rows_of_two (hi : (i : ℕ∞) ≤ R) {w : ℕ} (le : k ≤ w) (h : TwoRows T i w) :
    Rows T i k := by
  intro a L U ha hne form
  apply h a L U ha hne
  intro N hN
  obtain ⟨eq,bd⟩ := form N hN
  exact ⟨by rw [← eq];exact T.can_mem _ hi _, fun x v hx f occ =>
    Nat.le_trans (bd x v hx f occ) (Nat.mul_le_mul_right _ le)⟩

theorem lift (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (rows : Rows T i k)
    {a L U : Wd m} (ha : Primitive a)
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (form : ∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) :
    ∃ (P P' : Wd m) (Q : ℕ → Wd m) (M₀ : ℕ), ∀ M, M₀ ≤ M →
      T.can (i+1) (List.replicate M a).flatten = P ++ Q M ∧
      T.can (i+1) (List.replicate (M+1) a).flatten = P' ++ Q M := by
  obtain ⟨P,P',Q,s,hs,hrow⟩ := rows a L U ha hne form
  refine ⟨P,P',fun M => Q (M-20),s+20,?_⟩
  intro M hM
  have red (j : ℕ) (hj : 10 ≤ j) :
      T.can (i+1) (List.replicate (j+20) a).flatten =
      T.can (i+1) (L ++ (List.replicate j a).flatten ++ U) := by
    rw [T.can_succ i hi, (form j hj).1]
  have h1 := red (M-20) (by omega)
  have h2 := red (M-20+1) (by omega)
  rw [show M-20+20=M by omega] at h1
  rw [show M-20+1+20=M+1 by omega] at h2
  rw [h1,h2]
  exact hrow _ (by omega)

/-- IH 13 at i+1 using only the same bound k as in the descent. -/
theorem ih13_of_rows (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hk : 52 ≤ k) (desc : ShortPeriod T i k) (rows : Rows T i k) :
    IH13At T (i+1) := by
  intro X hX
  obtain ⟨B, hc, hXB, hb⟩ := desc X hX
  have hB : FreeGroup.mk B ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXB h)
  obtain ⟨a,l,ha,hl,hla,hne,hw,hbd⟩ := bounded_root T hc hB hb
  obtain ⟨j,L,U,form⟩ := seam T hn h7 h11 h12 hi h5 h9 hk ha hne hw hbd
  have hne' : FreeGroup.mk (a.rotate j) ^ n ∉ relN T.Rel (i+1) :=
    fun h => hne (conj_pow_mem (conj_rot a j) h)
  obtain ⟨P,P',Q,M₀,hp⟩ := lift T hi rows (L515.primitive_rotate ha j) hne' form
  obtain ⟨Y, -, -, hshape, hcon⟩ := canonical_powers_of_suffix T hi hne' hp
  have hAY : Conj (relN T.Rel (i+1)) (a.rotate j) Y := by
    refine ⟨(FreeGroup.mk P)⁻¹, ?_⟩
    rw [inv_inv]
    exact hcon
  have hXB' : Conj (relN T.Rel (i+1)) X (List.replicate l (a.rotate j)).flatten := by
    rw [hla] at hXB
    exact conj_trans hXB (conj_pow' (conj_rot a j) l)
  have hXY := conj_trans hXB' (conj_pow' hAY l)
  have hY : FreeGroup.mk (List.replicate l Y).flatten ^ n ∉ relN T.Rel (i+1) :=
    fun h => hX (conj_pow_mem hXY h)
  obtain ⟨L', he⟩ := shape_along_multiples (T.can (i+1)) le_rfl hshape hl
  obtain ⟨γ, W, Z, hcan⟩ := shape_of_conj T h7 h11 h12 hi he hY hXB'
  exact ⟨γ, γ, W, Z, _, le_rfl, hcan, hXY⟩

end Burnside253.Inside
