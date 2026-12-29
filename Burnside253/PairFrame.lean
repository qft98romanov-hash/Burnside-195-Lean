-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairStable

/-! # Locate the marked seam and reduce the size test to a cube
The two sides of the seam need not be disjoint in one period. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i N K w : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {a b X U V W : Wd m}

private theorem short_read (h3 : T.IH3At (i+1)) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b X) (hx : FracPower a X) :
    X.length < a.length + b.length := by
  obtain ⟨N,sub⟩ := hx
  by_contra! bad
  obtain ⟨q,r,e⟩ := fw_power (rt_prim T h3 b hb) (ne_nil_of_pow_not_mem hne) hf sub bad
  apply hne
  rw [e]
  exact pow_mem_of_root le_rfl (rt_rot T h3 b hb q)

/-- Restricting the periodic-line estimate to the literal cube loses
nothing. The threshold 2 suffices. -/
theorem cube (h3 : T.IH3At (i+1)) (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hw : 2 ≤ w) (h : Bounded T (i+1) w (List.replicate 3 a).flatten) (N : ℕ) :
    Bounded T (i+1) w (List.replicate N a).flatten := by
  intro b X hb hf hx
  by_contra! bad
  have l := short_read h3 hne hb hf ⟨N,hx⟩
  have := Nat.mul_le_mul_right b.length hw
  obtain ⟨q,K,hq⟩ := S44b.frac_prefix_rot (show 0 < a.length by omega)
    (show FracPower a X from ⟨N,hx⟩)
  have hp : X <+: (List.replicate 2 (a.rotate q)).flatten :=
    S44b.prefix_pow_comparable hq (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact bad.not_ge (h b X hb hf (hp.isInfix.trans (rotation_infix a q 2)))

/-- Cut a doubled phase of a between an arbitrary prescribed pair U,V. -/
private theorem split (ha : 0 < a.length) (h : FracPower a (U++V))
    (lu : U.length ≤ a.length) (lv : V.length ≤ a.length) :
    ∃ j, V <+: a.rotate j ∧ U <:+ a.rotate j := by
  obtain ⟨q,N,hq⟩ := S44b.frac_prefix_rot ha h
  have pair : U++V <+: a.rotate q ++ a.rotate q := by
    rw [← S41.pow_two (a.rotate q)]
    apply S44b.prefix_pow_comparable hq (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate,List.length_append]
    omega
  obtain ⟨M,hm⟩ := List.prefix_of_prefix_length_le
    ((List.prefix_append _ _).trans pair) (List.prefix_append _ _) (by simpa using lu)
  refine ⟨q+U.length,?_⟩
  rw [← List.rotate_rotate, ← hm,List.rotate_append_length_eq]
  refine ⟨?_,List.suffix_append _ _⟩
  obtain ⟨Z,hz⟩ := pair
  rw [← hm] at hz
  simp only [List.append_assoc] at hz
  have e := List.append_cancel_left hz
  have hv : V <+: M++U++M := ⟨Z,by rw [e,List.append_assoc]⟩
  have hm' := congrArg List.length hm
  rw [List.length_append,List.length_rotate] at hm'
  exact List.prefix_of_prefix_length_le hv (List.prefix_append _ _)
    (by rw [List.length_append];omega)

/-- K full periods across each seam, with the cut fixed at the
twenty-first period. -/
def Frame (T : Tower m n 10 0 R) (i K : ℕ) (a : Wd m) : Prop :=
  ∃ b ∈ Rt T (i+1), (K-1)*b.length < a.length ∧
    (List.replicate (K-21) b).flatten <+: a ∧ (List.replicate 21 b).flatten <:+ a

theorem frame_of_large (h3 : T.IH3At (i+1))
    (hne : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1))
    (hk : 42 ≤ K) (large : ¬ ∀ N, Bounded T (i+1) K (List.replicate N a).flatten) :
    ∃ j, Frame T i K (a.rotate j) := by
  unfold Bounded at large
  push Not at large
  obtain ⟨N,b,X,hb,hf,occ,big⟩ := large
  have len := short_read h3 hne hb hf ⟨N,occ⟩
  have pos := List.length_pos_iff.mpr (ne_nil_of_pow_not_mem hne)
  have lt : (K-1)*b.length < a.length := by rw [Nat.sub_mul,one_mul];omega
  obtain ⟨q,p⟩ := S44.rot_pow_prefix (rt_prim T h3 b hb).length_pos hf big.le
  have h : FracPower a ((List.replicate 21 (b.rotate q)).flatten ++
      (List.replicate (K-21) (b.rotate q)).flatten) := by
    rw [← flatten_replicate_add,Nat.add_sub_of_le (by omega : 21 ≤ K)]
    exact ⟨N,p.isInfix.trans occ⟩
  obtain ⟨j,hj⟩ := split pos h
    (by rw [length_flatten_replicate,List.length_rotate]
        exact le_trans (Nat.mul_le_mul_right _ (by omega : 21 ≤ K-1)) lt.le)
    (by rw [length_flatten_replicate,List.length_rotate]
        exact le_trans (Nat.mul_le_mul_right _ (by omega : K-21 ≤ K-1)) lt.le)
  exact ⟨j,b.rotate q,rt_rot T h3 b hb q,by simpa using lt,hj⟩


/-- All old-language tests are on one tenth-power occurrence and a
single cube. No prior assumption about long normalized powers. -/
structure Sample (T : Tower m n 10 0 R) (i w K : ℕ) (a : Wd m) : Prop where
  prim : Primitive a
  live : FreeGroup.mk a ^ n ∉ relN T.Rel (i+1)
  old : ∃ X ∈ T.Can i, (List.replicate 10 a).flatten <:+: X
  size : Bounded T (i+1) w (List.replicate 3 a).flatten
  mark : Frame T i K a

/-- The normalized family, with a fixed position of the long reading
in every repetition, follows from a finite sample. -/
theorem Sample.family (hn : 110 ≤ n) (h7 : T.H7) (h11 : T.H11) (h12 : T.H12 0)
    (hi : ((i+1 : ℕ) : ℕ∞) ≤ R) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    (hw : 32 ≤ w) (hk : 42 ≤ K) (s : Sample T i w K a) :
    ∃ L U, ∀ N, 10 ≤ N → T.can i (List.replicate (N+20) a).flatten =
      L ++ (List.replicate N a).flatten ++ U ∧
      Bounded T (i+1) w (L ++ (List.replicate N a).flatten ++ U) := by
  have h3 := T.ih3At (by omega : 1 ≤ i+1) hi
  have bd := cube h3 s.live (by omega : 2 ≤ w) s.size
  obtain ⟨L,U,h⟩ := controlled_ends T h7 h11 h12 hi s.prim s.live s.old hw bd
  obtain ⟨b,hb,_,pre,suf⟩ := s.mark
  let P := (List.replicate 21 b).flatten
  have hf : FracPower b P := ⟨21,List.infix_refl _⟩
  have pre' : P <+: a := (S41.pow_prefix_pow b (by omega : 21 ≤ K-21)).trans pre
  obtain ⟨A,hA,F,G,rfl⟩ := s.old
  have red : CycRed a := T.isReduced_append_self_of_pow (by decide : 2 ≤ 10)
    (rk_pred hi) (List.infix_append F _ G) hA
  have fresh : ∀ j, j ≤ i → (List.replicate n a).flatten ∉ T.Rel j := by
    intro j hj h
    apply s.live
    rw [← Tower.mk_flatten_replicate]
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨j,by omega,h⟩)
  refine ⟨L,U,?_⟩
  intro N hN
  refine ⟨(h N hN).1,?_⟩
  rw [← (h N hN).1]
  have can := h11 i (rk_pred hi) _ _ _ _ _ s.prim red fresh hA hA (N+20) (by omega)
  have start := S41.pow_prefix_pow a (by omega : 1 ≤ N+20)
  rw [S41.pow_one] at start
  have stop : a <:+ (List.replicate (N+20) a).flatten :=
    ⟨(List.replicate (N+19) a).flatten,Sec72.flatten_replicate_succ _ _ |>.symm⟩
  exact normalize T hn (rk_pred hi) h7 h12 h3 h5 h9 can (List.infix_append F _ G)
    hb hf (length_flatten_replicate _ _) (pre'.trans start) (suf.trans stop)
    (by conv => rhs; rw [length_flatten_replicate]
        exact Nat.mul_le_mul (by omega : 2 ≤ N+20) pre'.length_le)
    (by omega) (bd _)

end Burnside253.Pair


