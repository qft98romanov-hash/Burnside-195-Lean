import Burnside253.Cycle
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Packing

variable {m n : ℕ} {R : ℕ∞} {i : ℕ} (T : Tower m n 10 0 R)

/-- If k periods do not fit into a single rotation, less than one is missing. -/
theorem rotation_cases (h3 : T.IH3At (i+1)) {A a U : Wd m} {k N : ℕ}
    (hn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1)) (ha : a ∈ Rt T (i+1))
    (hf : FracPower a U) (hu : U <:+: (List.replicate N A).flatten)
    (hl : k*a.length < U.length) :
    ∃ q b, b ∈ Rt T (i+1) ∧
      ((List.replicate k b).flatten <+: A.rotate q ∨
        (A.rotate q <+: (List.replicate k b).flatten ∧
        (k-1)*b.length ≤ (A.rotate q).length)) := by
  have p := rt_prim T h3 _ ha
  have len : U.length < A.length + a.length := by
    by_contra! h
    obtain ⟨c,s,e⟩ := fw_power p (ne_nil_of_pow_not_mem hn) hf hu h
    apply hn
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ ha c)
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix p.length_pos hf (k := k) hl.le
  let P := (List.replicate k (a.rotate j)).flatten
  have lp : P.length = k*a.length := by
    unfold P
    rw [length_flatten_replicate, List.length_rotate]
  have ht := (List.take_prefix A.length P).isInfix.trans (hj.isInfix.trans hu)
  obtain ⟨q,hq⟩ := Sec72.prefix_rotate_of_infix_pow ht (by rw [List.length_take]; omega)
  refine ⟨q, _, rt_rot T h3 _ ha j, ?_⟩
  rcases le_total P.length A.length with h|h
  · rw [List.take_of_length_le h] at hq
    exact .inl hq
  · right
    have e := hq.eq_of_length (by rw [List.length_take, List.length_rotate]; omega)
    refine ⟨?_, ?_⟩
    · rw [← e]; exact List.take_prefix _ _
    · rw [List.length_rotate, List.length_rotate, Nat.sub_mul, one_mul]
      omega

def RawLine (i : ℕ) : Prop :=
  ∀ {b : Wd m}, b ∈ Rt T (i+1) → ∀ k,
    score (Rt T (i+1)) (List.replicate k b).flatten ≤ k-20

/-- In the wrapping case only the complementary suffix is needed. -/
theorem wrap_turn (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (h3 : T.IH3At (i+1)) (raw : RawLine T i)
    {Y A b : Wd m} {q d k : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 82 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : A.rotate q <+: (List.replicate k b).flatten)
    (hlo : (k-1)*b.length ≤ (A.rotate q).length)
    (hbd : score (Rt T (i+1)) (A.rotate q) ≤ score (Rt T (i+1)) (T.can i Y) + 31) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + (k-d-82) ≤ score (Rt T (i+1)) (T.can i Y) := by
  let L := Rt T (i+1)
  have pref : (List.replicate (k-1) b).flatten <+: A.rotate q :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow b (by omega : k-1 ≤ k)) he
      (by rw [length_flatten_replicate]; exact hlo)
  have hp := (rt_prim T h3 _ hb).length_pos
  have e1 : k-1-20 ≤ score L (A.rotate q) :=
    (Earn.block hb hp (show FracPower b (List.replicate (k-1) b).flatten from
      ⟨k-1, List.infix_refl _⟩) (k := k-1-20)
      (by rw [length_flatten_replicate, Nat.sub_add_cancel (by omega)])).le.trans
        (Packing.mono _ pref.isInfix)
  obtain ⟨V,hV⟩ := he.trans (S41.pow_prefix_pow b (by omega : k ≤ n))
  have s : V <:+ (List.replicate (d+1) b).flatten := by
    have s1 : V <:+ (List.replicate n b).flatten := ⟨_, hV⟩
    have s2 : (List.replicate (d+1) b).flatten <:+ (List.replicate n b).flatten :=
      ⟨(List.replicate (k-1) b).flatten, by rw [← flatten_replicate_add, show k-1+(d+1)=n by omega]⟩
    have h := congrArg List.length hV
    rw [List.length_append, length_flatten_replicate] at h
    have hm : n*b.length = (k-1)*b.length + (d+1)*b.length := by
      rw [← Nat.add_mul, show k-1+(d+1)=n by omega]
    exact List.suffix_of_suffix_length_le s1 s2 (by rw [length_flatten_replicate]; omega)
  have hin := s.isInfix.trans (S41.pow_prefix_pow b (by omega : d+1 ≤ k-1)).isInfix
  have hv := S41.infix_invRev s.isInfix
  rw [S41.invRev_pow] at hv
  have e2 := (Packing.mono L hv).trans (raw (rt_inv T h3 _ hb) (d+1))
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub := S41.infix_invRev (hin.trans (pref.isInfix.trans ((rotate_infix_sq A q).trans hsq)))
  have rot := rt_rot T h3
  have e3 := subword_bound T h7 h12 hi h3 (score L) (mono _) (two_sides rot)
    (fun h => Packing.left rot h) (fun h => Packing.right rot h)
    (fun h => Packing.zero rot le_rfl h) (T.invRev_mem_can h7 hi hA) hsub
  refine ⟨FreeGroup.invRev V, ?_, ?_⟩
  · simpa only [List.append_nil] using turn_conj T hb hV []
  · change score L (A.rotate q) ≤ score L (T.can i Y) + 31 at hbd
    change score L (T.can i (FreeGroup.invRev V)) + (k-d-82) ≤ score L (T.can i Y)
    omega


end Burnside253
