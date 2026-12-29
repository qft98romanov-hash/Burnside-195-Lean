-- SPDX-License-Identifier: GPL-3.0-only
-- Short and wrapping cases adapted from Burnside253.Cycle and Wrap.
import Burnside253.RepeatFamily

/-! Two inexpensive single replacements for the same cycle potential. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Pack10
variable {m n i k d : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

/-- Coarse bound for a full turn when there are at most 42 periods
to insert. The two subword estimates cost 30 apiece. -/
theorem coarse (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (hn : 110 ≤ n) (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {A b Z : Wd m} {q : ℕ} (hk : k+d=n) (hd : 31 ≤ d) (gap : 102 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : (List.replicate k b).flatten ++ Z = A.rotate q) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + 20 < score (Rt T (i+1)) (A.rotate q) := by
  let L := Rt T (i+1)
  let U := (List.replicate k b).flatten
  let V := FreeGroup.invRev (List.replicate d b).flatten
  have hrot := rt_rot T h3
  have e1 : k-10 ≤ score L U :=
    Pack10.full hrot hb (rt_prim T h3 _ hb) k
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub : U ++ Z <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    unfold U
    rw [he]
    exact (rotate_infix_sq A q).trans hsq
  have hV : V <:+: FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) :=
    S41.infix_invRev ((S41.pow_prefix_pow b (by omega : d ≤ k)).isInfix.trans
      ((List.prefix_append U Z).isInfix.trans hsub))
  have hm : FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r) ∈ T.Can i := by
    have e := T.can_mem i hi (FreeGroup.invRev (l ++ (List.replicate 10 A).flatten ++ r))
    rw [h7 i hi, T.ih6 i hi _ hA] at e
    exact e


  have e3 : score L V ≤ d-9 := by
    unfold V
    rw [S41.invRev_pow]
    exact raw T h3 ind (rt_inv T h3 _ hb) ⟨d,List.infix_rfl⟩ (by rw [length_flatten_replicate])
  have e3' := subword T h7 h12 hi h3 hm hV
  have e4 := subword T h7 h12 hi h3 hA ((List.suffix_append U Z).isInfix.trans hsub)
  have e5 := product_bound T hi h3 (score L) (mono _) (cut hrot)
    (fun h => Pack10.right hrot h) V Z
  have e6 := Pack10.add L U Z
  rw [← he]
  refine ⟨V ++ Z, turn_conj T hb (V := (List.replicate d b).flatten)
    (by rw [← flatten_replicate_add, hk]) Z, ?_⟩
  change score L (T.can i (V ++ Z)) + 20 < score L (U ++ Z)
  unfold L at *; omega

/-- A cyclic occurrence straddling the entire rotation consumes
at most one extra reversed period; there is no remainder. -/
theorem wrap (h7 : T.H7) (h12 : T.H12 0) (hi : (i : ℕ∞) ≤ R)
    (hn : 110 ≤ n) (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {A b : Wd m} {q : ℕ} (hk : k + d = n) (hd : 31 ≤ d) (gap : 43 + d < k)
    (hc : A ∈ T.Cycl i) (hb : b ∈ Rt T (i+1))
    (he : A.rotate q <+: (List.replicate n b).flatten)
    (hlo : (k-1)*b.length ≤ (A.rotate q).length) :
    ∃ W, Conj (relN T.Rel (i+1)) (A.rotate q) W ∧
      score (Rt T (i+1)) (T.can i W) + 20 < score (Rt T (i+1)) (A.rotate q) := by
  let L := Rt T (i+1)
  have pref : (List.replicate (k-1) b).flatten <+: A.rotate q :=
    List.prefix_of_prefix_length_le (S41.pow_prefix_pow b (by omega : k-1 ≤ n)) he
      (by rw [length_flatten_replicate]; exact hlo)
  have hp := (rt_prim T h3 _ hb).length_pos
  have e1 : k-1-10 ≤ score L (A.rotate q) :=
    (Pack10.full (rt_rot T h3) hb (rt_prim T h3 _ hb) (k-1)).trans (Pack10.mono _ pref.isInfix)
  obtain ⟨V,hV⟩ := he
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

  have e2 := (Pack10.mono L hv).trans
    (raw T h3 ind (rt_inv T h3 _ hb) ⟨d+1,List.infix_rfl⟩ (K:=d+1) (by rw [length_flatten_replicate]))
  obtain ⟨l,r,hA⟩ := cycl_witness T hc
  have hsq : A ++ A <:+: l ++ (List.replicate 10 A).flatten ++ r := by
    rw [← S41.pow_two]
    exact (S41.pow_prefix_pow A (by decide : 2 ≤ 10)).isInfix.trans ⟨l,r,rfl⟩
  have hsub := S41.infix_invRev (hin.trans (pref.isInfix.trans ((rotate_infix_sq A q).trans hsq)))

  have e3 := subword T h7 h12 hi h3 (T.invRev_mem_can h7 hi hA) hsub
  refine ⟨FreeGroup.invRev V, ?_, ?_⟩
  · simpa only [List.append_nil] using turn_conj T hb hV []
  · change score L (T.can i (FreeGroup.invRev V)) + 20 < score L (A.rotate q)
    unfold L at *; omega

end Burnside253.Repeat
