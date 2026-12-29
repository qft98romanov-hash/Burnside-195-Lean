-- Ported from Burnside367, changed Dec 2026. GPL-3.0-only. See CHANGES.md.
import BurnsideOdd.Section72c
namespace Burnside253
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c
variable {m n : ℕ} {R : ℕ∞} {i : ℕ}
variable (T : Tower m n 10 0 R)
variable (h3 : T.IH3At (i+1))
/- A long segment in powers of an unlisted period gives a whole number of
periods inside one rotation. The extra period accounts for the wrap. -/
include h3 in
theorem large_rotation {A a U : Wd m} {k N : ℕ}
    (hn : FreeGroup.mk A ^ n ∉ relN T.Rel (i+1)) (ha : a ∈ Rt T (i+1))
    (hf : FracPower a U) (hu : U <:+: (List.replicate N A).flatten)
    (hl : (k+1)*a.length < U.length) :
    ∃ q b, b ∈ Rt T (i+1) ∧ (List.replicate k b).flatten <+: A.rotate q := by
  have p := rt_prim T h3 _ ha
  have len : U.length < A.length + a.length := by
    by_contra! h
    obtain ⟨c,s,e⟩ := fw_power p (ne_nil_of_pow_not_mem hn) hf hu h
    apply hn
    rw [e]
    exact pow_mem_of_root le_rfl (rt_rot T h3 _ ha c)
  rw [Nat.add_mul, one_mul] at hl
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix p.length_pos hf (k := k) (by omega)
  obtain ⟨q,hq⟩ := Sec72.prefix_rotate_of_infix_pow (hj.isInfix.trans hu)
    (by rw [length_flatten_replicate, List.length_rotate]; omega)
  exact ⟨q,_,rt_rot T h3 _ ha j,hq⟩

end Burnside253
