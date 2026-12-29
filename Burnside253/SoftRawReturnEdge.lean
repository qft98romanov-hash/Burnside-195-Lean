-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawReturn

/-! Recover the exact junction in the product of the first word
with the augmented input. Maximality at the *specified* left end
of the turned reading is what stops the cancellation. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {L U R a S X G Y Z I P Q A B C V H : Wd m}

/-- Truncate a phased suffix to the bounded number of available
periods and attach the right-hand extension along that same phase. -/
private theorem return_line (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (pow : A++V++B = (List.replicate n a).flatten)
    (lv : 11*a.length ≤ V.length)
    (hm : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y)
    (suf : U <:+ (List.replicate n a).flatten) (small : P.length < U.length) :
    ∃ H, H++P = U++A ∧ 0 < H.length ∧ FracPower a (H++P++V++Q) := by
  obtain ⟨b,hb,fr⟩ := hm.1
  obtain ⟨N,left,right,_,_⟩ := align hn rt ((at_root sel hn).mp hb) pow lv fr
  have ext : ∀ {Z : Wd m} {p : ℕ}, Z <:+ (List.replicate p a).flatten++A → p ≤ n+N →
      Z <:+ (List.replicate (n+N) a).flatten++A := by
    intro Z p sub le
    obtain ⟨K,e⟩ := TowerFull.pow_suffix_le (a:=a) le
    exact sub.trans ⟨K,by rw [←List.append_assoc,e]⟩
  have longer := ext left (by omega)
  obtain ⟨C,hc⟩ := suf
  have last : U++A <:+ (List.replicate n a).flatten++A :=
    ⟨C,by rw [←List.append_assoc,hc]⟩
  obtain ⟨H,eq⟩ := List.suffix_of_suffix_length_le longer (ext last (by omega))
    (by rw [List.length_append];omega)
  have sz := congrArg List.length eq
  simp only [List.length_append] at sz
  obtain ⟨J,hj⟩ := right
  refine ⟨H,eq,by omega,n+n+N,C,J,?_⟩
  rw [eq,flatten_replicate_add,flatten_replicate_add,←pow]
  rw [←pow] at hc
  rw [show C ++ (U ++ A ++ V ++ Q) ++ J = (C++U)++(A++V)++(Q++J) by
    simp only [List.append_assoc],hc,hj]
  simp only [List.append_assoc]

/-- First product and augmented operand have a literal common
cancelled block, with no further letters to cancel. -/
theorem Ready.return_edge (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (corr : Corresponds T D L R S X G Y) :
    ∃ I J : Wd m,
      T.can k (L++invRev (List.replicate n a).flatten++invRev L) = X++I ∧
      L++(List.replicate n a).flatten++U++R = invRev I++J ∧
      ∀ (c : Fin m × Bool) P Q, X = P++[c] → J = invRev [c]++Q → False := by
  obtain ⟨A,V,B,P,Q,pow,out,first,_,_,small,long⟩ := h.first sel corr
  have mx := corr.1
  rw [out] at mx
  have power : A++V++B = (List.replicate n (invRev a)).flatten :=
    pow.symm.trans (S41.invRev_pow ..)
  have suf : invRev U <:+ (List.replicate n (invRev a)).flatten :=
    ⟨invRev S,by rw [←S41.invRev_pow,←h.eq,FreeGroup.invRev_append]⟩
  obtain ⟨H,base,pos,fr⟩ := return_line h.pos sel (h.root.inverse le_rfl) power
    (by rw [FreeGroup.invRev_length];exact long) mx suf
    (by rw [FreeGroup.invRev_length];have := h.large;omega)
  let I := P++V++B++invRev L
  have split : L++(List.replicate n a).flatten++U = invRev I ++ invRev H := by
    have pre : H++I = invRev (L++(List.replicate n a).flatten++U) := by
      rw [FreeGroup.invRev_append,FreeGroup.invRev_append,pow]
      unfold I
      rw [←List.append_assoc H,←List.append_assoc H,←List.append_assoc H,base]
      simp only [List.append_assoc]
    have inv := congrArg invRev pre
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append] at inv
    exact inv.symm
  refine ⟨I,invRev H++R,by rw [first];simp only [I,List.append_assoc],
    by rw [split,List.append_assoc],?_⟩
  intro c P' Q' eX eJ
  have one : invRev [c] <+: invRev H := List.prefix_of_prefix_length_le
    (show invRev [c] <+: invRev H++R from ⟨Q',eJ.symm⟩) (List.prefix_append _ _)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];simpa)
  obtain ⟨K,hk⟩ := one
  have eq := congrArg invRev hk
  rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at eq
  have sub : [c]++(P++V++Q)++[] <:+: H++P++V++Q := by
    rw [←eq]
    exact ⟨invRev K,[],by simp only [List.append_nil,List.append_assoc]⟩
  have bad := (mx.2 [c] [] P' Y eX (List.nil_append _).symm
    ⟨_,(at_root sel h.pos).mpr (h.root.inverse le_rfl),S44.frac_infix fr sub⟩).1
  contradiction

end Burnside253.Paths
