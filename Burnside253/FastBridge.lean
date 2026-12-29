-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastArm
import Burnside253.FastDense
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}


/-- Six copies can occur at another rank-compatible period within the
common prefix. The outer period need occur only twice. -/
theorem splice_hidden [Splice6 T] (hn : 1 ≤ n) (rb : Selection.Root T k b)
    (f : FracPower b H) (sub : H <:+: X) (size : 6*b.length ≤ H.length)
    (left : L++X++R ∈ T.Can k) (right : P++X++Q ∈ T.Can k) : L++X++Q ∈ T.Can k := by
  obtain ⟨t,pre⟩ := S44.rot_pow_prefix rb.prim.length_pos f size
  obtain ⟨M,N,eq⟩ := pre.isInfix.trans sub
  have rt := rb.rotate hn le_rfl t
  obtain ⟨Z,old,inc⟩ := rt.long
  have ten_sub : ten (b.rotate t) <:+: Z :=
    (TowerFull.pow_prefix_le (a:=b.rotate t) (show 10 ≤ 10*n by omega)).isInfix.trans inc
  rw [←eq] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [joinAt,List.append_assoc] using Splice6.get (T:=T)
    (L:=L++M) (R:=N++R) (P:=P++M) (Q:=N++Q) rt.prim rt.red rt.fresh old ten_sub
    (by simpa only [joinAt,List.append_assoc] using left)
    (by simpa only [joinAt,List.append_assoc] using right)

theorem arc209 [Splice6 T] {C S : Wd m}
    (lb : 195 ≤ n) (rt : Selection.Root T k a)
    (can : P++R ∈ T.Can k) (word : P++U++Q ∈ T.Can k)
    (large : 10*a.length ≤ U.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pre : X <+: R) (xu : X <+: U) (big : 2*a.length ≤ X.length)
    (eq : U++invRev (C++G++E) = (List.replicate n a).flatten)
    (ex : L++D++G++S ∈ T.Can k) (len : 11*a.length ≤ G.length)
    (sub : H <+: G) (rb : Selection.Root T k b) (fb : FracPower b H)
    (longH : 7*b.length < H.length) (lt : b.length < a.length) : Bridge213 T a.length Z R D H := by
  have hn : 1 ≤ n := by omega
  have fu : FracPower a U := ⟨n,(show U <+: _ from ⟨_,eq⟩).isInfix⟩
  have invG : FracPower a (invRev G) :=
    ⟨n,U++invRev E,invRev C,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append];simp only [List.append_assoc]⟩
  have fH := Sec72.fracPower_infix invG (S71d.invRev_suffix_of_prefix sub).isInfix
  have Hsmall := (double_read_zero hn rt (rb.inverse le_rfl)
    (by rw [FreeGroup.invRev_length];omega) fH (fracPower_invRev fb)).2.2
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at Hsmall
  obtain ⟨T',sH,sX,sT⟩ := seam_factor (d:=6*b.length) rt.prim fH
    (Sec72.fracPower_infix fu xu.isInfix)
    (by rw [FreeGroup.invRev_length];omega) (by omega) (by rw [FreeGroup.invRev_length];omega)
  have subpow := Sec72.fracPower_infix (fracPower_invRev fb) sH
  obtain ⟨J,ej⟩ := show X <+: R from pre
  obtain ⟨F,hF⟩ := show X <+: U from xu
  have ext : P++(List.replicate n a).flatten++R ∈ T.Can k := by
    obtain ⟨S,hS⟩ := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
      (show U <+: (List.replicate n a).flatten from ⟨_,eq⟩)
      (by rw [length_flatten_replicate];omega)
    have base := word
    rw [← hS,←List.append_assoc P,List.append_assoc _ S] at base
    have amp := T.ih11 k le_rfl a P (S++Q) P (S++Q) rt.prim rt.red rt.fresh base base (n+10) (by omega)
    rw [flatten_replicate_add,←List.append_assoc P,←List.append_assoc _ S,List.append_assoc _ (List.replicate 10 a).flatten S,hS,
      ← hF,←List.append_assoc _ X,List.append_assoc _ F] at amp
    rw [←ej,←List.append_assoc] at can ⊢
    exact splice_hidden hn (rb.inverse le_rfl) subpow sX
      (by rw [FreeGroup.invRev_length,sT]) amp can
  have old : P++U++invRev E++invRev G++(invRev C++R) ∈ T.Can k := by
    rw [← eq,FreeGroup.invRev_append,FreeGroup.invRev_append] at ext
    simpa only [List.append_assoc] using ext
  have other := T.invRev_mem_can le_rfl ex
  simp only [FreeGroup.invRev_append] at other
  have subG : FracPower a (invRev G) :=
    ⟨n,U++invRev E,invRev C,by rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_append];simp only [List.append_assoc]⟩
  have mixed := mix_ten hn rt subG (by rw [FreeGroup.invRev_length];omega) old
    (show invRev S++invRev G++(invRev D++invRev L) ∈ T.Can k by
      simpa only [List.append_assoc] using other)
  obtain ⟨T'',h⟩ := sub
  refine ⟨C,P++U++invRev E++invRev T'',X,invRev a,invRev L,cl,?_,?_,pre,big,rt.inverse le_rfl,
    FreeGroup.invRev_length,?_⟩
  · rw [← h,FreeGroup.invRev_append] at old
    simpa only [List.append_assoc] using old
  · rw [← h,FreeGroup.invRev_append] at mixed
    simpa only [List.append_assoc] using mixed
  · obtain ⟨F,f⟩ := xu
    refine ⟨n+n,C++G++E++invRev F,T''++E++invRev U,?_⟩
    rw [flatten_replicate_add,← S41.invRev_pow,← eq,← f,← h]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]

end Burnside253.Paths.WindowTurn
