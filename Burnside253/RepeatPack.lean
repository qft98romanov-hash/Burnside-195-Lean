-- Ported from Burnside367, adapted for cost 10 in Dec 2026. GPL-3.0-only. See CHANGES.md.
import Burnside253.Line
import Mathlib.Data.Nat.Find

import Burnside253.Lyndon
import Burnside253.WindowWords
import BurnsideOdd.Lemma515

/-! A block of j full copies with an unbordered cyclic cut earns j−9.
The choice of cut is free on each block. A split costs at most ten,
even when neither fragment has an integral number of copies. -/
namespace Burnside253.Pack10
open BurnsideOdd BurnsideOdd.S72 Geometry Windows
variable {α : Type} {S : Set (List α)} {X Y Z : List α}

inductive Earn (S : Set (List α)) : List α → ℕ → Prop
  | skip (X : List α) : Earn S X 0
  | block {a : List α} {k : ℕ} (ha : a ∈ S) (hp : Primitive a)
      (cl : (lineOf a hp 0).clean 0) : Earn S (List.replicate (k+9) a).flatten k
  | join {U V : List α} {j k : ℕ} : Earn S U j → Earn S V k → Earn S (U ++ V) (j+k)

theorem Earn.bound {k} (e : Earn S X k) : k ≤ X.length := by
  induction e with
  | skip => omega
  | block ha hp cl =>
    rw [length_flatten_replicate]
    exact le_trans (Nat.le_add_right _ 9) (Nat.le_mul_of_pos_right _ hp.length_pos)
  | join _ _ l r => rw [List.length_append]; omega

noncomputable def score (S : Set (List α)) (X : List α) : ℕ := by
  classical
  exact Nat.findGreatest (Earn S X) X.length

theorem optimal (S : Set (List α)) (X : List α) : Earn S X (score S X) := by
  classical
  by_cases h : score S X = 0
  · rw [h]; exact .skip X
  · exact Nat.findGreatest_of_ne_zero (P := Earn S X) (n := X.length) rfl h

theorem Earn.le {k} (e : Earn S X k) : k ≤ score S X := by
  classical
  by_contra! he
  exact Nat.findGreatest_is_greatest (P := Earn S X) he e.bound e

theorem add (S : Set (List α)) (X Y : List α) :
    score S X + score S Y ≤ score S (X ++ Y) :=
  (Earn.join (optimal S X) (optimal S Y)).le

theorem mono (S : Set (List α)) {U V : List α} (h : U <:+: V) : score S U ≤ score S V := by
  obtain ⟨L,R,rfl⟩ := h
  have h1 := add S L U
  have h2 := add S (L ++ U) R
  omega

variable {a : List α}

theorem full (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) (ha : a ∈ S) (hp : Primitive a)
    (k : ℕ) : k-10 ≤ score S (List.replicate k a).flatten := by
  by_cases z : k ≤ 10
  · omega
  obtain ⟨s,lt,clean⟩ := (lineOf a hp 0).exists_clean
  change s < a.length at lt
  have pr := L515.primitive_rotate hp s
  have cl : (lineOf (a.rotate s) pr 0).clean 0 := by
    apply (Line.clean_transfer (x:=lineOf a hp 0) (s:=s) (by exact (List.length_rotate ..).symm) ?_).mp clean
    intro i
    apply Option.some.inj
    rw [lineOf_pw,lineOf_pw,Sec72.pw_rotate]
    simp only [Nat.add_zero, Nat.add_comm]
  have sub : (List.replicate (k-10+9) (a.rotate s)).flatten <:+: (List.replicate k a).flatten := by
    have e := Sec72.pow_split (a.take s) (a.drop s) (k-10+9)
    rw [List.take_append_drop,show k-10+9+1=k by omega] at e
    rw [List.rotate_eq_drop_append_take lt.le]
    exact ⟨_,_,e.symm⟩
  exact (Earn.block (k:=k-10) (rot a ha s) pr cl).le.trans (mono _ sub)

theorem zero (_rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) {t : ℕ}
    (ht : t ≤ 10) (hs : Sec72.Free S t X) : score S X = 0 := by
  suffices aux : ∀ {U k}, Earn S U k → Sec72.Free S t U → k = 0 from aux (optimal S X) hs
  intro U k e
  induction e with
  | skip => intros; rfl
  | @block a k ha hp cl =>
    intro h
    by_contra! nz
    exact h a ha (S41.pow_prefix_pow a (by omega : t ≤ k+9)).isInfix
  | @join U V j k _ _ ih1 ih2 =>
    intro h
    rw [ih1 (fun a ha hu => h a ha (hu.trans (List.prefix_append U V).isInfix)),
        ih2 (fun a ha hu => h a ha (hu.trans (List.suffix_append U V).isInfix))]

private theorem partial_lt {m : ℕ} (ha : a ∈ S) (hp : Primitive a)
    (cl : (lineOf a hp 0).clean 0)
    (part : X <+: (List.replicate m a).flatten ∨ X <:+ (List.replicate m a).flatten) :
    X.length < (score S X + 10)*a.length := by
  by_contra! bad
  let t := score S X+10
  have le : t ≤ m := by
    have len := part.elim List.IsPrefix.length_le List.IsSuffix.length_le
    rw [length_flatten_replicate] at len
    exact Nat.le_of_mul_le_mul_right (bad.trans len) hp.length_pos
  have sub : (List.replicate t a).flatten <:+: X := by
    rcases part with h|h
    · exact (List.prefix_of_prefix_length_le (S41.pow_prefix_pow a le) h
        (by rw [length_flatten_replicate];exact bad)).isInfix
    have suf : (List.replicate t a).flatten <:+ (List.replicate m a).flatten :=
      ⟨(List.replicate (m-t) a).flatten,by rw [←flatten_replicate_add,Nat.sub_add_cancel le]⟩
    exact (List.suffix_of_suffix_length_le suf h (by rw [length_flatten_replicate];exact bad)).isInfix
  exact Nat.not_succ_le_self _ ((Earn.block (k:=score S X+1) ha hp cl).le.trans (mono _ sub))

theorem split {Z : List α} {k} (e : Earn S Z k) :
    ∀ X Y, Z = X ++ Y → k ≤ score S X + score S Y + 10 := by
  induction e with
  | skip => intros; omega
  | @block a k ha hp cl =>
    intro X Y eq
    have b1 := partial_lt ha hp cl (.inl (show X <+: (List.replicate (k+9) a).flatten from ⟨Y,eq.symm⟩))
    have b2 := partial_lt ha hp cl (.inr (show Y <:+ (List.replicate (k+9) a).flatten from ⟨X,eq.symm⟩))
    have h := congrArg List.length eq
    rw [List.length_append,length_flatten_replicate] at h
    by_contra! bad
    have m := Nat.mul_le_mul_right a.length
      (show score S X + score S Y + 10 + 10 ≤ k+9 by omega)
    simp only [Nat.add_mul] at b1 b2 h m
    omega
  | @join U V j k eu ev i1 i2 =>
    intro X Y h
    rcases List.append_eq_append_iff.mp h with ⟨A,hx,hv⟩|⟨A,hu,hy⟩
    · subst X
      have l := add S U A
      have r := i2 A Y hv
      have := eu.le
      omega
    subst Y
    have r := add S A V
    have l := i1 X A hu
    have := ev.le
    omega

theorem cut (_rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S) (X Y) :
    score S (X ++ Y) ≤ score S X + score S Y + 10 :=
  split (optimal S (X ++ Y)) X Y rfl

theorem left (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
    (hs : Sec72.Free S 10 X) : score S (X ++ Y) ≤ score S Y + 10 := by
  simpa only [zero rot (by decide) hs,Nat.zero_add] using cut rot X Y

theorem right (rot : ∀ a ∈ S, ∀ k, a.rotate k ∈ S)
    (hs : Sec72.Free S 10 Y) : score S (X ++ Y) ≤ score S X + 10 := by
  simpa only [zero rot (by decide) hs,Nat.add_zero] using cut rot X Y

private theorem agree_period (D : Roots α) {b : List α} {m : ℕ}
    (ha : a ∈ D.set) (hp : Primitive a) (cl : (lineOf a hp 0).clean 0)
    (hb : b ∈ D.set) (long : 10 ≤ m) (f : FracPower b (List.replicate m a).flatten) :
    a.length = b.length := by
  obtain ⟨r,h⟩ := f.letters
  let x := lineOf a hp 0
  let y := lineOf b (D.primitive b hb) r
  have ca : D.family.current x := ⟨_,ha,0,rfl⟩
  have cb : D.family.current y := ⟨_,hb,r,rfl⟩
  have mt : Match x y 0 (10*a.length) := by
    intro i _ lt
    have sz : i < (List.replicate m a).flatten.length := by
      rw [length_flatten_replicate]
      exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right _ long)
    apply Option.some.inj
    rw [show x = lineOf a hp 0 from rfl,show y = lineOf b (D.primitive b hb) r from rfl,
      lineOf_pw,lineOf_pw,Nat.zero_add,←h i sz,List.getElem?_eq_getElem sz]
    exact pw_eq_of_prefix (List.prefix_refl _) sz
  have eq : x=y := by
    by_contra ne
    exact mt.no_clean_left ca cb ne (r:=0) le_rfl le_rfl cl
  exact congrArg Line.p eq

theorem raw_estimate (D : Roots α) {b U : List α} (hb : b ∈ D.set) (hU : FracPower b U) :
    score D.set U = 0 ∨ (score D.set U + 9)*b.length ≤ U.length := by
  suffices prop : ∀ {X k}, Earn D.set X k → FracPower b X →
      k = 0 ∨ (k + 9)*b.length ≤ X.length from prop (optimal _ _) hU
  intro X k ex
  induction ex with
  | skip => exact fun _ => Or.inl rfl
  | @block a k ha hp cl =>
    intro g
    by_cases z : k = 0
    · exact .inl z
    right
    rw [length_flatten_replicate,agree_period D ha hp cl hb (by omega) g]
  | @join A B j k _ _ qa qb =>
    intro f
    specialize qa (Sec72.fracPower_infix f List.infix_append_left)
    specialize qb (Sec72.fracPower_infix f List.infix_append_right)
    rw [List.length_append]
    rcases qa with rfl|qa
    · rw [Nat.zero_add];omega
    rcases qb with rfl|qb
    · rw [Nat.add_zero];omega
    right
    simp only [Nat.add_mul] at qa qb ⊢
    omega

variable {m n i : ℕ} {R : ℕ∞}

def Independent (T : Tower m n 10 0 R) (i : ℕ) : Prop :=
  ∀ a ∈ Rt T (i+1), Sec72.Free (Rt T (i+1)) 10 a

theorem raw (T : Tower m n 10 0 R)
    (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {b U : Wd m} (hb : b ∈ Rt T (i+1)) (hU : FracPower b U)
    {K : ℕ} (len : U.length ≤ K*b.length) :
    score (Rt T (i+1)) U ≤ K-9 := by
  let D : Roots (Fin m × Bool) := ⟨Rt T (i+1),rt_prim T h3,rt_rot T h3,ind⟩
  rcases raw_estimate D hb hU with z|s
  · exact z.trans_le (Nat.zero_le _)
  have h := Nat.le_of_mul_le_mul_right (s.trans len) (rt_prim T h3 _ hb).length_pos
  change score (Rt T (i+1)) U + 9 ≤ K at h
  omega

#print axioms cut
#print axioms raw
end Burnside253.Pack10

namespace Burnside253.Pack10
open BurnsideOdd BurnsideOdd.S72 Geometry Windows
theorem raw_strict {m n i : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)
    (h3 : T.IH3At (i+1)) (ind : Independent T i)
    {b U : Wd m} (hb : b ∈ Rt T (i+1)) (hU : FracPower b U)
    {K : ℕ} (len : U.length < K*b.length) :
    score (Rt T (i+1)) U ≤ K-10 := by
  let D : Roots (Fin m × Bool) := ⟨Rt T (i+1),rt_prim T h3,rt_rot T h3,ind⟩
  rcases raw_estimate D hb hU with z|s
  · exact z.trans_le (Nat.zero_le _)
  have h := Nat.lt_of_mul_lt_mul_right (s.trans_lt len)
  change score (Rt T (i+1)) U + 9 < K at h
  omega
end Burnside253.Pack10
