-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastQuick
import Burnside253.FastRecover
import Burnside253.SoftRawReturn
import Burnside253.FastAlign
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

def Echo (T : TowerFull m n 10 0 (k : ℕ∞)) (A L : Wd m) (s : ℕ) : Prop :=
  ∀ {q B I I'}, Square.Side T (withRoots T) q A B I I' → I.start = s → L <+: B

theorem echo_full_power (lb : 195 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (aX : a <+: X)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pow : invRev (List.replicate n a).flatten = C++W)
    (ex : L++D++W++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length)
    (pref : M <+: W) (limit : M.length ≤ 11*a.length) :
    Echo T A (L++D++M) P.length := by
  intro q F J J' side start
  obtain ⟨_,per⟩ := bar.inject (side.bars rfl hn).1 (st.trans start.symm)
  obtain ⟨P',H,R',b,S,A',G,B',h,t,sz,word,rfl,js,_⟩ := side
  have eqP : P = P' := by
    have l : P <+: A := ⟨X++R,by rw [←List.append_assoc,eqA]⟩
    have r : P' <+: A := ⟨H++R',by rw [←List.append_assoc,word]⟩
    exact (List.prefix_of_prefix_length_le l r (by omega)).eq_of_length (by omega)
  subst P'
  have eqX : X++R=H++R' := by
    have := eqA.symm.trans word
    rw [List.append_assoc,List.append_assoc] at this
    exact List.append_cancel_left this
  have le := h.large
  have bH := S44b.prefix_pow_comparable (S41.pow_prefix_pow b hn)
    (show H <+: _ from ⟨_,h.eq⟩) (by rw [S41.pow_one];omega)
  rw [S41.pow_one] at bH
  have ab : a=b := by
    have pre := aX.trans (List.prefix_append _ R)
    rw [eqX] at pre
    exact (List.prefix_of_prefix_length_le pre (bH.trans (List.prefix_append _ R')) (by omega)).eq_of_length (by omega)
  subst b
  have high := (TailChart.fixed_strip (by omega) fixed).2
  rw [word,←nextRoots_eq T (withRoots T) hn rfl] at high
  have bd := high a rt H (List.infix_append_right.trans List.infix_append_left)
    ⟨n,(show H <+: _ from ⟨_,h.eq⟩).isInfix⟩
  rw [Nat.add_mul] at bd
  have cls : T.toTower.cls k (L++D) = T.toTower.cls k (P++(invRev (List.replicate n a).flatten).take C.length) := by
    rw [pow,List.take_left,ep]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    rw [←setData_can_of_le T (withRoots T) le_rfl]
    apply ((setData T (withRoots T)).toTower.cls_eq_iff le_rfl).mp
    unfold oldClass at cl
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_append _ _ L Z,←cl,mul_assoc]
  have can : L++D++(invRev (List.replicate n a).flatten).drop C.length++invRev P ∈ T.Can k := by
    rw [pow,List.drop_left]
    have rev := h.back_can
    rw [pow] at rev
    have fp : FracPower (invRev a) W := ⟨n,C,[],by rw [←S41.invRev_pow,pow,List.append_nil]⟩
    have floor := Nat.mul_le_mul_right a.length lb
    have size := congrArg List.length pow
    simp only [FreeGroup.invRev_length,length_flatten_replicate,List.length_append] at size
    exact mix_ten (X:=Y) hn (rt.inverse le_rfl) fp (by rw [FreeGroup.invRev_length];omega)
      ex (Q:=invRev R'++invRev H++C) (by simpa only [List.append_assoc] using rev)
  have floor := Nat.mul_le_mul_right a.length lb
  obtain ⟨u,lo,_,pre,_⟩ := h.extension_more rfl t (by omega) cls can
    (m₀:=C.length) (by simp [Transport.part]) le_rfl
  rw [Transport.part,pow,List.drop_left] at pre
  have keep : M <+: W.take (u-C.length) := List.prefix_of_prefix_length_le pref
    (List.take_prefix _ _) (by have := pref.length_le;rw [List.length_take];omega)
  obtain ⟨E,hE⟩ := keep
  have start : L++D++M <+: L++D++W.take (u-C.length) := ⟨E,by rw [List.append_assoc,hE]⟩
  exact (start.trans pre).trans (List.prefix_append _ _)

theorem echo_from_power (lb : 195 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (aX : a <+: X)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (pow : invRev (List.replicate n a).flatten = C++W)
    (ex : L++D++W++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length) :
    Echo T A L P.length := by
  intro q F J J' side start
  exact ((List.prefix_append L D).trans (List.prefix_append _ _)).trans
    (echo_full_power lb fixed eqA ep rt aX cl pow ex small bar st List.nil_prefix
      (by simp) side start)

theorem echo_of_first (lb : 195 ≤ n) (fixed : A ∈ Decided.fixedWords T)
    (eqA : A = P++X++R) (ep : P=L++Z)
    (rt : Selection.Root T k a) (xu : X <+: U) (big : 24*a.length ≤ X.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (eq : U++invRev (C++W++E) = (List.replicate n a).flatten)
    (ex : L++D++W++E++invRev U++Y ∈ T.Can k)
    (small : C.length ≤ 10*a.length)
    (bar : Bar (nextRoots T hn) A a.length I) (st : I.start=P.length) :
    Echo T A L P.length := by
  have aX := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
    (xu.trans (show U <+: _ from ⟨_,eq⟩)) (by rw [S41.pow_one];omega)
  have pow : invRev (List.replicate n a).flatten = C++(W++E++invRev U) := by
    rw [←eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev];simp only [List.append_assoc]
  rw [S41.pow_one] at aX
  intro q F J J' side start
  exact echo_from_power (Y:=Y) lb fixed eqA ep rt aX cl pow
    (by simpa only [List.append_assoc] using ex) small bar st side start
end Burnside253.Paths.WindowTurn
