-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LineReject
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

theorem recover_old (fixed : D ∈ T.Can k) (eq : T.can k (D++Q)=A) :
    T.can k (A++invRev Q)=D := by
  rw [←eq,T.toTower.can_append_left le_rfl]
  have yes : T.can k (D++Q++invRev Q) = T.can k D := by
    apply (T.toTower.cls_eq_iff le_rfl).mp
    rw [Tower.cls_append,Tower.cls_append,Tower.cls_invRev,mul_inv_cancel_right]
  exact yes.trans (T.ih6 k le_rfl _ fixed)

theorem missed_left (r : Ready T (withRoots T) F H R a S)
    (sub : H++B++W <+: (List.replicate n a).flatten) (wide : 0<W.length)
    (word : D=F++(H++B)++W++invRev K) : ¬ ReachesLeft D (F++H++R) (F++H) := by
  rintro ⟨L,low,high,late⟩
  let V := (B++W).take 1
  have size : V.length=1 := by unfold V;rw [List.length_take,List.length_append];omega
  have pre : F++H++V <+: D := by
    refine ⟨(B++W).drop 1++invRev K,?_⟩
    rw [←List.append_assoc,List.append_assoc (F++H),List.take_append_drop,word]
    simp only [List.append_assoc]
  have l : (F++H++V).length≤L.length := by rw [List.length_append,size];omega
  obtain ⟨Z,z⟩ := (List.prefix_of_prefix_length_le pre low l).trans high
  have rv : V++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have sub' : H++V <+: H++B++W := by
    exact ⟨(B++W).drop 1,by rw [List.append_assoc,List.take_append_drop,List.append_assoc]⟩
  have yes : FracPower a (H++V) := ⟨n,(sub'.trans sub).isInfix⟩
  have vanish := (r.maximal.2 [] V F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl r.pos).mpr r.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_nil] at bad
  omega

theorem missed_right (one : 1≤n)
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (lt : a.length < b.length)
    (sub : H++B++W <+: (List.replicate n a).flatten)
    (long : H.length+19*a.length < H.length+B.length+W.length)
    (line : FracPower b (invRev J++W)) (enough : 12*b.length ≤ J.length)
    (word : D=F++(H++B)++W++invRev K)
    (right : Z=invRev (K++invRev W++(J++U))) :
    ∃ G, (F++H).length+8*a.length+G.length ≤ D.length ∧ ¬ ReachesRight D Z G := by
  let V := (B++W).drop (8*a.length)
  have lv : V.length=B.length+W.length-8*a.length := by
    unfold V;rw [List.length_drop,List.length_append]
  let L := (B++W).take (8*a.length)
  have e : L++V = B++W := List.take_append_drop _ _
  have lv' : 11*a.length < V.length := by omega
  have le : D=F++H++L++(V++invRev K) := by
    rw [word,←List.append_assoc (F++H++L),List.append_assoc (F++H) L,e]
    simp only [List.append_assoc]
  refine ⟨V++invRev K,?_,?_⟩
  · rw [word];simp only [List.length_append];omega
  rintro ⟨P,d,h,after⟩
  have yes := (List.suffix_of_suffix_length_le (show V++invRev K <:+ D from ⟨_,le.symm⟩) d after.le).trans h
  have positive : 11*a.length ≤ (invRev J++W).length := by
    rw [List.length_append,FreeGroup.invRev_length];omega
  have suf : invRev J++W++invRev K <:+ Z := by
    refine ⟨invRev U,?_⟩
    simp only [right,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have both : FracPower a V := by
    apply Exists.intro n
    have piece : H++B++W = H++L++V := by rw [List.append_assoc H L,e,List.append_assoc]
    rw [piece] at sub
    exact List.infix_append_right.trans sub.isInfix
  rcases le_total V.length (invRev J++W).length with less|more
  · obtain ⟨M,q⟩ := List.suffix_of_suffix_length_le yes suf (by simpa only [List.length_append] using Nat.add_le_add_right less (invRev K).length)
    rw [← List.append_assoc] at q
    have r : V <:+ invRev J++W := ⟨_,List.append_cancel_right q⟩
    exact lv'.not_ge (near_limit one ha hb lt both (Sec72.fracPower_infix line r.isInfix)).le
  obtain ⟨M,q⟩ := List.suffix_of_suffix_length_le suf yes (by simpa only [List.length_append] using Nat.add_le_add_right more (invRev K).length)
  rw [← List.append_assoc] at q
  have r : invRev J++W <:+ V := ⟨_,List.append_cancel_right q⟩
  exact positive.not_gt (near_limit one ha hb lt (Sec72.fracPower_infix both r.isInfix) line)

#print axioms missed_right
end Burnside253.Paths.WindowTurn
