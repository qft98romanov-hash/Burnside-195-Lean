-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LineShort
import Burnside253.UnitReject
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}

private theorem middle_frame (eq : P++M++Q = F++X++G)
    (lp : P.length ≤ F.length) (lq : Q.length ≤ G.length) : X <:+: M := by
  have l : P <+: F++X++G := ⟨M++Q,by rw [← List.append_assoc];exact eq⟩
  have r : Q <:+ F++X++G := ⟨P++M,eq⟩
  obtain ⟨J,rfl⟩ := List.prefix_of_prefix_length_le l
    (show F <+: F++X++G from ⟨X++G,by simp⟩) lp
  obtain ⟨K,rfl⟩ := List.suffix_of_suffix_length_le r (List.suffix_append _ _) lq
  refine ⟨J,K,?_⟩
  apply List.append_cancel_right (bs:=Q)
  apply List.append_cancel_left (as:=P)
  simpa only [List.append_assoc] using eq.symm

theorem word_frame (word : D=P++M++Q) (l : P.length ≤ i) (r : i≤j)
    (stop : j≤P.length+M.length) :
    ∃ L X R, D=L++X++R ∧ L.length=i ∧ X.length=j-i ∧ X <:+: M := by
  let L := D.take i
  let X := (D.drop i).take (j-i)
  let R := (D.drop i).drop (j-i)
  have len : D.length=P.length+M.length+Q.length := by rw [word,List.length_append,List.length_append]
  have e : D=L++X++R := by
    simp only [L,X,R,List.append_assoc,List.take_append_drop]
  refine ⟨L,X,R,e,by unfold L;rw [List.length_take];omega,
    by unfold X;rw [List.length_take,List.length_drop];omega,
    middle_frame (word.symm.trans e) (by unfold L;rw [List.length_take];omega) ?_⟩
  unfold R
  rw [List.length_drop,List.length_drop];omega

theorem power_frame (one : 1 ≤ n) (ha : NewFree T a) (word : D=P++M++Q)
    (fa : FracPower a M) (l : P.length ≤ i) (stop : i+10*a.length≤P.length+M.length) :
    ∃ L W R, D=L++ten W++R ∧ L.length=i ∧ W.length=a.length ∧ NewFree T W := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word l (by omega) stop
  have fr := Sec72.fracPower_infix fa sub
  obtain ⟨j,h⟩ := S44.rot_pow_prefix (k:=10) ha.1.length_pos fr (by omega)
  have eq : ten (a.rotate j) = X := h.eq_of_length (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact ⟨L,a.rotate j,R,by rw [eq,e],len,List.length_rotate _ _,ha.rotate one j⟩

theorem clip_line (hc : Selection.Root T k c)
    (pos : c.length < a.length) (fy : FracPower a Y) (gy : FracPower (invRev c) Y)
    (long : 2*c.length < Y.length)
    (word : D=P++M++Q) (fa : FracPower a M)
    (read : Reads D (lineOf c hc.prim q) i j)
    (meet : max i P.length ≤ min j (P.length+M.length)) :
    min j (P.length+M.length) - max i P.length + 1 < a.length := by
  obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame word (le_max_right ..) meet (min_le_right ..)
  rw [←sx]
  apply negative_blocks hc pos fy gy long (Sec72.fracPower_infix fa sub)
  apply (frac_iff hc.prim L X R).mpr
  refine ⟨q,?_⟩
  rw [←e]
  refine ⟨by omega,by have := read.bound;omega,?_⟩
  intro x lx ux
  exact read.at_pos x (by omega) (by omega)

theorem pair_occurs (ha : 0<a.length) (fa : FracPower a X) (len : X.length≤a.length) :
    X <:+: (List.replicate 2 a).flatten := by
  obtain ⟨i,b,pre⟩ := S44b.frac_prefix_rot ha fa
  by_cases z : b=0
  · subst b
    simp at pre
    simp [pre]
  have sub : a.rotate i <+: (List.replicate b (a.rotate i)).flatten := by
    simpa using (TowerFull.pow_prefix_le (a:=a.rotate i) (show 1≤b by omega))
  have sx := List.prefix_of_prefix_length_le pre sub (by rw [List.length_rotate];omega)
  have inside : a.rotate i <:+: (List.replicate 2 a).flatten := by
    simpa using (rotation_infix a i 1)
  exact sx.isInfix.trans inside
#print axioms clip_line
end Burnside253.Paths.WindowTurn
