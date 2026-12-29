-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushPair
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (Chain entry live)
variable {m n k i j q u s t l r w N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b c U V H M Y G C S F : Wd m} {I I' : Span}
    {p : ℕ → ℕ} {O : Config m} {g : Cube T (withRoots T) hn N p O} {x : ℕ → Bool}
    {ch : Chain}

theorem HushSpan.left_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (pre : U <+: X)
    (ml : ¬ ReachesLeft (g.v (Incoming.solve ch n)).w U F)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : P.length < l) (el : l+7*a.length ≤ F.length)
    (sr : F.length ≤ l+w) (er : F.length ≤ P.length+94*a.length) :
    U.length ≤ s+(F.length-l) := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), i ≤ j
  · obtain ⟨i,on,ij⟩ := ex
    have step := cp.left i on ij
    have pair := rec.copy_pair (l:=l) (r:=F.length) (s:=s) ix tg left pre orig on
      (by unfold Span.stop at step;omega) bad.le (show F.length ≤ (g.v (Incoming.solve ch n)).w.length by omega)
      (fun u hu => cp.at_pos u (by omega))
    exact h.no_pair pair (by omega) (by omega) (by omega) (by omega)
  push Not at ex
  have fst := cp.first ex
  have same := cp.prefix_same ex
  let W := O.w.take (s+w+1)
  have out : W <+: (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.take_prefix ..
  have len : W.length=s+w+1 := by unfold W;rw [List.length_take];omega
  have ow : W <+: O.w := List.take_prefix ..
  apply ml
  rcases le_total U.length W.length with le|le
  · exact ⟨U,(List.prefix_of_prefix_length_le orig ow le).trans out,List.prefix_refl _,by omega⟩
  exact ⟨W,out,List.prefix_of_prefix_length_le ow orig le,by omega⟩

theorem HushSpan.right_end [Stable T] (h : HushSpan T (g.v (Incoming.solve ch n)).w P a Q)
    (rec : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (right : Z ∈ Decided.fixedWords T)
    (suf : V <:+ Z)
    (mr : ¬ ReachesRight (g.v (Incoming.solve ch n)).w V G)
    (eq : O.w=U++M++V)
    (cp : ClearCopy O (g.v (Incoming.solve ch n)) (active N (Incoming.solve ch n)) j l w s)
    (sl : l ≤ t) (el : P.length < t) (up : t ≤ P.length+102*a.length)
    (sr : t+7*a.length ≤ l+w) (er : l+w ≤ P.length+111*a.length)
    (room : t+G.length ≤ (g.v (Incoming.solve ch n)).w.length) :
    s+(t-l) ≤ U.length+M.length := by
  have pos := h.root.1.length_pos
  have orig : U <+: O.w := ⟨M++V,by rw [eq,List.append_assoc]⟩
  have tip : V <:+ O.w := ⟨U++M,eq.symm⟩
  have size : O.w.length=U.length+M.length+V.length := by rw [eq,List.length_append,List.length_append]
  have := cp.pos
  have := cp.oldPos
  have := cp.oldBound
  have := cp.bound
  by_contra! bad
  by_cases ex : ∃ i ∈ active N (Incoming.solve ch n), j < i
  · obtain ⟨i,on,ji⟩ := ex
    have step := cp.right i on ji
    let u := t
    have ug : l ≤ u := by unfold u;omega
    have uh : u+7*a.length ≤ l+w := by unfold u;omega
    have pair := right_pair (l:=u) (r:=l+w) (s:=s+(u-l)) rec ix tg (by omega) right suf tip on
      (by unfold Span.stop;omega) (by unfold u;omega)
      (show l+w ≤ (g.v (Incoming.solve ch n)).w.length by omega) (by
        intro v hv
        have := cp.at_pos (u-l+v) (by omega)
        rwa [show l+(u-l+v)=u+v by omega,← Nat.add_assoc s] at this)
    exact h.no_pair pair (by omega) (by unfold u;omega) (by omega) uh
  push Not at ex
  have lst := cp.last ex
  have same := cp.suffix_same ex
  let W := O.w.drop (s-1)
  have out : W <:+ (g.v (Incoming.solve ch n)).w := by
    unfold W
    rw [←same]
    exact List.drop_suffix ..
  have len : W.length=O.w.length-(s-1) := List.length_drop
  have ow : W <:+ O.w := List.drop_suffix ..
  apply mr
  rcases le_total V.length W.length with le|le
  · exact ⟨V,(List.suffix_of_suffix_length_le tip ow le).trans out,List.suffix_refl _,by omega⟩
  exact ⟨W,out,List.suffix_of_suffix_length_le ow tip le,by omega⟩
end Burnside253.Paths.WindowTurn
