-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietDefs
import Burnside253.ClearKeep
import Burnside253.ClearArmMirror
import Burnside253.GlueHidden
import Burnside253.NextBudgetShort
import Burnside253.NextShort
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

structure QuietSpan (T : TowerFull m n 10 0 (k : ℕ∞)) (D P a Q : Wd m) : Prop where
  root : NewFree T a
  quiet : QuietPowers T a 12
  word : D=P++(List.replicate 113 a).flatten++Q
  old : D ∈ T.Can k

namespace QuietSpan
variable (h : QuietSpan T D P a Q)

include h in
theorem size : P.length + 113*a.length ≤ D.length := by
  rw [h.word,List.length_append,List.length_append,length_flatten_replicate];omega

include h in
theorem occ : ten a <:+: D := by
  rw [h.word]
  exact (TowerFull.pow_prefix_le (a:=a) (by decide : 10≤113)).isInfix.trans ⟨P,Q,rfl⟩

include h in
theorem reading {y : Line (Fin m × Bool)}
    (cy : (nextRoots T hn).family.current y) (rd : Reads D y i j) :
    min j (P.length+113*a.length) - max i P.length < 2*a.length ∧
    min j (P.length+113*a.length) - max i P.length < 12*y.p := by
  have := h.root.1.length_pos
  have := y.pos
  by_cases meet : max i P.length ≤ min j (P.length+113*a.length)
  · obtain ⟨c,hc,r,rfl⟩ := cy
    have root : Selection.Root T k c := hc
    have rt := (Selection.root_iff hn).mpr root
    obtain ⟨L,X,R,e,len,sx,sub⟩ := word_frame h.word (le_max_right ..) meet
      (by rw [length_flatten_replicate];omega)
    have fx := Sec72.fracPower_infix (show FracPower a (List.replicate 113 a).flatten from
      ⟨113,List.infix_refl _⟩) sub
    have gx : FracPower c X := by
      apply (frac_iff root.prim L X R).mpr
      refine ⟨r,?_⟩
      rw [←e]
      refine ⟨by omega,by have := rd.bound;omega,?_⟩
      intro u lu ru
      exact rd.at_pos u (by omega) (by omega)
    rw [←sx]
    exact ⟨splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ rt fx gx,
      h.quiet rt fx gx⟩
  omega

include h in
theorem strip (bar : Bar (nextRoots T hn) D q I) :
    min I.stop (P.length+113*a.length) - max I.start P.length < 2*a.length ∧
    min I.stop (P.length+113*a.length) - max I.start P.length < 12*q := by
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  exact h.reading cx run.toReads

include h in
theorem gate (one : 1 ≤ n) (s : ℕ) (lo : P.length ≤ s)
    (hi : s+10*a.length ≤ P.length+113*a.length) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ s+2*a.length ≤ u ∧ t<s+5*a.length ∧
      ∃ v w, ClearGate (nextRoots T one) D v w ∧ t ≤ v ∧ w<s+5*a.length := by
  obtain ⟨L,W,R,e,len,sz,fr⟩ := power_frame one h.root h.word ⟨113,List.infix_refl _⟩
    lo (by rw [length_flatten_replicate];omega)
  obtain ⟨b,X,Y,Z,hb,eq,st,en,_⟩ := fr.hidden_pair one h.old (show ten W <:+: D from ⟨L,R,e.symm⟩) L R
  have d : D=X++ten b++Y++ten b++Z := e.trans eq
  refine ⟨_,_,ClearGate.ten_block hb (P:=X) (Q:=Y++ten b++Z) (by simpa only [List.append_assoc] using d),
    by omega,?_,_,_,ClearGate.ten_block hb d,?_,by omega⟩
  · simp only [List.length_append] at en ⊢;omega
  · simp only [List.length_append];omega

include h in
theorem endgate (one : 1 ≤ n) :
    ∃ u t, ClearGate (nextRoots T one) D u t ∧ P.length+109*a.length ≤ u ∧ t<P.length+111*a.length := by
  obtain ⟨b,X,Y,Z,hb,e,lo,hi,_,_,_,small⟩ := h.root.hidden_five one h.old h.occ
  let L := P++(List.replicate 107 a).flatten++X
  have w : D=L++ten b++(Y++ten b++Z++a++Q) := by
    rw [h.word,show 113=107+5+1 by decide,flatten_replicate_add,flatten_replicate_add,e]
    simp [L,List.append_assoc]
  refine ⟨_,_,ClearGate.ten_block hb w,?_,?_⟩ <;>
    simp only [L,List.length_append,ten,length_flatten_replicate] <;> omega
end QuietSpan
end Burnside253.Paths.WindowTurn
