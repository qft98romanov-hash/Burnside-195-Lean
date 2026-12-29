-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietShell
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

namespace QuietSpan
variable (h : QuietSpan T D P a Q)
include h

theorem free_short (f : Sec72.Free (nextRoots T hn).set 10 Y) (fr : FracPower a Y) :
    Y.length < 2*a.length := by
  by_contra! long
  obtain ⟨j,hj⟩ := S44.rot_pow_prefix (k:=2) h.root.1.length_pos fr long
  obtain ⟨rt,W,old,sub⟩ := h.root.phase_old hn h.old h.occ j
  obtain ⟨b,hb,⟨z,part⟩,_⟩ := rt.hidden_root hn old sub
  have two : (a.rotate j).rotate z <:+: (List.replicate 2 (a.rotate j)).flatten := by
    simpa using (rotation_infix (a.rotate j) z 1)
  exact f b hb (part.trans (two.trans hj.isInfix))

theorem short_frame (e : M=L++X++R) (eq : M=A++Y++B) (fr : FracPower a X)
    (f : Sec72.Free (nextRoots T hn).set 10 Y ∨ ∃ b, b ∈ (nextRoots T hn).set ∧ FracPower b Y) :
    min (L.length+X.length) (A.length+Y.length) <
      max L.length A.length + 2*a.length := by
  by_contra! long
  obtain ⟨J,W,K,e',st,sz,sub⟩ := word_frame e
    (i:=max L.length A.length) (j:=min (L.length+X.length) (A.length+Y.length))
    (by omega) (by omega) (by omega)
  have sub' : W <:+: Y := by
    have len := congrArg List.length (eq.symm.trans e')
    simp only [List.length_append] at len
    have pre : A <+: J++W++K := ⟨Y++B,by rw [←List.append_assoc,←eq,e']⟩
    have suf : B <:+ J++W++K := ⟨A++Y,eq.symm.trans e'⟩
    obtain ⟨U,rU⟩ := List.prefix_of_prefix_length_le pre
      (show J <+: J++W++K from ⟨W++K,by simp⟩) (by omega)
    obtain ⟨V,rV⟩ := List.suffix_of_suffix_length_le suf (List.suffix_append _ _) (by omega)
    refine ⟨U,V,?_⟩
    apply List.append_cancel_right (bs:=B)
    apply List.append_cancel_left (as:=A)
    simpa only [←rU,←rV,List.append_assoc] using e'.symm.trans eq
  have fw := Sec72.fracPower_infix fr sub
  have soon : W.length < 2*a.length := by
    rcases f with f|⟨b,hb,fb⟩
    · exact h.free_short (hn:=hn) (fun c hc cyc => f c hc (cyc.trans sub')) fw
    exact splice_overlap hn (D:=withRoots T) rfl h.root.1 h.root.2.2 h.old h.occ
      ((Selection.root_iff hn).mpr hb) fw (Sec72.fracPower_infix fb sub')
  omega

theorem cap (structured : QuietCenter T hn M) (fr : FracPower a X) (sub : X <:+: M) :
    X.length < 6*a.length := by
  obtain ⟨L,R,z⟩ := sub
  obtain ⟨A,Y,B,w,fa,fb,fy⟩ := structured
  have e := z.symm
  have first := h.short_frame (hn:=hn) e (show M=[]++A++(Y++B) by rw [w];simp)
    fr (.inl fa)
  have mid := h.short_frame (hn:=hn) e w fr fy
  have last := h.short_frame (hn:=hn) e (show M=(A++Y)++B++[] by simp [w])
    fr (.inl fb)
  have len := congrArg List.length (z.trans w)
  simp only [List.length_nil,List.length_append] at first last len
  omega
end QuietSpan
end Burnside253.Paths.WindowTurn
