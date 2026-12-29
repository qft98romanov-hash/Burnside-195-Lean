-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushModel
import Burnside253.QuietClear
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

theorem hush_impossible [Stable T] [Splice6 T]
    (prep : Prepared T hn L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : QuietCenter T hn M) (win : CheapInput T hn X Z (U++M++V))
    (ha : NewFree T a)
    (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length)
    (calm : ∀ {one : 1≤n} {q I}, Square.Rich (nextRoots T one) D q I →
      P.length < I.start → I.stop < P.length+113*a.length → False) : False := by
  obtain ⟨N,p,O,A,g,ix,orig,h,tg,fw,bw,out⟩ := flex_ends hn prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  rw [←out] at word ml mr room calm
  have span : HushSpan T (g.v (Incoming.solve A n)).w P a Q :=
    ⟨ha,calm,word,(g.valid _).can⟩
  have count := h.short_count203 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    orig prep.seam (by rw [orig];exact win)
  have ml' : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F := by
    rintro ⟨Y,pre,pf,len⟩
    exact ml ⟨Y,pre,pf.trans prep.left,len⟩
  have mr' : ¬ReachesRight (g.v (Incoming.solve A n)).w V G := by
    rintro ⟨Y,suf,sf,len⟩
    exact mr ⟨Y,suf,sf.trans prep.right,len⟩
  have model : HushModel g (Incoming.solve A n) P a Q U M V F := by
    refine ⟨span,orig,structured,count,early,late,?_,?_,?_,?_⟩
    · intro j l w s cp low limit up
      exact span.left_end h ix tg lb left (prep.left.trans pre) ml' orig cp low limit up early
    · intro j l w s t cp sl el up sr er
      exact span.right_end h ix tg lb right (prep.right.trans suf) mr' orig cp sl el
        (by omega) sr er (by omega)
    · intro i ind ind'
      obtain ⟨⟨on,bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind
      have on' := (Cube.mem_unmarkedActive.mp ind').1.1
      by_contra! bad
      apply none
      exact g.rich_carried on (h.long_before ix lb left
        ⟨M++V,by rw [orig,List.append_assoc]⟩ (prep.left.trans pre) on on' (by omega) bad bit)
    intro i ind ind'
    obtain ⟨⟨on',bit⟩,none⟩ := Cube.mem_unmarkedActive.mp ind'
    have on := (Cube.mem_unmarkedActive.mp ind).1.1
    by_contra! bad
    have bound := (g.pin_start.bar _ on).bound
    have size : O.w.length=U.length+M.length+V.length := by rw [orig,List.length_append,List.length_append]
    apply none
    exact g.rich_carried on' (Records.long_after (g:=g) ix lb right
      ⟨U++M,orig.symm⟩ (prep.right.trans suf) on' on (by omega) (by omega) bit)
  exact model.impossible lb

#print axioms hush_impossible
end Burnside253.Paths.WindowTurn
