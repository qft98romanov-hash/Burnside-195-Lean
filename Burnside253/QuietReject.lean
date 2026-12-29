-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietCap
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

theorem QuietSpan.clash (h : QuietSpan T (g.v x).w P a Q)
    (cp : ClearCopy O (g.v x) (active N x) j l w s)
    (eq : O.w=U++M++V)
    (structured : QuietCenter T hn M)
    (low : P.length ≤ l) (high : l+w ≤ P.length+111*a.length)
    (late : l ≤ t) (early : t+8*a.length ≤ l+w)
    (fromL : U.length ≤ s+(t-l))
    (toR : s+(t+8*a.length-l) ≤ U.length+M.length) : False := by
  obtain ⟨A,X,B,e,la,lx,sub⟩ := word_frame h.word (i:=t) (j:=t+8*a.length)
    (by omega) (by omega) (by rw [length_flatten_replicate];omega)
  obtain ⟨L,Y,R,f,ll,ly,sub'⟩ := word_frame eq fromL (by omega) toR
  have same : X = Y := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < X.length
    · have read := cp.at_pos (t-l+i) (by omega)
      rwa [e,f,show l+(t-l+i)=A.length+i by omega,show s+(t-l+i)=L.length+i by omega,
        at_middle A X B lt,at_middle L Y R (by omega)] at read
    rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have fr := Sec72.fracPower_infix (show FracPower a (List.replicate 113 a).flatten from
      ⟨113,List.infix_refl _⟩) sub
  rw [same] at fr
  have := h.cap structured fr sub'
  omega

theorem quiet_impossible [Stable T] [Splice6 T]
    (prep : Prepared T hn L E R U M V D)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (pre : L <+: X) (suf : R <:+ Z)
    (ml : ¬ ReachesLeft D L F) (mr : ¬ ReachesRight D R G)
    (structured : QuietCenter T hn M) (win : CheapInput T hn X Z (U++M++V))
    (quiet : QuietPowers T a 12) (ha : NewFree T a)
    (word : D=P++(List.replicate 113 a).flatten++Q)
    (late : P.length+92*a.length ≤ F.length) (early : F.length ≤ P.length+94*a.length)
    (room : F.length+8*a.length+G.length ≤ D.length) : False := by
  obtain ⟨N,p,O,A,g,ix,orig,h,tg,fw,bw,out⟩ := flex_ends hn prep.output
    (show U.length+V.length ≤ (U++M++V).length by simp only [List.length_append];omega)
  rw [←out] at word ml mr room
  have span : QuietSpan T (g.v (Incoming.solve A n)).w P a Q :=
    ⟨ha,quiet,word,(g.valid _).can⟩
  have count := h.short_count203 ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    orig prep.seam (by rw [orig];exact win)
  obtain ⟨j,l,w,s,cp,sl,el,sr,er⟩ := span.copy count
  have ml' : ¬ReachesLeft (g.v (Incoming.solve A n)).w U F := by
    rintro ⟨Y,pre,pf,len⟩
    exact ml ⟨Y,pre,pf.trans prep.left,len⟩
  have mr' : ¬ReachesRight (g.v (Incoming.solve A n)).w V G := by
    rintro ⟨Y,suf,sf,len⟩
    exact mr ⟨Y,suf,sf.trans prep.right,len⟩
  obtain ⟨lo,hi⟩ := span.shell h ix tg lb left right (prep.left.trans pre) (prep.right.trans suf)
    ml' mr' orig cp sl el sr er late early room
  exact span.clash cp orig structured (by omega) er (by omega) (by omega) lo hi

#print axioms quiet_impossible
end Burnside253.Paths.WindowTurn
