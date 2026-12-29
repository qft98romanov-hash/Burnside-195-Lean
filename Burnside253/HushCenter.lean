-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushCap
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

theorem QuietCenter.visible (structured : QuietCenter T hn M)
    (bar : Bar (nextRoots T hn) (U++M++V) q I)
    (large : max U.length I.start + 31*q < min (U.length+M.length) I.stop) :
    ∃ A G B, M=A++G++B ∧
      Sec72.Free (nextRoots T hn).set 10 A ∧ Sec72.Free (nextRoots T hn).set 10 B ∧
      I.start ≤ U.length+A.length ∧ U.length+A.length+G.length ≤ I.stop := by
  obtain ⟨A,G,B,rfl,fa,fb,fg⟩ := structured
  have free {W} (f : Sec72.Free (nextRoots T hn).set 10 W) :
      Fits (nextRoots T hn).set 20 W := by
    intro b hb Y sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb f Y sub fr
    omega
  have pos := bar.pos
  obtain ⟨_,x,cx,rfl,rx⟩ := bar
  have fst := inside (P:=U) (Q:=G++B++V) (free fa) cx
    (show Reads (U++A++(G++B++V)) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=U++A++G) (Q:=V) (free fb) cx
    (show Reads (U++A++G++B++V) x I.start I.stop from
      by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd large
  rcases fg with fg|⟨a,ha,frac⟩
  · have := inside (P:=U++A) (Q:=B++V) (free fg) cx
      (show Reads (U++A++G++(B++V)) x I.start I.stop from
        by simpa only [List.append_assoc] using rx.toReads)
    rw [List.length_append] at this
    omega
  obtain ⟨t,rd⟩ := (frac_iff ha.prim (U++A) G (B++V)).mp frac
  let y := lineOf a ha.prim t
  have cy : (nextRoots T hn).family.current y := ⟨a,ha,t,rfl⟩
  have ry : Reads (U++(A++G++B)++V) y (U.length+A.length) (U.length+A.length+G.length) := by
    simpa only [List.append_assoc,List.length_append] using rd
  have xy : x=y := by
    by_contra ne
    have agr := rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
    have := (Geometry.overlap cx cy ne agr).1
    omega
  subst x
  refine ⟨A,G,B,rfl,fa,fb,?_,?_⟩
  · by_contra! bad
    exact rx.left (I.start-1) (by omega) (ry.at_pos _ (by omega) (by omega))
  by_contra! bad
  exact rx.right (ry.at_pos I.stop (by omega) (by omega))

theorem HushSpan.pull (h : HushSpan T (g.v x).w P a Q)
    (cp : ClearCopy O (g.v x) (active N x) j l w s)
    (eq : O.w=U++M++V)
    (low : P.length ≤ l) (high : l+w ≤ P.length+111*a.length)
    (late : l ≤ t) (early : t+u ≤ l+w)
    (fromL : U.length ≤ s+(t-l))
    (toR : s+(t+u-l) ≤ U.length+M.length) :
    ∃ X, FracPower a X ∧ X <:+: M ∧ X.length=u := by
  obtain ⟨A,X,B,e,la,lx,sub⟩ := word_frame h.word (i:=t) (j:=t+u)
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
  exact ⟨Y,fr,sub',by omega⟩
end Burnside253.Paths.WindowTurn
