-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietCopy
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

theorem QuietSpan.no_pair (h : QuietSpan T D P a Q)
    (pair : PairClear (nextRoots T hn) D l r (armMark (nextRoots T hn) D l r))
    (lo : P.length ≤ l) (hi : l + 10*a.length ≤ P.length + 113*a.length)
    (limit : r ≤ P.length + 113*a.length) (room : l+7*a.length ≤ r) : False := by
  obtain ⟨s,t,⟨y,cy,ey,ry⟩,low,up,v,w,⟨z,cz,ez,rz⟩,mid,high⟩ := h.gate hn l lo hi
  subst t w
  obtain ⟨f,g,⟨lb,lt,rb,w,cw,rich,rd⟩,first,last⟩ :=
    pair y z s v cy cz (by omega) mid (by omega) ry rz
  have small := (h.reading cw rd).1
  obtain ⟨b,mb,sb,tb⟩ := rich (by omega) (by omega)
  have good := Marks.mem_iff.mp mb
  have := good.long
  have := (h.reading good.current good.run.toReads).2
  omega

theorem right_pair [Stable T] (h : Records g ch) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live ch j → (entry ch j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : V <:+ X) (src : V <:+ O.w)
    (on : i ∈ active N (Incoming.solve ch n)) (late : s+(r-l) ≤ (O.s i).stop)
    (fits : O.w.length-V.length ≤ s) (bound : r ≤ Z.length)
    (same : ∀ j, j < r-l → Z[l+j]? = O.w[s+j]?) :
    PairClear (nextRoots T hn) Z l r (armMark (nextRoots T hn) Z l r) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have oi := (mem_active.mp on).1
  have endp := (g.pin_start.bar _ oi).bound
  apply reverse_pair bound
  apply hf.copy_pair (s:=O.w.length-(s+(r-l))) iy tf (fixed_rev146 lb fixed)
    (prefix_invRev_of_suffix suf) (by rw [base.word];exact prefix_invRev_of_suffix src) on'
    (by rw [base.start oi];omega) (by rw [FreeGroup.invRev_length];omega)
    (by rw [FreeGroup.invRev_length];omega)
  intro t ht
  rw [base.word]
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show Z.length-1-(Z.length-r+t) = l+(r-l-1-t) by omega,
    show O.w.length-1-(O.w.length-(s+(r-l))+t) = s+(r-l-1-t) by omega,
    same _ (by omega)]
end Burnside253.Paths.WindowTurn
