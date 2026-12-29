-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HushBar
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

theorem HushSpan.no_pair (h : HushSpan T D P a Q)
    (pair : PairClear (nextRoots T hn) D l r (armMark (nextRoots T hn) D l r))
    (lo : P.length < l) (hi : l + 10*a.length ≤ P.length + 113*a.length)
    (limit : r < P.length + 113*a.length) (room : l+7*a.length ≤ r) : False := by
  obtain ⟨s,t,⟨y,cy,ey,ry⟩,low,up,v,w,⟨z,cz,ez,rz⟩,mid,high⟩ := h.gate hn l lo.le hi
  subst t w
  obtain ⟨f,g,⟨lb,lt,rb,w,cw,rich,rd⟩,first,last⟩ :=
    pair y z s v cy cz (by omega) mid (by omega) ry rz
  have small := h.reading cw rd
  obtain ⟨b,mb,sb,tb⟩ := rich (by omega) (by omega)
  have good := Marks.mem_iff.mp mb
  have rg : Square.Rich (nextRoots T hn) D b.line.p ⟨b.start,b.width⟩ := ordered_rich mb
  have sz : (⟨b.start,b.width⟩ : Span).stop=b.stop := Nat.add_sub_of_le good.run.order
  exact h.calm rg (by simp;omega) (by omega)
end Burnside253.Paths.WindowTurn
