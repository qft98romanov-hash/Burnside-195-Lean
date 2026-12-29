-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OrbitIndex
import Burnside253.CornerBars

/-! The exact interval of strict sites of the output list.  Translation
by one word period is a constant index shift over the whole interval. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

def InsideTen (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ l < (X.s i).start ∧ (X.s i).stop < l+10*v

structure StrictSites (X : Config m) (N l v t u : ℕ) : Prop where
  first : InsideTen X N l v t
  last : InsideTen X N l v u
  range : ∀ j, t ≤ j ∧ j ≤ u → InsideTen X N l v j
  lo : (X.s t).start ≤ l+v
  hi : l+10*v ≤ (X.s u).stop+v

namespace Index
variable (ix : Index F N p X)
include ix

theorem gap31 (hi : On N i) (hj : On N j) (he : On N e)
    (ij : i < j) (je : j < e) :
    (X.s i).stop + 27*p j < (X.s e).start := by
  have bar (s) (hs : On N s) : Bar F X.w (p s) (X.s s) := by
    obtain ⟨_,hit,h,w⟩ := ix.label hs
    rw [h,w]
    exact Square.marked_bar hit
  obtain ⟨_,x,cx,_,rx⟩ := bar i hi
  obtain ⟨_,z,cz,_,rz⟩ := bar e he
  obtain ⟨y,cy,py,ry,rhy⟩ := ix.rich hj
  have good : Marks.Good _ _ ⟨y,(X.s j).start,(X.s j).stop⟩ := ⟨cy,ry,rhy⟩
  obtain ⟨a,h₁,h₂,c⟩ := rhy
  obtain ⟨al,ar⟩ := ix.strict hi hj ij
  obtain ⟨bl,br⟩ := ix.strict hj he je
  have l : (X.s i).stop < a + 10*y.p := good.before cx rx al ar h₁ c
  have r : a + 37*y.p < (X.s e).start := good.after cz rz bl br h₂ c
  omega

end Index
end Burnside253.Paths.Track

