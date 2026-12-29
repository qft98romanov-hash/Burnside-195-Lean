-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastWidth
import Burnside253.NextWindowPath
import Burnside253.NextWindowHub
import Burnside253.Lower227Join

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L E R U M V X C : Wd m}

def PreciseOrigin (T : TowerFull m n 10 0 (k : ℕ∞)) (L E R U M V : Wd m) : Prop :=
  (U=L ∧ M=E ∧ V=R) ∨
    ∃ P x D y Q a W, P++x <+: L ∧ y++Q <:+ R ∧ 0 < x.length ∧ 0 < y.length ∧
      U <+: P ∧ V <:+ Q ∧ Fits (roots (withRoots T) n) 62 D ∧
      ((x++D).length + 65*a.length ≤ n*a.length ∧ (D++y).length + 65*a.length ≤ n*a.length) ∧
      P++(x++D++y)++Q ∈ T.Can k ∧ Selection.Root T k a ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++D++y) Q ∧
      (n-72)*a.length < (x++D++y).length ∧ (x++D++y).length ≤ n*a.length+75*a.length ∧
      TurnCompl n a (x++D++y) W ∧ T.can k (P++W++Q) = U++M++V ∧
      nextClass T (U++M++V) = nextClass T (P++(x++D++y)++Q)

theorem PreciseOrigin.origin (h : PreciseOrigin T L E R U M V) : Origin T L E R U M V := by
  rcases h with e|⟨P,x,D,y,Q,a,W,l,r,lx,ly,p,q,d,_,rest⟩
  · exact .inl e
  · exact .inr ⟨P,x,D,y,Q,a,W,l,r,lx,ly,p,q,d,rest⟩

end Burnside253.Paths.Hub
