-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorTailBase
import Burnside253.NextWindowPath
import Burnside253.NextWindowHub

/-! Strengthen the actual witness by retaining the rank-k triangle if
there was no preparation turn. It is not enough that all three sides
are 10-free in this branch. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

theorem DonorShape.soft (h : DonorShape T one X Z U M V) : SoftShape T one X Z U M V := by
  rcases h with ⟨B,C,K,tri,fb,fc,xz,zz,red⟩|h
  · exact .inl ⟨_,_,_,fun b hb => tri.2.2.1.2 b hb.prim (fun j _ hj => hb.fresh j hj),fb,fc,xz,zz,red⟩
  exact .inr h

end Burnside253.Paths.Track
