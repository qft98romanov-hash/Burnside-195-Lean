-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeIH9


/-! Choosing core representatives compatibly with inversion. Short words
take precedence. All remaining choices are made once per unordered
pair of inverse classes, without an ordering of the quotient. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

def Short (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X : Wd m) : Prop :=
  X ∈ T.Can k ∧ Fits (roots D n) (n-44) X

theorem Short.core {X : Wd m} (hx : Short T D X) : Core T D X :=
  ⟨hx.1,hx.2.mono (by omega)⟩

end Burnside253.Paths.Hub
