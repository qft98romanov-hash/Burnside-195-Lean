-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubSelect


/-! Canonical representatives exist. Their compatibility with cutting
and gluing is a separate question. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

structure Basic (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop
    extends Step.Canonical T D where
  small : ∀ X, Short T D X → X ∈ D.Can

end Burnside253.Paths.Hub
