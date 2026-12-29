-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastProduct
import Burnside253.ResidueRank

namespace Burnside253
open BurnsideOdd Paths.Hub

/-- Conditional reduction only. No proof of ReducedStep 195 is assumed or exported. -/
theorem at195_of_step (remaining : ReducedStep 195) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 195}) :=
  via_residue (by decide) (by decide) rfl remaining
    (fun j _ hs => product_fast (by decide) (by decide) hs (Nat.succ_pos j))

#print axioms at195_of_step
end Burnside253
