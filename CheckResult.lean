-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253
universe u
example : Infinite (BurnsideOdd.Burnside 2 195) := Burnside253.infinite195
example : Infinite (BurnsideOdd.Burnside 2 195) := Burnside253.Binary.direct195
example (ι : Type u) [Nontrivial ι] :
    Infinite (FreeGroup ι ⧸ Subgroup.normalClosure {g : FreeGroup ι | ∃ x, g = x ^ 195}) :=
  Burnside253.infinite_all_bases195 ι
example (ι : Type u) [Nontrivial ι] (n : ℕ) (h : 195 ∣ n) :
    Infinite (FreeGroup ι ⧸ Subgroup.normalClosure (Set.range fun g : FreeGroup ι => g ^ n)) :=
  by
    have e : (Set.range fun g : FreeGroup ι => g ^ n) = {g : FreeGroup ι | ∃ x, g = x ^ n} := by
      ext g
      exact exists_congr fun x => eq_comm
    rw [e]
    exact Burnside253.infinite_multiples195 ι n h
example : Infinite (BurnsideOdd.Burnside 2 390) :=
  Burnside253.infinite_multiples195 (Fin 2) 390 (by decide)
#check Burnside253.infinite195
#print axioms Burnside253.infinite195
#check Burnside253.infinite_all_bases195
#print axioms Burnside253.infinite_all_bases195
#check Burnside253.infinite_multiples195
#print axioms Burnside253.infinite_multiples195
#check Burnside253.narrow_195
#print axioms Burnside253.narrow_195
#check Burnside253.reduced_195
#print axioms Burnside253.reduced_195
#check Burnside253.Binary.direct195
#print axioms Burnside253.Binary.direct195
#check Burnside253.Binary.ball195
#print axioms Burnside253.Binary.ball195
#check Burnside253.Direct.power75
#print axioms Burnside253.Direct.power75
#check Burnside253.Direct.normal195
#print axioms Burnside253.Direct.normal195
#check Burnside253.Direct.reduced195
#print axioms Burnside253.Direct.reduced195
#check Burnside253.Binary.infinite_binary
#print axioms Burnside253.Binary.infinite_binary
#check Burnside253.Binary.separation45
#print axioms Burnside253.Binary.separation45
#check Burnside253.Binary.encode_injective
#print axioms Burnside253.Binary.encode_injective
#check Burnside253.Paths.Hub.product_fast
#print axioms Burnside253.Paths.Hub.product_fast
#check Burnside253.Paths.Hub.selectedTower195
#print axioms Burnside253.Paths.Hub.selectedTower195
#check Burnside253.Paths.Hub.tower_nf
#print axioms Burnside253.Paths.Hub.tower_nf
#check Burnside253.Paths.Hub.via_residue
#print axioms Burnside253.Paths.Hub.via_residue
#check Burnside253.Paths.WindowTurn.NearPay.step
#print axioms Burnside253.Paths.WindowTurn.NearPay.step
#check Burnside253.Paths.WindowTurn.hush_impossible
#print axioms Burnside253.Paths.WindowTurn.hush_impossible
#check Burnside253.Paths.WindowTurn.no_rich_inside
#print axioms Burnside253.Paths.WindowTurn.no_rich_inside
#check Burnside253.Paths.WindowTurn.narrow_rank
#print axioms Burnside253.Paths.WindowTurn.narrow_rank
#check Burnside253.Direct.kernel_union
#print axioms Burnside253.Direct.kernel_union
#check Burnside253.Direct.separation75
#print axioms Burnside253.Direct.separation75
