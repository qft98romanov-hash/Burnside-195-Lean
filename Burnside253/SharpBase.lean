-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerCarry

/-! The two-copy test is expressed at the level of words so that it
can be assumed before constructing charts and their comparison maps.
It is definitionally equivalent to Paths.Hub.Mix. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

def PairMix (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    L++(List.replicate 2 a).flatten++R ∈ T.Can k →
    P++(List.replicate 2 a).flatten++Q ∈ T.Can k →
    FreeGroup.mk (L++(List.replicate 2 a).flatten++Q) ∉ relN T.Rel k

end Burnside253.Paths.Track
