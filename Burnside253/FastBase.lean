-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubClauses


namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

/-- A splice on two full copies is nontrivial in the rank-k quotient. -/
def Mix (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    joinAt a 2 L R ∈ T.Can k → joinAt a 2 P Q ∈ T.Can k → FreeGroup.mk (joinAt a 2 L Q) ∉ relN T.Rel k

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m k : ℕ} {R S : ℕ → Set (Wd m)}

theorem same_kernel (e : ∀ j, j ≤ k → R j = S j) : relN R k = relN S k := by
  have eq : {w | ∃ j, j ≤ k ∧ w ∈ R j} = {w | ∃ j, j ≤ k ∧ w ∈ S j} := by
    ext w
    constructor
    · rintro ⟨j,hj,mem⟩
      exact ⟨j,hj,by rwa [←e j hj]⟩
    rintro ⟨j,hj,mem⟩
    exact ⟨j,hj,by rwa [e j hj]⟩
  rw [relN,relN,eq]
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
variable {m n k : ℕ}

/-- Six copies of a fresh root suffice for a canonical splice
whenever ten copies occur in some canonical word. -/
class Splice6 (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  get : ∀ {a Z L R P Q : Wd m}, Primitive a → CycRed a → Selection.Fresh T k a →
    Z ∈ T.Can k → ten a <:+: Z →
    joinAt a 6 L R ∈ T.Can k → joinAt a 6 P Q ∈ T.Can k → joinAt a 6 L Q ∈ T.Can k
end Burnside253.Paths.Hub
