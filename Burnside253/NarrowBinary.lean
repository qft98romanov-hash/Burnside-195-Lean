-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NarrowFinish
import Burnside253.Words201

namespace Burnside253
universe u
/-- Power relations on an arbitrary basis. -/
abbrev powersOn (ι : Type u) (n : ℕ) : Subgroup (FreeGroup ι) :=
  Subgroup.normalClosure {g : FreeGroup ι | ∃ x, g = x ^ n}

/-- Both a quotient of the basis and passage to a divisor of the
exponent induce a surjection. -/
theorem infinite_of_basis_map {ι : Type u} {κ : Type*} {d n : ℕ}
    {f : ι → κ} (onto : Function.Surjective f) (div : d ∣ n)
    (base : Infinite (FreeGroup κ ⧸ powersOn κ d)) :
    Infinite (FreeGroup ι ⧸ powersOn ι n) := by
  let φ := FreeGroup.map f
  have h : powersOn ι n ≤ (powersOn κ d).comap φ := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x,rfl⟩
    apply Subgroup.mem_comap.mpr
    apply Subgroup.subset_normalClosure
    obtain ⟨j,rfl⟩ := div
    exact ⟨φ x ^ j,by rw [map_pow,mul_comm d j,pow_mul]⟩
  exact Infinite.of_surjective _ (QuotientGroup.map_surjective_of_surjective _ _ φ
    (QuotientGroup.mk_surjective.comp (FreeGroup.map_surjective onto)) h)

end Burnside253

namespace Burnside253.Paths.Hub
open Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

theorem selectedTower195 {n : ℕ} (lb : 195 ≤ n) (ho : n%2=1) (hn : n=195) (res : ReducedStep n) :
    ∃ T : TowerFull 2 n 10 0 ⊤, ∀ r, r ≠ 2 → T.toTower.RelSpecAt r := by
  obtain ⟨U,h,hu⟩ := residue_seed (by omega) ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  let inv : Invariant n := fun _ T => Mix T ∧ Splice6 T ∧ NearPay T
  let first : Good inv 0 := ⟨U,h,hu⟩
  suffices next : Next par inv from
    ⟨limitTower par inv first next, limit_spec par inv first next⟩
  intro j u
  have hs := u.2.1
  obtain ⟨hmix,six,fork⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (product_fast lb ho hs (Nat.succ_pos j) hmix six fork))
  rw [Decided.fixed_eq227 lb ho hs (by omega)] at local_ok
  obtain ⟨dec,d⟩ := (Decided.full_iff227 lb ho hs (by omega)).mp local_ok
  let D := {Decided.data227 lb u.1 with dec := dec}
  have inp : Step.Input u.1 D ((n+83)/2) := Inside.input_of_rows par _ _ d
  have can : (setData u.1 D).Can (j+1+1) = fixedWords u.1 := by
    rw [setData_Can_succ, Decided.fixed_eq227 lb ho hs (by omega)]
    rfl
  have rels : ∀ i, i ≤ j+1+1 → (setData u.1 D).Rel i = (setData u.1 (withRoots u.1)).Rel i := by
    intro i hi
    by_cases eq : i = j+1+1
    · subst i
      rw [setData_rel_succ,setData_rel_succ]
      rfl
    rw [setData_rel_of_le u.1 D (by omega),setData_rel_of_le u.1 (withRoots u.1) (by omega)]
  refine ⟨D,inp,hmix.promote lb ho hs (by omega) can rels,six.promote lb ho hs (by omega) can rels,?_⟩
  exact NearPay.step (hmix.promote lb ho hs (by omega) can rels) hn hs (by omega) can rels
    (res j u.1 _ hs hmix six fork can rels)


end Burnside253.Paths.Hub
namespace Burnside253.Binary
open BurnsideOdd
universe u

/-- Distinct reduced words avoiding 45th powers have distinct images. -/
theorem separation45 (n : ℕ) (hn : 195 ≤ n) (ho : n%2 = 1) (h195 : n=195) (res : Paths.Hub.ReducedStep n) :
    Set.InjOn (image n) {w : Wd 2 | FreeGroup.IsReduced w ∧ Avoids45 w} := by
  obtain ⟨T,spec⟩ := Paths.Hub.selectedTower195 hn ho h195 res
  intro u hu v hv eq
  exact separate T hn spec hu.1 hv.1 hu.2 hv.2 eq

/-- Simultaneously separate binary messages of every finite length. -/
theorem encode_injective (n : ℕ) (hn : 195 ≤ n) (ho : n%2 = 1) (h195 : n=195) (res : Paths.Hub.ReducedStep n) :
    Function.Injective (fun s : List Bool => image n (word s)) := by
  intro x y eq
  obtain ⟨rx,fx,ax,_⟩ := properties x
  obtain ⟨ry,fy,ay,_⟩ := properties y
  have h := separation45 n hn ho h195 res (x₁ := word x) (x₂ := word y) ⟨rx,fx⟩ ⟨ry,fy⟩ eq
  exact ax.symm.trans ((congrArg (signs 1) h).trans ay)

/-- There are at least 2^r elements in the radius-2r ball. No claim that
    these particular signed representatives are geodesic is needed. -/
theorem binary_ball (n : ℕ) (hn : 195 ≤ n) (ho : n%2 = 1) (h195 : n=195) (res : Paths.Hub.ReducedStep n) (r : ℕ) :
    ∃ f : (Fin r → Bool) → Wd 2, (∀ x, (f x).length = 2*r ∧ FreeGroup.IsReduced (f x)) ∧
      Function.Injective (fun x => image n (f x)) := by
  refine ⟨fun x => word (List.ofFn x), fun x => ?_, ?_⟩
  · obtain ⟨a,_,_,b⟩ := properties (List.ofFn x)
    exact ⟨b.trans (by rw [List.length_ofFn]),a⟩
  · intro x y h
    exact List.ofFn_injective (encode_injective n hn ho h195 res h)

/-- Infinitude from the binary encoding, independent of the old final theorems. -/
theorem infinite_binary (n : ℕ) (hn : 195 ≤ n) (ho : n%2 = 1) (h195 : n=195) (res : Paths.Hub.ReducedStep n) :
    Infinite (Burnside 2 n) := by
  apply Infinite.of_injective (fun i : ℕ => image n (word (List.replicate i false)))
  intro i j h
  have eq := encode_injective n hn ho h195 res (a₁:=List.replicate i false) (a₂:=List.replicate j false) h
  simpa using congrArg List.length eq

end Burnside253.Binary

#print axioms Burnside253.Binary.binary_ball
#print axioms Burnside253.Binary.infinite_binary
