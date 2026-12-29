-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lower227Powers
import Burnside253.HubLocal

/-! The ordinary sample parameter n−72
suffices for the original rank-step interface with parameter n+83.
Only product, prefix and splicing tests remain for the fixed rule. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n i w d : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}

theorem Basic.step_samples227 (ho : n%2 = 1) (lower : 195 ≤ n) (c : Basic T D) (through : Step.Through12 T D)
    (test : Pair.Samples (setData T D).toTower i (n-72) ((n-44)/2)) : Inside.Input T D ((n+83)/2) := by
  have hn : 188 ≤ n := by omega
  let V := Step.partialTower (le_trans (by decide) hn) T D through
  have h5 : RootOverlap V.toTower i :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T D through)
  let K := (n-44)/2
  have fix : ∀ X, X ∈ V.Can i → Bounded V.toTower (i+1) K X → X ∈ V.Can (i+1) := by
    intro X hx hb
    rw [show V.Can (i+1) = D.Can from setData_Can_succ T D]
    rw [show V.Can i = T.Can i from setData_Can_of_le T D le_rfl] at hx
    have fit : Fits (roots D n) (n-44) X := by
      intro a ha u hu fu
      rw [← rt_eq T D] at ha
      have b := hb a u ha fu hu
      have t := Nat.mul_le_mul_right a.length (show 2*K ≤ n-44 by unfold K;omega)
      rw [Nat.mul_assoc] at t
      omega
    exact c.small _ ⟨hx,fit⟩
  have ready : Pair.Samples V.toTower i (n-72) K := by
    intro a s
    exact test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
  have occ := Pair.Samples.occurs_at hn V.h7 V.h11 V.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by unfold K;omega) fix ready
  have desc := Repeat.descent73 T D through.selected (by omega)
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  refine ⟨through,(Inside.iff_period p T D through).mpr ?_⟩
  apply Inside.ih13_of_rows V.toTower (by omega) V.h7 V.h11 V.h12 le_rfl h5
    ((setData T D).ih9 i le_rfl) (by omega : 52 ≤ n-72) desc
  intro a L Z ha hne f
  obtain ⟨Y,r,A,B,hY,h⟩ := Inside.stabilize V.toTower V.h7 V.h11 V.h12 le_rfl hne
    (occ a L Z ha hne f)
  obtain ⟨t,P,Q,out⟩ := Inside.context_shape V.toTower V.h7 V.h11 V.h12 le_rfl h hY L Z
  refine ⟨P,P++Y,fun M => (List.replicate (M-t) Y).flatten ++ Q,
    max 10 t, Nat.le_max_left _ _, ?_⟩
  intro M hM
  constructor
  · exact (out _ (by omega)).trans (List.append_assoc _ _ _)
  · have e := out (M+1) (by omega)
    conv at e => rhs; rw [show M+1-t=(M-t)+1 by omega,List.replicate_succ,List.flatten_cons]
    exact e.trans (by simp only [List.append_assoc])

namespace Decided

noncomputable abbrev data227 (hn : 195 ≤ n) (T : TowerFull m n 10 0 (i : ℕ∞)) :=
  {carrier T (language227 hn T) with can := rule227 hn T}

theorem full_iff227 [Burnside253.Paths.Hub.Stable T] (hn : 195 ≤ n) (ho : n%2 = 1) (hs : Selection.UpTo T i) (hk : 0 < i) :
    Local T (data227 hn T) ↔
      ∃ dec, Inside.Input T {data227 hn T with dec := dec} ((n+83)/2) := by
  constructor
  · intro loc
    have c := basic227 hn ho hs hk
    obtain ⟨dec,h⟩ := c.local_through loc
    exact ⟨dec,(c.with_dec dec).step_samples227 ho (by omega) h (powers227 hn ho hs hk).samples⟩
  · rintro ⟨dec,h⟩
    exact Local.of_through_dec h.toThrough12

end Decided
end Burnside253.Paths.Hub
