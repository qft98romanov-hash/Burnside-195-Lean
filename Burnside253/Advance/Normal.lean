-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Advance.Retain
import Burnside253.NarrowBinary
import Burnside253.FastRank
namespace Burnside253.Paths.Hub
open Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track First BurnsideOdd.S71d Burnside253.Stage
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Decided (fixedWords)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

private theorem seed_nf (lb : 195 ≤ n) (ho : n%2=1) :
    ∃ U : TowerFull 2 n 10 0 ((1 : ℕ) : ℕ∞), Selection.UpTo U 1 ∧ (∀ A, A ∈ U.Can 1 ↔ NF n A) ∧ Direct.Last U (n-44) 1 ∧ Mix U ∧ Splice6 U ∧ NearPay U := by
  have hn : 3 ≤ n := by omega
  obtain ⟨U,hs,_,_,fix,nf⟩ := First.initial (m := 2) hn ho (by decide : 5 ≤ 10) _
    (towerZeroTriv_decTriv n 10 (by decide))
  refine ⟨U,⟨fun _ => hs 1 le_rfl, fun j hj h => False.elim (by omega)⟩,nf,Direct.seed hs nf (by omega),?_⟩
  have mix : Mix U := by
    intro a Z L R P Q pa ca fresh _ _ x y
    rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
      (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
    · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
      have one := pa _ _ h
      rw [one,S41.pow_one] at h
      exfalso
      apply fresh 1 le_rfl
      rw [(hs 1 le_rfl).1 rfl,h]
      refine ⟨[c],rfl,?_,rfl⟩
      change FreeGroup.IsReduced (_ ++ _)
      rw [List.flatten_replicate_singleton,← List.replicate_add]
      exact isReduced_rep _ _
    unfold joinAt at x y ⊢
    have u := (nf _).mp x
    have v := (nf _).mp y
    refine U.ih9 _ le_rfl _ _ ?_ (List.infix_refl _) ?_
    swap
    · intro e
      have sz := congrArg List.length e
      simp only [List.length_append,length_flatten_replicate,List.length_nil] at sz
      have := pa.length_pos;omega
    apply (nf _).mpr
    exact NF.glue (u.infix List.infix_append_left)
      (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
      (sub.trans (show a <:+: (List.replicate 2 a).flatten by
        have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 2)
        rw [S41.pow_one] at s;exact s.isInfix)) ne
  refine ⟨mix,?_,NearPay.seed lb ho hs mix fix nf⟩
  constructor
  intro a Z L R P Q pa ca fresh _ _ x y
  rcases run_or_break (FreeGroup.IsReduced.infix ca List.infix_append_left)
    (List.length_pos_iff.mp pa.length_pos) with ⟨e,c,ec⟩|⟨c,d,sub,ne⟩
  · have h : a=(List.replicate e [c]).flatten := by rwa [List.flatten_replicate_singleton]
    have one := pa _ _ h
    rw [one,S41.pow_one] at h
    exfalso
    apply fresh 1 le_rfl
    rw [(hs 1 le_rfl).1 rfl,h]
    refine ⟨[c],rfl,?_,rfl⟩
    change FreeGroup.IsReduced (_ ++ _)
    rw [List.flatten_replicate_singleton,← List.replicate_add]
    exact isReduced_rep _ _
  unfold joinAt at x y ⊢
  have u := (nf _).mp x
  have v := (nf _).mp y
  apply (nf _).mpr
  exact NF.glue (u.infix List.infix_append_left)
    (v.infix (by rw [List.append_assoc];exact List.infix_append_right))
    (sub.trans (show a <:+: (List.replicate 6 a).flatten by
      have s:= S41.pow_prefix_pow a (by decide : 1 ≤ 6)
      rw [S41.pow_one] at s;exact s.isInfix)) ne

theorem tower_nf (lb : 195 ≤ n) (ho : n%2=1)
    (hn : n=195) (res : ReducedStep n)
    (prod : ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)),
      Selection.UpTo T (j+1) → Mix T → Splice6 T → NearPay T → IH10At lb T) :
    ∃ T : TowerFull 2 n 10 0 ⊤, (∀ r, r ≠ 2 → T.toTower.RelSpecAt r) ∧
      Direct.Retains T (n-44) ∧ (∀ A, A ∈ T.Can 1 ↔ NF n A) := by
  obtain ⟨U,h,nf,hu⟩ := seed_nf lb ho
  have par : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  let inv : Invariant n := fun j T => Direct.Last T (n-44) j ∧ Mix T ∧ Splice6 T ∧ NearPay T
  let first : Good inv 0 := ⟨U,h,hu⟩
  suffices H : Next par inv by
    refine ⟨limitTower par inv first H, limit_spec par inv first H,
     Direct.last_limit first H (fun _ _ z => z.1),?_⟩
    have a := (limit_extends par inv first H 1).can_set_eq (show 1 < (1:ℕ)+1 by decide)
    have b := (coherent par inv first H 1 0 (by decide)).can_set_eq (show 1 < (0:ℕ)+1+1 by decide)
    intro A
    rw [a,b]
    exact nf A
  intro j u
  have hs := u.2.1
  obtain ⟨_,hmix,six,fork⟩ := u.2.2
  letI : Stable u.1 := ⟨hmix,lb,ho,hs,by omega⟩
  letI : Splice6 u.1 := six
  have local_ok := (products_local_iff lb ho hs (by omega) (.inl hmix)).mp
    ((products_iff_ih10 lb ho hs (by omega)).mpr (prod j u.1 hs hmix six fork))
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
  refine ⟨D,inp,Direct.promote (U:=u.1) (D:=D) (Decided.basic227 lb ho hs (by omega)).small,hmix.promote lb ho hs (by omega) can rels,six.promote lb ho hs (by omega) can rels,?_⟩
  exact NearPay.step (hmix.promote lb ho hs (by omega) can rels) hn hs (by omega) can rels
    (res j u.1 _ hs hmix six fork can rels)

end Burnside253.Paths.Hub
