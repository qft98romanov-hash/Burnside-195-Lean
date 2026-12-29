-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/- SPDX-License-Identifier: GPL-3.0-only -/
import Burnside253.First.NF
import Burnside253.First.Canonical

namespace Burnside253.First
open BurnsideOdd
variable {m n : ℕ}
local notation "Lettr" => Fin m × Bool

theorem push_good (c : Lettr) {X : Wd m} (h : NF n (c :: X)) :
    push n c X = c :: X := by
  cases X with
  | nil => rfl
  | cons d X =>
    have hne : d ≠ li c := by
      rintro rfl
      have e := (FreeGroup.isReduced_cons_cons.mp h.1).1 rfl
      simp at e
    have hp : ¬ List.replicate (n / 2) c <+: d :: X := by
      rintro ⟨t,ht⟩
      have := h.2 c (n / 2 + 1) ⟨[],t, by rw [List.replicate_succ]; simp [ht]⟩
      omega
    rw [push, ite_eq_right hne, ite_eq_right hp]

theorem can1_fix {X : Wd m} (h : NF n X) : can1 n X = X := by
  induction X with
  | nil => rfl
  | cons c X ih =>
    rw [can1_cons, ih (h.infix (List.suffix_cons c X).isInfix), push_good c h]

theorem push_full (hn : 3 ≤ n) (c : Lettr) (X : Wd m) :
    push n c (List.replicate (n/2) c ++ X) = List.replicate (n/2) (li c) ++ X := by
  obtain ⟨j,hj⟩ : ∃ j, n/2 = j+1 := ⟨n/2-1, by omega⟩
  rw [hj,List.replicate_succ, List.cons_append,push,ite_eq_right (Ne.symm (li_ne c)), hj]
  rw [← List.cons_append, ← List.replicate_succ, ite_eq_left (List.prefix_append _ _)]
  simp

theorem push_undo (hn : 3 ≤ n) (c : Lettr) {X : Wd m} (h : NF n X) :
    push n (li c) (push n c X) = X := by
  cases X with
  | nil => simp [push,li_li]
  | cons d X =>
    by_cases e : d = li c
    · subst d
      rw [show push n c (li c :: X) = X by rw [push, ite_eq_left rfl]]
      exact push_good _ h
    by_cases p : List.replicate (n/2) c <+: d :: X
    · obtain ⟨t,ht⟩ := p
      rw [← ht, push_full hn, push_full hn, li_li]
    rw [show push n c (d :: X) = c :: d :: X by rw [push, ite_eq_right e, ite_eq_right p]]
    rw [push,li_li,ite_eq_left rfl]

theorem iter_direct (c : Lettr) {X : Wd m} (j : ℕ)
    (h : NF n (List.replicate j c ++ X)) :
    (push n c)^[j] X = List.replicate j c ++ X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append] at h ⊢
    rw [Function.iterate_succ_apply',ih (h.infix (List.suffix_cons _ _).isInfix), push_good c h]

theorem iter_cancel (c : Lettr) (X : Wd m) (j : ℕ) :
    (push n c)^[j] (List.replicate j (li c) ++ X) = X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,List.replicate_succ,List.cons_append,push,ite_eq_left rfl,ih]

theorem iter_other (hn : 3 ≤ n) (ho : n % 2 = 1) (c : Lettr) {X : Wd m}
    (h : NF n X) (hhead : ∀ b ∈ X.head?, c.1 ≠ b.1) :
    (push n c)^[n] X = X := by
  have e : NF n (List.replicate (n/2) c ++ X) := by
    refine NF.append (nf_rep c (by omega)) h ?_
    intro a ha b hb
    rw [eq_of_mem_rep (List.mem_of_getLast? ha)]
    exact hhead _ hb
  have eq : n/2 + (n/2 + 1) = n := by omega
  have q := Function.iterate_add_apply (push n c) (n/2) (n/2 + 1) X
  rw [eq, Function.iterate_succ_apply', iter_direct c _ e, push_full hn, iter_cancel] at q
  exact q

theorem iter_all (hn : 3 ≤ n) (ho : n % 2 = 1) (c : Lettr) {X : Wd m}
    (h : NF n X) : (push n c)^[n] X = X := by
  induction X with
  | nil => exact iter_other hn ho c h (by simp)
  | cons d X ih =>
    have hx := h.infix (List.suffix_cons d X).isInfix
    have ihx := ih hx
    by_cases e : d = c
    · subst d
      have comm := (Function.iterate_succ_apply (push n c) n X).symm.trans
        (Function.iterate_succ_apply' (push n c) n X)
      rw [ihx,push_good c h] at comm
      exact comm
    by_cases f : d = li c
    · subst d
      have hp : push n c (li c :: X) = X := by rw [push, ite_eq_left rfl]
      have key : (push n c)^[n-1] X = li c :: X := by
        have hh : push n c ((push n c)^[n-1] X) = X := by
          rw [← Function.iterate_succ_apply' (push n c) (n-1) X, show (n-1).succ = n by omega,ihx]
        have hf (i : ℕ) : NF n ((push n c)^[i] X) := by
          induction i with
          | zero => exact hx
          | succ i hi => rw [Function.iterate_succ_apply']; exact nf_push hn ho c hi
        have eq := push_undo hn c (hf (n-1))
        rw [hh,push_good _ h] at eq
        exact eq.symm
      have eq := Function.iterate_succ_apply (push n c) (n-1) (li c :: X)
      rw [show (n-1).succ = n by omega,hp,key] at eq
      exact eq
    apply iter_other hn ho c h
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq]
    rintro b rfl he
    apply f
    apply Prod.ext (show d.1 = (li c).1 from he.symm)
    have hne : d.2 ≠ c.2 := fun hb => e (Prod.ext he.symm hb)
    change d.2 = !c.2
    revert hne
    cases d.2 <;> cases c.2 <;> decide

end Burnside253.First

namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind Burnside253.Stage
variable {m n τ : ℕ}
local notation "Lettr" => Fin m × Bool

abbrev State (m n : ℕ) := {X : Wd m // NF n X}
variable (hn : 3 ≤ n) (ho : n % 2 = 1)

noncomputable def perm (c : Lettr) : Equiv.Perm (State m n) where
  toFun X := ⟨push n c X.val, nf_push hn ho c X.property⟩
  invFun X := ⟨push n (li c) X.val, nf_push hn ho (li c) X.property⟩
  left_inv X := Subtype.ext (push_undo hn c X.property)
  right_inv X := Subtype.ext (by simpa only [li_li] using push_undo hn (li c) X.property)

noncomputable def action : FreeGroup (Fin m) →* Equiv.Perm (State m n) :=
  FreeGroup.lift (fun i => perm hn ho (i,true))

theorem letter (c : Lettr) (X : State m n) :
    (action hn ho (FreeGroup.mk [c]) X).val = push n c X.val := by
  rw [action,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨i,b⟩ := c
  cases b <;> rfl

theorem action_rep (c : Lettr) (j : ℕ) (X : State m n) :
    (action hn ho (FreeGroup.mk (List.replicate j c)) X).val = (push n c)^[j] X.val := by
  induction j with
  | zero =>
    rw [List.replicate_zero, show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]
    rfl
  | succ j ih =>
    rw [List.replicate_succ,show c :: List.replicate j c = [c] ++ List.replicate j c from rfl,
      ← FreeGroup.mul_mk,map_mul, Equiv.Perm.mul_apply,letter,ih,Function.iterate_succ_apply']

theorem triv_rep (c : Lettr) :
    action hn ho (FreeGroup.mk (List.replicate n c)) = 1 := by
  apply Equiv.ext
  intro X
  exact Subtype.ext ((action_rep hn ho c n X).trans (iter_all hn ho c X.property))

def blank (h : 3 ≤ n) : State m n := ⟨[],nf_nil (lt_of_lt_of_le (by decide : 0 < 3) h)⟩

theorem eval_nil (w : Wd m) :
    (action hn ho (FreeGroup.mk w) (blank hn)).val = can1 n w := by
  induction w with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons c W ih =>
    rw [can1_cons,show c :: W = [c] ++ W from rfl,
      ← FreeGroup.mul_mk, map_mul, Equiv.Perm.mul_apply,letter,ih]

variable (T : TowerFull m n τ 0 ((0 : ℕ) : ℕ∞))
noncomputable def base : RankData m where
  Rel := relDef T
  Can := {w | NF n w}
  can := can1 n
  dec := T.dec 0

theorem le_kernel :
    relN (setData T (base T)).Rel (0+1) ≤ (action hn ho).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨w, ⟨j,hj,hw⟩,rfl⟩
  rcases (show j = 0 ∨ j = 0+1 by omega) with rfl | rfl
  · rw [setData_rel_of_le T (base T) le_rfl,T.ih3_zero] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    exact one_mem _
  · rw [setData_rel_succ, show (base T).Rel = relDef T from rfl, relDef] at hw
    obtain ⟨x,rfl,_,hx⟩ := hw
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hx
    rw [List.flatten_replicate_singleton]
    exact triv_rep hn ho c

end Burnside253.First

