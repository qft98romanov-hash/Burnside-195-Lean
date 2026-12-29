-- Adapted in December 2026 from the Burnside367 rank-one construction. GPL-3.0-only.
/-
SPDX-License-Identifier: GPL-3.0-only
Derived from M. Matveeva, BurnsideOdd/LowRank.lean and LowRankB.lean,
45336ab361e6a1723b88e46ee911ce49f8bb3781. Independent of the large-n interface.
-/
import Burnside253.First.Stage
import Mathlib.Tactic.Group
namespace Burnside253.First
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S71d
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
variable {m : ℕ}

abbrev li (c : Fin m × Bool) : Fin m × Bool := (c.1, !c.2)

theorem li_ne (c : Fin m × Bool) : li c ≠ c := by
  obtain ⟨x, b⟩ := c
  cases b <;> simp [li]

theorem li_li (c : Fin m × Bool) : li (li c) = c := by
  obtain ⟨x, b⟩ := c
  simp [li]

def NF (n : ℕ) (A : Wd m) : Prop :=
  FreeGroup.IsReduced A ∧ ∀ (c : Fin m × Bool) (k : ℕ), List.replicate k c <:+: A → 2 * k < n

theorem NF.infix {n : ℕ} {A B : Wd m} (h : NF n A) (hB : B <:+: A) : NF n B :=
  ⟨FreeGroup.IsReduced.infix h.1 hB, fun c k hk => h.2 c k (hk.trans hB)⟩

theorem nf_nil {n : ℕ} (hn : 0 < n) : NF n ([] : Wd m) := by
  refine ⟨FreeGroup.IsReduced.nil, fun c k hk => ?_⟩
  have := hk.length_le
  simp at this
  omega

theorem eq_of_mem_rep {c e : Fin m × Bool} {k : ℕ} (h : e ∈ List.replicate k c) : e = c :=
  List.eq_of_mem_replicate h

theorem rep_le_one {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L)
    {c : Fin m × Bool} {k : ℕ} (hk : List.replicate k c <:+: L) : k ≤ 1 := by
  by_contra hk1
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hi : [c, c] <:+: L := by
    refine List.IsInfix.trans ?_ hk
    exact ⟨[], List.replicate j c, by simp [List.replicate_succ]⟩
  have := (h.infix hi)
  rw [List.isChain_cons_cons] at this
  exact this.1 rfl

theorem isReduced_of_chain {L : Wd m} (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) :
    FreeGroup.IsReduced L :=
  h.imp fun _ _ hab e => absurd e hab

theorem nf_of_chain {n : ℕ} (hn : 3 ≤ n) {L : Wd m}
    (h : List.IsChain (fun a b : Fin m × Bool => a.1 ≠ b.1) L) : NF n L :=
  ⟨isReduced_of_chain h, fun c k hk => by have := rep_le_one h hk; omega⟩

theorem isReduced_rep (k : ℕ) (c : Fin m × Bool) : FreeGroup.IsReduced (List.replicate k c) :=
  List.isChain_replicate_of_rel k (fun _ => rfl)

theorem nf_rep {n k : ℕ} (c : Fin m × Bool) (hk : 2 * k < n) : NF n (List.replicate k c) := by
  refine ⟨isReduced_rep k c, fun e j hj => ?_⟩
  have := hj.length_le
  simp at this
  omega

theorem NF.append {n : ℕ} {X Y : Wd m} (hX : NF n X) (hY : NF n Y)
    (hj : ∀ a ∈ X.getLast?, ∀ b ∈ Y.head?, a.1 ≠ b.1) : NF n (X ++ Y) := by
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    exact List.IsChain.append hX.1 hY.1 fun a ha b hb e => absurd e (hj a ha b hb)
  · rcases List.infix_append_iff_ne_nil.mp hk with h | h | ⟨l₁, l₂, h1, h2, e, s1, p2⟩
    · exact hX.2 c k h
    · exact hY.2 c k h
    · exfalso
      have hl1 : ∀ x ∈ l₁, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_left _ hx)
      have hl2 : ∀ x ∈ l₂, x = c := fun x hx => eq_of_mem_rep (e ▸ List.mem_append_right _ hx)
      obtain ⟨a, ha⟩ : ∃ a, l₁.getLast? = some a := by
        cases h : l₁.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp h) h1
        | some a => exact ⟨a, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, l₂.head? = some b := by
        cases l₂ with
        | nil => exact absurd rfl h2
        | cons b _ => exact ⟨b, rfl⟩
      have hXa : X.getLast? = some a := by
        obtain ⟨t, rfl⟩ := s1
        rw [List.getLast?_append, ha]
        rfl
      have hYb : Y.head? = some b := by
        obtain ⟨t, rfl⟩ := p2
        rw [List.head?_append, hb]
        rfl
      have ea : a = c := hl1 a (List.mem_of_getLast? ha)
      have eb : b = c := hl2 b (List.mem_of_head? hb)
      exact hj a hXa b hYb (by rw [ea, eb])

theorem NF.glue {n : ℕ} {P M S : Wd m} (h1 : NF n (P ++ M)) (h2 : NF n (M ++ S))
    {a b : Fin m × Bool} (hab : [a, b] <:+: M) (hne : a.1 ≠ b.1) : NF n (P ++ M ++ S) := by
  have hM0 : M ≠ [] := by
    rintro rfl
    have := hab.length_le
    simp at this
  refine ⟨?_, fun c k hk => ?_⟩
  · unfold FreeGroup.IsReduced
    refine List.IsChain.append h1.1 ((h2.1.infix List.infix_append_right)) ?_
    intro x hx y hy
    have hx' : x ∈ M.getLast? := by
      rw [List.getLast?_append_of_ne_nil _ hM0] at hx
      exact hx
    have h2c : List.IsChain _ (M ++ S) := h2.1
    exact (List.isChain_append.mp h2c).2.2 x hx' y hy
  · rcases List.infix_append_iff.mp hk with h | h | ⟨l₁, l₂, e, s1, p2⟩
    · exact h1.2 c k h
    · exact h2.2 c k (h.trans List.infix_append_right)
    · rcases List.suffix_or_suffix_of_suffix s1 (List.suffix_append P M) with h | h
      · refine h2.2 c k ?_
        rw [e]
        obtain ⟨t, rfl⟩ := h
        obtain ⟨u, rfl⟩ := p2
        exact ⟨t, u, by simp⟩
      · exfalso
        have hMk : [a, b] <:+: List.replicate k c := by
          rw [e]
          exact hab.trans (h.isInfix.trans List.infix_append_left)
        have ea : a = c := eq_of_mem_rep (hMk.subset (by simp))
        have eb : b = c := eq_of_mem_rep (hMk.subset (by simp))
        exact hne (by rw [ea, eb])

open Classical in
noncomputable def push (n : ℕ) (c : Fin m × Bool) : Wd m → Wd m
  | [] => [c]
  | d :: L => if d = li c then L
      else if List.replicate (n / 2) c <+: d :: L then
        List.replicate (n / 2) (li c) ++ (d :: L).drop (n / 2)
      else c :: d :: L

noncomputable def can1 (n : ℕ) (X : Wd m) : Wd m := X.foldr (push n) []

theorem can1_cons (n : ℕ) (c : Fin m × Bool) (X : Wd m) :
    can1 n (c :: X) = push n c (can1 n X) := rfl

theorem nf_push {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (c : Fin m × Bool) {L : Wd m}
    (hL : NF n L) : NF n (push n c L) := by
  have h2 : 2 * (n / 2) + 1 = n := by omega
  have h1 : 1 ≤ n / 2 := by omega
  cases L with
  | nil => exact nf_of_chain hn (List.isChain_singleton c)
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · exact hL.infix (List.suffix_cons d L').isInfix
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop]
      have hRnf : NF n R := hL.infix (by rw [← hR]; exact List.infix_append_right)
      refine NF.append (nf_rep _ (by omega)) hRnf ?_
      intro a ha b hb e
      have ea : a = li c := eq_of_mem_rep (List.mem_of_getLast? ha)
      rw [ea] at e
      obtain ⟨R', rfl⟩ : ∃ R', R = b :: R' := by
        cases R with
        | nil => simp at hb
        | cons b' R' => simp at hb; exact ⟨R', by rw [hb]⟩
      have hred : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2)
          (List.replicate (n / 2) c ++ b :: R') := by
        have := hL.1
        rw [← hR] at this
        exact this
      have hcb := (List.isChain_append.mp hred).2.2 c (by
        rw [List.getLast?_replicate, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]; rfl) b rfl
      have eb : b = c := Prod.ext e.symm (hcb e).symm
      have := hL.2 c (n / 2 + 1) ⟨[], R', by rw [← hR, eb]; simp [List.replicate_succ']⟩
      omega
    · refine ⟨?_, fun e k hk => ?_⟩
      · rw [FreeGroup.isReduced_cons_cons]
        refine ⟨fun e1 => ?_, hL.1⟩
        by_contra e2
        apply hd
        obtain ⟨c1, c2⟩ := c
        obtain ⟨d1, d2⟩ := d
        simp only at e1 e2
        subst e1
        cases c2 <;> cases d2 <;> simp_all [li]
      · rcases List.infix_cons_iff.mp hk with h | h
        · rcases List.prefix_cons_iff.mp h with h0 | ⟨t, ht, htp⟩
          · have := congrArg List.length h0
            simp at this
            omega
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
              cases k with
              | zero => simp at ht
              | succ k' => exact ⟨k', rfl⟩
            rw [List.replicate_succ] at ht
            obtain ⟨rfl, rfl⟩ := List.cons.inj ht
            by_contra hlt
            apply hp
            exact List.IsPrefix.trans
              ⟨List.replicate (k' - n / 2) e, by rw [← List.replicate_add]; congr 1; omega⟩ htp
        · exact hL.2 e k h

theorem nf_can1 {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1) (X : Wd m) : NF n (can1 n X) := by
  induction X with
  | nil => exact nf_nil (by omega)
  | cons c X ih => exact nf_push hn hodd c ih

section Eqv

variable {N : Subgroup (FreeGroup (Fin m))} [hNn : N.Normal]

theorem invRev_rep (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.invRev (List.replicate b c) = List.replicate b (li c) := by
  simp [FreeGroup.invRev, List.map_replicate, List.reverse_replicate]

theorem mk_rep_li (b : ℕ) (c : Fin m × Bool) :
    FreeGroup.mk (List.replicate b (li c)) = (FreeGroup.mk (List.replicate b c))⁻¹ := by
  rw [FreeGroup.inv_mk, invRev_rep]

theorem flip_mem {n : ℕ} (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N)
    (L R : Wd m) (c : Fin m × Bool) {a b : ℕ} (hab : a + b = n) :
    (FreeGroup.mk (L ++ List.replicate a c ++ R))⁻¹ *
      FreeGroup.mk (L ++ List.replicate b (li c) ++ R) ∈ N := by
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk,
    mk_rep_li]
  set x := FreeGroup.mk L
  set y := FreeGroup.mk R
  set p := FreeGroup.mk (List.replicate a c)
  set q := FreeGroup.mk (List.replicate b c)
  have hqp : q * p = FreeGroup.mk (List.replicate n c) := by
    rw [FreeGroup.mul_mk, ← List.replicate_add, show b + a = n by omega]
  have e : (x * p * y)⁻¹ * (x * q⁻¹ * y) = y⁻¹ * (q * p)⁻¹ * y⁻¹⁻¹ := by group
  rw [e, hqp]
  exact hNn.conj_mem _ (inv_mem (hN c)) _

theorem push_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (c : Fin m × Bool)
    (L : Wd m) : (FreeGroup.mk (c :: L))⁻¹ * FreeGroup.mk (push n c L) ∈ N := by
  cases L with
  | nil =>
    show (FreeGroup.mk [c])⁻¹ * FreeGroup.mk [c] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons d L' =>
    simp only [push]
    split_ifs with hd hp
    · have e : FreeGroup.mk (c :: d :: L') = FreeGroup.mk L' := by
        rw [hd, show c :: li c :: L' = [c] ++ [li c] ++ L' from rfl, ← FreeGroup.mul_mk,
          ← FreeGroup.mul_mk, show [li c] = List.replicate 1 (li c) from rfl, mk_rep_li,
          show List.replicate 1 c = [c] from rfl, mul_inv_cancel, one_mul]
      rw [e, inv_mul_cancel]
      exact one_mem N
    · obtain ⟨R, hR⟩ := hp
      have hdrop : (d :: L').drop (n / 2) = R := by rw [← hR]; simp
      rw [hdrop, ← hR]
      have e : c :: (List.replicate (n / 2) c ++ R) = [] ++ List.replicate (n / 2 + 1) c ++ R := by
        simp [List.replicate_succ]
      rw [e, show List.replicate (n / 2) (li c) ++ R = [] ++ List.replicate (n / 2) (li c) ++ R
        from rfl]
      exact flip_mem hN [] R c (by omega)
    · rw [inv_mul_cancel]
      exact one_mem N

theorem can1_mem {n : ℕ} (hodd : n % 2 = 1)
    (hN : ∀ c : Fin m × Bool, FreeGroup.mk (List.replicate n c) ∈ N) (X : Wd m) :
    (FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X) ∈ N := by
  induction X with
  | nil =>
    show (FreeGroup.mk [])⁻¹ * FreeGroup.mk [] ∈ N
    rw [inv_mul_cancel]
    exact one_mem N
  | cons c X ih =>
    rw [can1_cons]
    have h2 := push_mem hodd hN c (can1 n X)
    have e : (FreeGroup.mk (c :: X))⁻¹ * FreeGroup.mk (push n c (can1 n X)) =
        ((FreeGroup.mk X)⁻¹ * FreeGroup.mk (can1 n X)) *
          ((FreeGroup.mk (c :: can1 n X))⁻¹ * FreeGroup.mk (push n c (can1 n X))) := by
      rw [show c :: X = [c] ++ X from rfl, show c :: can1 n X = [c] ++ can1 n X from rfl,
        ← FreeGroup.mul_mk, ← FreeGroup.mul_mk]
      group
    rw [e]
    exact mul_mem ih h2

end Eqv

theorem frac_rep {d : Fin m × Bool} {x : Wd m} (hf : FracPower [d] x) :
    x = List.replicate x.length d := by
  obtain ⟨N, hN⟩ := hf
  rw [List.flatten_replicate_singleton] at hN
  exact List.eq_replicate_iff.mpr ⟨rfl, fun e he => eq_of_mem_rep (hN.subset he)⟩


theorem exists_run_prefix (c : Fin m × Bool) :
    ∀ L : Wd m, ∃ b L₀, L = List.replicate b c ++ L₀ ∧ L₀.head? ≠ some c
  | [] => ⟨0, [], rfl, by simp⟩
  | d :: L => by
    by_cases hd : d = c
    · obtain ⟨b, L₀, e, h⟩ := exists_run_prefix c L
      exact ⟨b + 1, L₀, by rw [e, hd, List.replicate_succ]; rfl, h⟩
    · exact ⟨0, d :: L, rfl, by simpa using hd⟩

theorem exists_run_suffix (c : Fin m × Bool) (L : Wd m) :
    ∃ L₀ a, L = L₀ ++ List.replicate a c ∧ L₀.getLast? ≠ some c := by
  obtain ⟨a, L₁, e, h⟩ := exists_run_prefix c L.reverse
  refine ⟨L₁.reverse, a, ?_, by rw [List.getLast?_reverse]; exact h⟩
  have := congrArg List.reverse e
  rw [List.reverse_reverse, List.reverse_append, List.reverse_replicate] at this
  exact this

theorem head_of_prefix_all {c : Fin m × Bool} {l Y : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hp : l <+: Y) : Y.head? = some c := by
  obtain ⟨t, rfl⟩ := hp
  cases l with
  | nil => exact absurd rfl hne
  | cons y l => simp [hall y (by simp)]

theorem last_of_suffix_all {c : Fin m × Bool} {l X : Wd m} (hne : l ≠ [])
    (hall : ∀ x ∈ l, x = c) (hs : l <:+ X) : X.getLast? = some c := by
  obtain ⟨t, rfl⟩ := hs
  obtain ⟨z, hz⟩ : ∃ z, l.getLast? = some z := by
    cases h : l.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
    | some z => exact ⟨z, rfl⟩
  rw [List.getLast?_append, hz, hall z (List.mem_of_getLast? hz)]
  rfl

theorem run_split {c : Fin m × Bool} {k s : ℕ} {X Y : Wd m}
    (hX : X.getLast? ≠ some c) (hY : Y.head? ≠ some c)
    (h : List.replicate k c <:+: X ++ List.replicate s c ++ Y) :
    List.replicate k c <:+: X ∨ List.replicate k c <:+: Y ∨ k ≤ s := by
  rcases List.infix_append_iff_ne_nil.mp h with h1 | h1 | ⟨l₁, l₂, n1, n2, e1, s1, p2⟩
  · rcases List.infix_append_iff_ne_nil.mp h1 with h2 | h2 | ⟨l₃, l₄, n3, n4, e2, s3, p4⟩
    · exact Or.inl h2
    · have := h2.length_le
      simp at this
      exact Or.inr (Or.inr this)
    · exfalso
      exact hX (last_of_suffix_all n3
        (fun x hx => eq_of_mem_rep (e2 ▸ List.mem_append_left _ hx)) s3)
  · exact Or.inr (Or.inl h1)
  · exfalso
    exact hY (head_of_prefix_all n2
      (fun x hx => eq_of_mem_rep (e1 ▸ List.mem_append_right _ hx)) p2)

theorem adj_eq {L₁ L₂ : Wd m} {a b : Fin m × Bool}
    (h : FreeGroup.IsReduced (L₁ ++ a :: b :: L₂)) (e : a.1 = b.1) : a = b := by
  have h' : List.IsChain (fun a b : Fin m × Bool => a.1 = b.1 → a.2 = b.2) (a :: b :: L₂) :=
    List.IsChain.infix h List.infix_append_right
  rw [List.isChain_cons_cons] at h'
  exact Prod.ext e (h'.1 e)

theorem all_eq_of_no_break : ∀ {L : Wd m} {a : Fin m × Bool}, FreeGroup.IsReduced (a :: L) →
    (∀ x y, [x, y] <:+: a :: L → x.1 = y.1) → ∀ z ∈ a :: L, z = a
  | [], a, _, _, z, hz => by simpa using hz
  | b :: L, a, hr, hb, z, hz => by
    have eab : a = b := by
      have := hb a b ⟨[], L, rfl⟩
      exact adj_eq (L₁ := []) hr this
    have ih := all_eq_of_no_break (L := L) (a := b) (FreeGroup.IsReduced.infix hr
      (List.suffix_cons a (b :: L)).isInfix)
      (fun x y hxy => hb x y (hxy.trans (List.suffix_cons a (b :: L)).isInfix))
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · rw [ih z hz, eab]

theorem flatten_rep_succ (j : ℕ) (A : Wd m) :
    (List.replicate (j + 1) A).flatten = (List.replicate j A).flatten ++ A := by
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]

theorem pow_prefix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    L ++ (List.replicate j A).flatten <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = j + d := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨[], (List.replicate d A).flatten ++ R, by simp only [List.nil_append, List.append_assoc]⟩

theorem pow_suffix (L R A : Wd m) {j t : ℕ} (h : j ≤ t) :
    (List.replicate j A).flatten ++ R <:+: L ++ (List.replicate t A).flatten ++ R := by
  obtain ⟨d, rfl⟩ : ∃ d, t = d + j := ⟨t - j, by omega⟩
  rw [List.replicate_add, List.flatten_append]
  exact ⟨L ++ (List.replicate d A).flatten, [], by simp only [List.append_nil, List.append_assoc]⟩

theorem flatten_rep_two (A : Wd m) : (List.replicate 2 A).flatten = A ++ A := by
  simp [List.replicate_succ]

theorem flatten_rep_one (A : Wd m) : (List.replicate 1 A).flatten = A := by
  simp


end Burnside253.First
