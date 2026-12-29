-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubClauses
import Burnside253.PairUnique

/-! Splicing and extension reduce to the minimal unlisted tenth powers.
A return in any one word suffices for all extensions of a fixed period. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c LocalGeometry Action
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {S : Set (Wd m)} {a b L R P Q X : Wd m}

def MinimalTen (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∀ b, NewFree T b → ten b <:+: ten a → b = a

/-- Properly nested primitive tenth powers have very different periods.
Two periods of the outer line in any phase contain a copy of the inner one. -/
theorem nested_ten (ha : Primitive a) (hb : Primitive b)
    (sub : ten b <:+: ten a) (ne : b ≠ a) :
    9*b.length < a.length ∧ ten b <:+: (List.replicate 3 a).flatten := by
  have short : 9*b.length < a.length := by
    by_contra! bad
    obtain ⟨r,j,eq⟩ := fw_power hb (List.length_pos_iff.mp ha.length_pos)
      (show FracPower b (ten b) from ⟨10,List.infix_refl _⟩)
      (show ten b <:+: (List.replicate 10 a).flatten from sub)
      (by rw [ten,length_flatten_replicate];omega)
    have one := ha _ _ eq
    rw [one,S41.pow_one] at eq
    have len := congrArg List.length eq
    rw [List.length_rotate] at len
    have eq10 : ten b = ten a := by
      obtain ⟨F,G,e⟩ := sub
      have l := congrArg List.length e
      simp only [ten,List.length_append,length_flatten_replicate] at l
      rw [List.eq_nil_of_length_eq_zero (show F.length=0 by omega),
          List.eq_nil_of_length_eq_zero (show G.length=0 by omega),
          List.nil_append,List.append_nil] at e
      exact e
    exact ne (TowerGlue.flatten_replicate_inj (by decide : 1≤10) eq10)
  obtain ⟨r,j,pre⟩ := S44b.frac_prefix_rot ha.length_pos
    (show FracPower a (ten b) from ⟨10,sub⟩)
  have two : ten b <+: (List.replicate 2 (a.rotate r)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [ten,length_flatten_replicate,length_flatten_replicate,List.length_rotate];omega)
  exact ⟨short,two.isInfix.trans (rotation_infix a r 2)⟩

theorem NewFree.minimal_sub {a : Wd m} (ha : NewFree T a) :
    ∃ b, NewFree T b ∧ MinimalTen T b ∧ ten b <:+: ten a := by
  by_cases h : MinimalTen T a
  · exact ⟨a,ha,h,List.infix_refl _⟩
  unfold MinimalTen at h
  push Not at h
  obtain ⟨b,hb,sub,ne⟩ := h
  have smaller := (nested_ten ha.1 hb.1 sub ne).1
  obtain ⟨c,hc,mc,occ⟩ := minimal_sub hb
  exact ⟨c,hc,mc,occ.trans sub⟩
termination_by a.length
decreasing_by omega

theorem extended_gate (g : Pair.Gate S b) (sub : b <:+: a) : Pair.Gate S a := by
  obtain ⟨F,G,rfl⟩ := sub
  exact g.extend F G

/-- Two copies of the same gate one period apart already give all extensions. -/
theorem extend_of_sub (g : Pair.Gate S b) (sub : b <:+: (List.replicate 9 a).flatten)
    (h : joinAt a 10 L R ∈ S) : joinAt a 11 L R ∈ S := by
  have gate := extended_gate g sub
  have e : (List.replicate 10 a).flatten = a ++ (List.replicate 9 a).flatten := by
    rw [List.replicate_succ,List.flatten_cons]
  have f : (List.replicate 10 a).flatten = (List.replicate 9 a).flatten ++ a :=
    Sec72.flatten_replicate_succ _ _
  have z : (List.replicate 11 a).flatten = (List.replicate 10 a).flatten ++ a :=
    Sec72.flatten_replicate_succ _ _
  have l : (L++a)++(List.replicate 9 a).flatten++R ∈ S := by
    simpa only [joinAt,e,List.append_assoc] using h
  have r : L++(List.replicate 9 a).flatten++(a++R) ∈ S := by
    simpa only [joinAt,f,List.append_assoc] using h
  simpa only [joinAt,z,e,List.append_assoc] using gate _ _ _ _ l r

theorem extend_of_seed (g : Pair.Gate S (ten a)) (h : joinAt a 10 L R ∈ S)
    (seed : ∃ X ∈ S, (List.replicate 11 a).flatten <:+: X) : joinAt a 11 L R ∈ S := by
  obtain ⟨X,hx,F,G,rfl⟩ := seed
  have loop : Pair.Loop S (ten a) a := by
    refine ⟨F,a++G,G,?_,?_⟩
    · rw [Sec72.flatten_replicate_succ] at hx
      simpa only [ten,List.append_assoc] using hx
    · have eq : ten a ++ a = a ++ ten a := by
        rw [ten,← Sec72.flatten_replicate_succ,List.replicate_succ,List.flatten_cons]
      simp only [List.append_assoc]
      rw [← List.append_assoc (ten a),eq,List.append_assoc]
  have z : (List.replicate 11 a).flatten = a ++ ten a := by
    rw [List.replicate_succ,List.flatten_cons,ten]
  simpa only [joinAt,z,S41.pow_one,List.append_assoc] using
    (g.iterate loop (L:=L) (U:=R) (P:=L) (Q:=R) h h 1)

