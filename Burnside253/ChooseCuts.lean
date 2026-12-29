-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ChooseGate

/-! In the product and prefix tests it suffices to track the first or last
letter of each minimal unresolved tenth power. The two retained pieces
can be chosen greedily, with the left piece chosen first. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {C U V A B P M Q F G X : Wd m}

theorem free_iff_minimal (hn : 1 ≤ n) (red : FreeGroup.IsReduced M) :
    FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M ↔
    ∀ a, NewFree T a → MinimalTen T a → ¬ten a <:+: M := by
  refine ⟨fun h a ha _ => h.2 a ha.1 (fun j _ hj => ha.2.2 j hj),fun h => ⟨red,?_⟩⟩
  intro a pa fresh sub
  have ha : NewFree T a :=
    ⟨pa,red.infix ((Selection.square a).trans sub),
      Selection.fresh_of_positive (T:=setData T (Step.withRoots T)) hn pa fresh⟩
  obtain ⟨b,hb,mb,occ⟩ := ha.minimal_sub
  exact h b hb mb (occ.trans sub)

def ReachesLeft (C U F : Wd m) : Prop :=
  ∃ P : Wd m, P <+: C ∧ P <+: U ∧ F.length < P.length

def ReachesRight (C V G : Wd m) : Prop :=
  ∃ Q : Wd m, Q <:+ C ∧ Q <:+ V ∧ G.length < Q.length

def Inherited (T : TowerFull m n 10 0 (k : ℕ∞)) (U V C : Wd m) : Prop :=
  ∀ a, NewFree T a → MinimalTen T a → ∀ F G, C = F++ten a++G →
    ReachesLeft C U F ∨ ReachesRight C V G

private theorem middle_infix (eq : P++M++Q = F++X++G)
    (lp : P.length ≤ F.length) (lq : Q.length ≤ G.length) : X <:+: M := by
  have l : P <+: F++X++G := ⟨M++Q,by rw [← List.append_assoc];exact eq⟩
  have r : Q <:+ F++X++G := ⟨P++M,eq⟩
  obtain ⟨J,rfl⟩ := List.prefix_of_prefix_length_le l
    (show F <+: F++X++G from ⟨X++G,by simp⟩) lp
  obtain ⟨K,rfl⟩ := List.suffix_of_suffix_length_le r (List.suffix_append _ _) lq
  refine ⟨J,K,?_⟩
  apply List.append_cancel_right (bs:=Q)
  apply List.append_cancel_left (as:=P)
  simpa only [List.append_assoc] using eq.symm

theorem inherit_of_cut (e : C=P++M++Q) (p : P <+: U) (q : Q <:+ V)
    (f : FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M) :
    Inherited T U V C := by
  subst C
  intro a ha _ F G eq
  by_cases lp : P.length ≤ F.length
  · by_cases lq : Q.length ≤ G.length
    · exact False.elim (f.2 a ha.1 (fun i _ j => ha.2.2 i j) (middle_infix eq lp lq))
    · exact .inr ⟨Q,List.suffix_append _ _,q,by omega⟩
  · exact .inl ⟨P,⟨M++Q,by simp⟩,p,by omega⟩

private theorem longest (prop : Wd m → Prop) (ok : prop []) (bd : ℕ)
    (bound : ∀ X, prop X → X.length ≤ bd) :
    ∃ Y, prop Y ∧ ∀ X, prop X → X.length ≤ Y.length := by
  classical
  let good := fun i : ℕ => ∃ X, prop X ∧ X.length = i
  let t := Nat.findGreatest good bd
  have exists_max : good t := by
    by_cases zero : t = 0
    · exact ⟨[],ok,zero.symm⟩
    · exact Nat.findGreatest_of_ne_zero (P:=good) (n:=bd) rfl zero
  obtain ⟨Y,hy,e⟩ := exists_max
  refine ⟨Y,hy,fun X hx => ?_⟩
  rw [e]
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=good) bad (bound X hx) ⟨X,hx,rfl⟩

theorem Inherited.cut (h : Inherited T U V C) (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    ∃ P M Q, C=P++M++Q ∧ P <+: U ∧ Q <:+ V ∧
      FreeMod n (setData T (Step.withRoots T)).Rel 10 (k+1) M := by
  obtain ⟨P,⟨⟨Y,rfl⟩,pu⟩,maxP⟩ := longest (fun P => P <+: C ∧ P <+: U)
    (by simp) C.length (fun _ e => e.1.length_le)
  obtain ⟨Q,⟨⟨M,rfl⟩,qv⟩,maxQ⟩ := longest (fun Q => Q <:+ Y ∧ Q <:+ V)
    (by simp) Y.length (fun _ e => e.1.length_le)
  refine ⟨P,M,Q,(List.append_assoc _ _ _).symm,pu,qv,
    (free_iff_minimal hn (red.infix (by rw [← List.append_assoc]; exact List.infix_append _ _ _))).mpr ?_⟩
  rintro a ha ma ⟨J,K,rfl⟩
  rcases h a ha ma (P++J) (K++Q) (by simp only [List.append_assoc]) with
    ⟨D,p,d,lt⟩|⟨D,q,d,lt⟩
  · have := maxP D ⟨p,d⟩
    rw [List.length_append] at lt
    omega
  · let Y := J++ten a++K++Q
    have s : Y <:+ P++Y := List.suffix_append _ _
    have len : (K++Q).length < Y.length := by
      have pos := ha.1.length_pos
      simp only [Y,List.length_append,ten,length_flatten_replicate]
      omega
    rw [List.length_append] at lt len
    rcases le_total D.length Y.length with l|l
    · have := maxQ D ⟨List.suffix_of_suffix_length_le q s l,d⟩
      omega
    · have := maxQ Y ⟨List.suffix_refl _,(List.suffix_of_suffix_length_le s q l).trans d⟩
      omega

theorem product_iff_inherited (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    ProductCut T A B C ↔ Inherited T ((T.dec k A B).A'++(T.dec k A B).D₁)
      ((T.dec k A B).D₂++(T.dec k A B).B') C := by
  refine ⟨?_,fun h => h.cut hn red⟩
  rintro ⟨P,M,Q,e,p,q,f⟩
  exact inherit_of_cut e p q f

theorem prefix_iff_inherited (hn : 1 ≤ n) (red : FreeGroup.IsReduced C) :
    PrefixCut T P C ↔ Inherited T P [] C := by
  constructor
  · rintro ⟨X,V,rfl,x,f⟩
    exact inherit_of_cut (List.append_nil _).symm x (List.suffix_refl _) f
  · intro h
    obtain ⟨X,V,Q,e,x,q,f⟩ := h.cut hn red
    have eq : Q = [] := by simpa using q
    rw [eq,List.append_nil] at e
    exact ⟨X,V,e,x,f⟩

end Burnside253.Paths.Hub
