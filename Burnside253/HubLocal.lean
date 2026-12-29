-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Three
import Burnside253.PrefixCut
import Burnside253.SpliceFit


/-! Exact local tests for IH10–12.  The representatives and their
normalization map are fixed throughout.  Only the decomposition of
a product is chosen after the tests. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {A B P a L₁ R₁ L₂ R₂ : Wd m}

/-- The two retained ends of a splice, with three periods on each. -/
def EndsFit (D : RankData m) (n : ℕ) (a L R : Wd m) : Prop :=
  Fits (roots D n) (n-44) (L ++ (List.replicate 3 a).flatten) ∧
  Fits (roots D n) (n-44) ((List.replicate 3 a).flatten ++ R)

/-- Each test omits the cases already supplied by the old rank or by
the mandatory small representatives. -/
structure Local (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop where
  middle : ∀ A B, A ∈ D.Can → B ∈ D.Can → T.can k (A++B) ∉ D.Can → Middle T D A B
  tail : ∀ A P, A ∈ D.Can → P <+: A → T.can k P ∉ D.Can → TailFree T D P
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      ¬ EndsFit D n a L₁ R₂ →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      ¬ EndsFit D n a L R →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)

/-- Any valid decomposition supplies the middle test, including the
bounds for every possible overlap in the free cancellation. -/
theorem Middle.of_holds {d : Dec10 m}
    (h : d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B) : Middle T D A B := by
  have max := (maximal_cancel h).2.2
  obtain ⟨tri,ea,eb,_,eq⟩ := h
  refine ⟨d.A',d.D₃,d.B',eq,⟨_,by rw [ea,List.append_assoc]⟩,
    ⟨_,eb.symm⟩,tri.2.2.1,?_⟩
  intro F l r
  have := max F l r
  rw [ea,eb]
  simp only [List.length_append,FreeGroup.invRev_length]
  omega

/-- Necessity is independent of the small-word requirement. -/
theorem Local.of_through_dec {dec : Wd m → Wd m → Dec10 m}
    (h : Step.Through12 T {D with dec := dec}) : Local T D := by
  constructor
  · intro A B ha hb _
    exact Middle.of_holds (d:=dec A B) (h.ih10 A B ha hb)
  · intro A P ha sub _
    obtain ⟨X,U,V,t,e,z⟩ := h.ih12 A P ha sub
    exact ⟨X,V,⟨U,e.symm⟩,z,t.2.2.1⟩
  · intro a pa cy fresh
    constructor
    · intro L₁ R₁ L₂ R₂ u v _
      exact h.ih11 _ _ _ _ _ pa cy fresh u v 10 le_rfl
    · intro L R u _
      exact h.ih11 _ _ _ _ _ pa cy fresh u u 11 (by decide)

theorem Local.of_through (h : Step.Through12 T D) : Local T D :=
  of_through_dec (dec:=D.dec) h

namespace Basic
variable (c : Basic T D)
include c

theorem with_dec (dec : Wd m → Wd m → Dec10 m) : Basic T {D with dec := dec} :=
  ⟨⟨c.selected,c.can_ext,c.ih1,c.ih2,c.ih4,c.ih6,c.ih7,c.ih8,c.ih9⟩,c.small⟩

theorem local_middle (h : Local T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    Middle T D A B := by
  by_cases old : T.can k (A++B) ∈ D.Can
  · exact Middle.of_holds (c.product_old ha hb old)
  · exact h.middle _ _ ha hb old

theorem local_product (h : Local T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B :=
  c.three (fun _ _ => c.local_middle h) ha hb

theorem local_prefix (h : Local T D) (ha : A ∈ D.Can) (sub : P <+: A) :
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ D.can P = X++V :=
  c.prefix_cut_if (fun _ _ => c.local_product h) ha sub (h.tail A P ha sub)

/-- The argument of `splice_ends` needs only positivity of the exponent,
which is forced by freshness at rank zero. -/
private theorem splice_fitting (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can)
    (fit : EndsFit D n a L₁ R₂) (N : ℕ) (hN : 10 ≤ N) :
    L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  have pos : 1 ≤ n := by
    by_contra! neg
    have f := fresh 0 (Nat.zero_le _)
    rw [setData_rel_of_le T D (Nat.zero_le _),T.ih3_zero,show n = 0 by omega] at f
    simp at f
  exact c.small _ (splice_fit_ends pos c.selected pa cy fresh (c.ih2 left) (c.ih2 right)
    fit.1 fit.2 N hN)

theorem local_splice (h : Local T D) (pa : Primitive a) (cy : CycRed a)
    (fresh : ∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j)
    (left : L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can)
    (right : L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) :
    ∀ N, 10 ≤ N → L₁ ++ (List.replicate N a).flatten ++ R₂ ∈ D.Can := by
  obtain ⟨cross,extend⟩ := h.splice a pa cy fresh
  refine splice10 D.Can a ?_ ?_ left right
  · intro L R P Q u v
    by_cases fit : EndsFit D n a L Q
    · exact c.splice_fitting pa cy fresh u v fit 10 le_rfl
    · exact cross _ _ _ _ u v fit
  · intro L R u
    by_cases fit : EndsFit D n a L R
    · exact c.splice_fitting pa cy fresh u u fit 11 (by decide)
    · exact extend _ _ u fit

/-- Only the decomposition field is replaced. On noncanonical
arguments even that field is left unchanged. -/
theorem local_through (h : Local T D) : ∃ dec, Step.Through12 T {D with dec := dec} := by
  classical
  let dec := fun A B => if m : A ∈ D.Can ∧ B ∈ D.Can then
    (c.local_product h m.1 m.2).choose else D.dec A B
  refine ⟨dec,(c.with_dec dec).toCanonical,?_,?_,?_⟩
  · intro A B ha hb
    change (dec A B).Holds n 10 0 (setData T D).Rel D.can (k+1) A B
    unfold dec
    rw [dite_eq_left (show A ∈ D.Can ∧ B ∈ D.Can from ⟨ha,hb⟩)]
    exact (c.local_product h ha hb).choose_spec
  · intro a L₁ R₁ L₂ R₂ pa cy fresh left right
    exact c.local_splice h pa cy fresh left right
  · intro A P ha sub
    exact c.local_prefix h ha sub

end Basic
end Burnside253.Paths.Hub
