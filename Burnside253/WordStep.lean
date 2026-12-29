-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Paths
import Burnside253.Last
import Burnside253.InsideFinite

/-! Geometric conditions involving the new set and local word choice.
The table D.can is not used to verify any of them. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Action
variable {m n k w d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {A B : Wd m}

theorem link_of_last (hn : 128 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (e : Move T D 83 A B)
    (a : Last (nextRoots T (by omega)).family n A)
    (b : Last (nextRoots T (by omega)).family n B) : Link T D A B :=
  ⟨e,post_last T D hn sel e.1 a,post_last T D hn sel e.2.1 b⟩

theorem agreement (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (h : Data T D f) (ha : Strip T D 83 A) :
    (install h (le_trans (by decide) hn)).can A = (f A).val := by
  have can := construct h hn hs
  have e := (sound h (le_trans (by decide) hn) ha).1
  have eq := (can.ih8 A (f A).val).mp (QuotientGroup.eq.mp e.symm)
  exact eq.trans (can.ih6 _ (f A).property)

theorem bounded_strip (hw : 2*w ≤ n+83) (hA : A ∈ T.Can k)
    (hb : Bounded (setData T D).toTower (k+1) w A) : Strip T D 83 A := by
  refine ⟨hA,?_⟩
  intro a ha u hu fu
  rw [← rt_eq T D] at ha
  have b := hb a u ha fu hu
  have l := Nat.mul_le_mul_right a.length hw
  rw [Nat.mul_assoc] at l
  omega

variable (T D f)

/-- The data for a product are six words. Only membership of the
repaired product in D.Can needs to be proved. -/
structure Repairs : Prop where
  product : ∀ A B, A ∈ D.Can → B ∈ D.Can →
    let t := D.dec A B
    CanTriAt n 10 (setData T D).Rel (k+1) (k+1) t.D₁ t.D₂ t.D₃ ∧
    A = t.A' ++ t.D₁ ++ t.X ∧ B = FreeGroup.invRev t.X ++ t.D₂ ++ t.B' ∧
    FreeGroup.reduce (A ++ B) = (t.A' ++ t.D₁) ++ (t.D₂ ++ t.B') ∧
    t.A' ++ t.D₃ ++ t.B' ∈ D.Can
  pre : ∀ A P, A ∈ D.Can → P <+: A →
    ∃ X U V, CanTriAt n 10 (setData T D).Rel (k+1) (k+1) U [] V ∧
      P = X++U ∧ X++V ∈ D.Can
  splice : ∀ a : Wd m, Primitive a → CycRed a →
    (∀ j, j ≤ k+1 → (List.replicate n a).flatten ∉ (setData T D).Rel j) →
    (∀ L₁ R₁ L₂ R₂ : Wd m,
      L₁ ++ (List.replicate 10 a).flatten ++ R₁ ∈ D.Can →
      L₂ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can →
      L₁ ++ (List.replicate 10 a).flatten ++ R₂ ∈ D.Can) ∧
    (∀ L R : Wd m, L ++ (List.replicate 10 a).flatten ++ R ∈ D.Can →
      L ++ (List.replicate 11 a).flatten ++ R ∈ D.Can)

structure Setup : Prop extends Data T D f, Repairs T D

structure WordStep (w : ℕ) : Prop extends Setup T D f where
  occurs : Inside.Occurs (setData T D).toTower k w

variable {T D f}

theorem Setup.through (hn : 208 ≤ n) (hs : Selection.UpTo T k)
    (h : Setup T D f) :
    Step.Through12 T (install h.toData (le_trans (by decide) hn)) := by
  let E := install h.toData (le_trans (by decide) hn)
  have can : Step.Canonical T E := construct h.toData hn hs
  let Z := (setData T D).toTower
  have fixed {X Y : Wd m} (hy : Y ∈ D.Can)
      (e : Z.cls (k+1) X = Z.cls (k+1) Y) : E.can X = Y :=
    ((can.ih8 X Y).mp (QuotientGroup.eq.mp e)).trans (can.ih6 Y hy)
  refine ⟨can,?_,?_,?_⟩
  · intro A B ha hb
    obtain ⟨tri,ea,eb,red,out⟩ := h.product A B ha hb
    refine ⟨tri,ea,eb,red,fixed out ?_⟩
    have eq := Z.triAt_cls tri
    change Z.cls (k+1) (A++B) = Z.cls (k+1) ((D.dec A B).A'++(D.dec A B).D₃++(D.dec A B).B')
    generalize D.dec A B = t at ea eb eq ⊢
    rw [ea,eb]
    simp only [Z.cls_append,Z.cls_invRev,← eq]
    group
  · intro a _ _ _ _ ha hc fresh u v
    obtain ⟨cross,extend⟩ := h.splice a ha hc fresh
    exact splice10 D.Can a cross extend u v
  · intro A P ha hp
    obtain ⟨X,U,V,tri,e,hv⟩ := h.pre _ _ ha hp
    refine ⟨X,U,V,tri,e,fixed hv ?_⟩
    have eq := Z.triAt_cls tri
    rw [Z.cls_nil,mul_one] at eq
    rw [e,Z.cls_append,Z.cls_append,eq]

theorem WordStep.input (hn : 208 ≤ n) (p : Step.Parameters n w d) (hs : Selection.UpTo T k)
    (h : WordStep T D f w) :
    Inside.Input T (install h.toData (le_trans (by decide) p.lower)) w := by
  let E := install h.toData (le_trans (by decide) p.lower)
  have through : Step.Through12 T E := h.toSetup.through hn hs
  refine ⟨through,(Inside.iff_period p T E through).mpr
    ((Inside.occurrence_iff_period p T E through).mp ?_)⟩
  intro a L U ha ne hyp
  rw [setData_can_of_le T E le_rfl] at hyp
  apply h.occurs a L U ha ne
  rw [setData_can_of_le T D le_rfl]
  exact hyp

def Words (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), WordStep T D f w

theorem from_words (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Words n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply Inside.odd_family (by omega) ho
  intro j T hs
  obtain ⟨D,f,step⟩ := h j T hs
  have p : Step.Parameters n ((n+83)/2) ((n-83)/2) := by constructor <;> omega
  exact ⟨_,step.input hn p hs⟩

theorem words253 (h : Words 253 168) : Infinite (Burnside 2 253) :=
  from_words (by decide) (by decide) h

theorem words235 (h : Words 235 159) : Infinite (Burnside 2 235) :=
  from_words (by decide) (by decide) h

theorem words233 (h : Words 233 158) : Infinite (Burnside 2 233) :=
  from_words (by decide) (by decide) h

theorem words231 (h : Words 231 157) : Infinite (Burnside 2 231) :=
  from_words (by decide) (by decide) h

end Burnside253.Paths
