-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackOutside

/-! Reachability by a set of distinct one-time turns. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s t : Finset ℕ} {O X Y : Config m}

structure Rules (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) : Prop where
  selected : D.Rel = Selection.nextRel T k
  advance : ∀ {s A i}, Valid T hn N p s A → On N i → i ∉ s →
    ∃ B, Valid T hn N p (insert i s) B ∧ Step T D hn N p i A B
  commute : ∀ {s A B C X Y i j}, Valid T hn N p s A →
    Valid T hn N p (insert i s) B → Valid T hn N p (insert j s) C →
    Valid T hn N p (insert j (insert i s)) X → Valid T hn N p (insert i (insert j s)) Y →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C Y →
    On N i → On N j → i ∉ s → j ∉ s → i ≠ j → X = Y
  cross : ∀ {s A B C X i j t}, Valid T hn N p s A →
    Valid T hn N p (insert i s) B → Valid T hn N p (insert j s) C →
    Valid T hn N p (insert j (insert i s)) X →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C X →
    On N i → On N j → i ∉ s → j ∉ s → On N t → i < t → t < j →
    (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width

inductive Reach (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Finset ℕ → Config m → Prop
  | base (h : Valid T hn N p ∅ O) : Reach T D hn N p O ∅ O
  | turn {s : Finset ℕ} {A B : Config m} {i : ℕ} (past : Reach T D hn N p O s A) (hi : On N i) (fresh : i ∉ s)
      (valid : Valid T hn N p (insert i s) B) (move : Step T D hn N p i A B) :
      Reach T D hn N p O (insert i s) B

theorem Reach.valid (h : Reach T D hn N p O s A) : Valid T hn N p s A := by
  cases h with
  | base g => exact g
  | turn _ _ _ g _ => exact g

theorem Reach.on (h : Reach T D hn N p O s A) : ∀ i ∈ s, On N i := by
  induction h with
  | base g => simp
  | turn _ hi _ _ _ ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|x
    · exact hi
    · exact ih _ x

/-- Any one of the performed turns can be moved to the end. -/
theorem Reach.pop (h : Reach T D hn N p O s A) (rules : Rules T D hn N p)
    (mem : i ∈ s) :
    ∃ B, Reach T D hn N p O (s.erase i) B ∧ Step T D hn N p i B A := by
  induction h with
  | base _ => simp at mem
  | @turn s A B j past hj nj vb step ih =>
    by_cases same : i = j
    · subst i;rw [Finset.erase_insert nj];exact ⟨_,past,step⟩
    have hi := (Finset.mem_insert.mp mem).resolve_left same
    obtain ⟨Z,pz,m⟩ := ih hi
    have ni : i ∉ s.erase i := Finset.notMem_erase _ _
    have nj' : j ∉ s.erase i := fun bad => nj (Finset.mem_of_mem_erase bad)
    obtain ⟨C,vc,c⟩ := rules.advance pz.valid hj nj'
    obtain ⟨Y,vy,y⟩ := rules.advance vc (past.on _ hi) (by simp [same])
    have e := rules.commute pz.valid (by rw [Finset.insert_erase hi];exact past.valid)
      vc (by rw [Finset.insert_erase hi];exact vb) vy m c step y (past.on _ hi) hj ni nj' same
    subst Y
    have sets : (insert j s).erase i = insert j (s.erase i) := by
      ext a;simp;grind
    rw [sets]
    exact ⟨_,.turn pz hj nj' vc c,y⟩

theorem Reach.unique (h : Reach T D hn N p O s A) (rules : Rules T D hn N p)
    (g : Reach T D hn N p O s B) : A = B := by
  induction h generalizing B with
  | base _ =>
    generalize es : (∅ : Finset ℕ) = w at g
    cases g with
    | base _ => rfl
    | @turn s A B j _ _ _ _ _ =>
      have : j ∈ (∅ : Finset ℕ) := es.symm ▸ Finset.mem_insert_self j s
      simp at this
  | @turn s A Z i past hi ni vz st ih =>
    obtain ⟨C,pc,e⟩ := g.pop rules (Finset.mem_insert_self i s)
    rw [Finset.erase_insert ni] at pc
    have eq := ih pc
    subst C
    exact st.unique e rules.selected vz.toOrdered g.valid.toOrdered

theorem Rules.reach (h : Rules T D hn N p) (base : Valid T hn N p ∅ O)
    (ok : ∀ i ∈ s, On N i) : ∃ A, Reach T D hn N p O s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.base base⟩
  | @insert a s fresh ih =>
    have ha := ok _ (Finset.mem_insert_self _ _)
    obtain ⟨A,past⟩ := ih (fun i hi => ok i (Finset.mem_insert_of_mem hi))
    obtain ⟨B,vb,e⟩ := h.advance past.valid ha fresh
    exact ⟨_,.turn past ha fresh vb e⟩

end Burnside253.Paths.Track
