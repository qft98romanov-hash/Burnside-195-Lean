-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerInitial

/-! Commuting transpositions with the sharp reserve. Only the two sites being
turned need the original estimate of 52 periods. All intervening sites have
at least ten periods left after charging the other turns. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {X Y : Config m}

theorem Valid227.leftRoom (h : Valid227 T hn N p s A) (hi : On N i)
    (own : i ∉ s) (no : j ∉ s) (_lt : i < j) : 6*p i + cost i j (p i) ≤ (A.s i).width := by
  unfold cost
  split
  · next eq => have := h.reserve.fresh_beside hi own no (.inl eq); omega
  · have := (h.bar i hi).1;omega

theorem Valid227.rightRoom (h : Valid227 T hn N p s A) (hj : On N j)
    (own : j ∉ s) (no : i ∉ s) (_lt : i < j) : 6*p j + cost i j (p j) ≤ (A.s j).width := by
  unfold cost
  split
  · next eq => have := h.reserve.fresh_beside hj own no (.inr eq); omega
  · have := (h.bar j hj).1;omega

theorem Step.outside227 (ha : Valid227 T hn N p s A)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) :
    X.w = Y.w ∧
    T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w ∧
    (B.s i).start = (Y.s i).start ∧ C.w.length-(C.s j).stop = X.w.length-(X.s j).stop := by
  have f := r.left i hi lt
  have b := l.right j hj lt
  unfold Back at b
  have fp := f.take11 (ha.leftRoom hi ni nj lt)
  have bp := b.take11 (ha.rightRoom hj nj ni lt)
  have ex := multiplier (r.side.mirror sel) (r'.side.mirror sel) b.same bp
  simp only [T.toTower.cls_invRev,inv_inv] at ex
  have ex' := congrArg Inv.inv ex
  simp only [mul_inv_rev,inv_inv] at ex'
  rw [← mul_assoc] at ex'
  have ey := multiplier l.side l'.side f.same fp
  have w := (T.toTower.cls_eq_iff le_rfl).mp (ex'.trans ey.symm)
  rw [T.ih6 k le_rfl _ r'.side.can,T.ih6 k le_rfl _ l'.side.can] at w
  exact ⟨w,ex',l.side.fixed_start10 l'.side sel f.same fp,
    (r.side.mirror sel).fixed_start10 (r'.side.mirror sel) sel b.same bp⟩

theorem Step.join227 (ha : Valid227 T hn N p s A)
    (hx : Ordered (nextRoots T hn) N p X) (hy : Ordered (nextRoots T hn) N p Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j)
    (middle : ∀ t, On N t → i < t → t < j →
      T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w →
      T.toTower.cls k Y.w = T.toTower.cls k X.w → X.s t = Y.s t) : X = Y := by
  obtain ⟨eq,mul,fl,fr⟩ := Step.outside227 ha l r r' l' sel hi hj ni nj lt
  apply hx.ext hy eq
  intro t ht
  rcases lt_trichotomy t i with low|e|gt
  · apply hx.by_start hy eq ht
    rw [← (r'.left t ht (by omega)).same,← (l'.left t ht low).same,
      ← (l.left t ht low).same,← (r.left t ht (by omega)).same]
  · subst t
    exact hx.by_start hy eq ht ((r'.left i hi lt).same.symm.trans fl)
  rcases lt_trichotomy t j with low|e|high
  · exact middle t ht gt low mul (by rw [eq])
  · subst t
    exact hx.by_end hy eq ht (fr.symm.trans (Front.same (l'.right j hj lt)))
  · apply hx.by_end hy eq ht
    exact (Front.same (r'.right t ht high)).symm.trans
      ((Front.same (l.right t ht gt)).symm.trans
        ((Front.same (r.right t ht high)).trans (Front.same (l'.right t ht gt))))


namespace Bridge
variable {q t : ℕ}
theorem room227 {s : Finset ℕ} {w : ℕ}
    (low : 47*q ≤ w + debt s t q) (ni : i ∉ s) (nj : j ∉ s) :
    cost i t q + cost t j q + 5*q ≤ w := by
  have left : cost i t q + (if t-1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [show t-1=i by omega,ite_eq_right ni];omega
    · split <;> omega
  have right : cost t j q + (if t+1 ∈ s then 21*q else 0) ≤ 21*q := by
    unfold cost
    split
    · next h => rw [h,ite_eq_right nj];omega
    · split <;> omega
  unfold debt at low
  omega
end Bridge


section
variable {t : ℕ}
theorem bridge_of_class227 {s : Finset ℕ}
    (ha : Valid227 T hn N p s A) (hb : Valid227 T hn N p (insert i s) B)
    (hc : Valid227 T hn N p (insert j s) C)
    (hx : Valid227 T hn N p (insert j (insert i s)) X)
    (hy : Valid227 T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (_hi : On N i) (_hj : On N j) (ni : i ∉ s) (nj : j ∉ s)
    (hr : On N t) (it : i < t) (tj : t < j)
    (ex : T.toTower.cls k X.w = T.toTower.cls k B.w *
      (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w)
    (ey : T.toTower.cls k Y.w = T.toTower.cls k X.w) :
    X.w = Y.w ∧ X.s t = Y.s t ∧
      (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width := by
  have same := Bridge.can_eq hy.can hx.can ey
  have low := ha.reserve.low t hr
  have onL : On N (t-1) := by unfold On at *;omega
  have onR : On N (t+1) := by unfold On at *;omega
  simp only [edgeCredit,ite_eq_left onL,ite_eq_left onR,Nat.add_zero,ite_self] at low
  have lc : 47*p t ≤ (A.s t).width + debt s t (p t) := by split at low <;> omega
  have large := Bridge.room227 lc ni nj
  have back := l.right t hr it
  have front := r.left t hr tj
  have bounds := Bridge.actual_room ha.reserve ha.toOrdered hb.toOrdered hc.toOrdered sel l r
    _hi _hj ni nj hr it tj
  have len := Bridge.length (ha.bar t hr) (hb.bar t hr) (hc.bar t hr) back front bounds hb.can hc.can hx.can ex
  have out := hy.bar t hr
  have back' := l'.right t hr it
  rw [same] at out back'
  exact ⟨same.symm,Bridge.mark (ha.bar t hr) (hb.bar t hr) (hc.bar t hr)
    (hx.bar t hr) out back front (r'.left t hr tj) back' (by omega) len⟩

end

variable {O : Config m}
theorem interchange227 (ha : Valid227 T hn N p s A)
    (hb : Valid227 T hn N p (insert i s) B) (hc : Valid227 T hn N p (insert j s) C)
    (hx : Valid227 T hn N p (insert j (insert i s)) X)
    (hy : Valid227 T hn N p (insert i (insert j s)) Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) : X = Y := by
  refine Step.join227 ha hx.toOrdered hy.toOrdered l r r' l' sel hi hj ni nj lt ?_
  intro t ht it tj ex ey
  exact (bridge_of_class227 ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex ey).2.1

structure Rules227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) : Prop where
  selected : D.Rel = Selection.nextRel T k
  advance : ∀ {s A i}, Valid227 T hn N p s A → On N i → i ∉ s →
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B
  commute : ∀ {s A B C X Y i j}, Valid227 T hn N p s A →
    Valid227 T hn N p (insert i s) B → Valid227 T hn N p (insert j s) C →
    Valid227 T hn N p (insert j (insert i s)) X → Valid227 T hn N p (insert i (insert j s)) Y →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C Y →
    On N i → On N j → i ∉ s → j ∉ s → i ≠ j → X = Y
  cross : ∀ {s A B C X i j t}, Valid227 T hn N p s A →
    Valid227 T hn N p (insert i s) B → Valid227 T hn N p (insert j s) C →
    Valid227 T hn N p (insert j (insert i s)) X →
    Step T D hn N p i A B → Step T D hn N p j A C →
    Step T D hn N p j B X → Step T D hn N p i C X →
    On N i → On N j → i ∉ s → j ∉ s → On N t → i < t → t < j →
    (X.s t).width + (A.s t).width = (B.s t).width + (C.s t).width

inductive Reach227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Finset ℕ → Config m → Prop
  | base (h : Valid227 T hn N p ∅ O) : Reach227 T D hn N p O ∅ O
  | turn {s : Finset ℕ} {A B : Config m} {i : ℕ} (past : Reach227 T D hn N p O s A) (hi : On N i) (fresh : i ∉ s)
      (valid : Valid227 T hn N p (insert i s) B) (move : Step T D hn N p i A B) :
      Reach227 T D hn N p O (insert i s) B

theorem Reach227.valid (h : Reach227 T D hn N p O s A) : Valid227 T hn N p s A := by
  cases h with
  | base g => exact g
  | turn _ _ _ g _ => exact g

theorem Reach227.on (h : Reach227 T D hn N p O s A) : ∀ i ∈ s, On N i := by
  induction h with
  | base g => simp
  | turn _ hi _ _ _ ih =>
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|x
    · exact hi
    · exact ih _ x

/-- Any one of the performed turns can be moved to the end. -/
theorem Reach227.pop (h : Reach227 T D hn N p O s A) (rules : Rules227 T D hn N p)
    (mem : i ∈ s) :
    ∃ B, Reach227 T D hn N p O (s.erase i) B ∧ Step T D hn N p i B A := by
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

theorem Reach227.unique (h : Reach227 T D hn N p O s A) (rules : Rules227 T D hn N p)
    (g : Reach227 T D hn N p O s B) : A = B := by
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

theorem Rules227.reach (h : Rules227 T D hn N p) (base : Valid227 T hn N p ∅ O)
    (ok : ∀ i ∈ s, On N i) : ∃ A, Reach227 T D hn N p O s A := by
  induction s using Finset.induction_on with
  | empty => exact ⟨_,.base base⟩
  | @insert a s fresh ih =>
    have ha := ok _ (Finset.mem_insert_self _ _)
    obtain ⟨A,past⟩ := ih (fun i hi => ok i (Finset.mem_insert_of_mem hi))
    obtain ⟨B,vb,e⟩ := h.advance past.valid ha fresh
    exact ⟨_,.turn past ha fresh vb e⟩

theorem rules227 (sel : D.Rel = Selection.nextRel T k) : Rules227 T D hn N p := by
  refine ⟨sel,fun h hi ni => h.advance sel hi ni,?_,?_⟩
  · intro s A B C X Y i j ha hb hc hx hy l r r' l' hi hj ni nj ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact interchange227 ha hb hc hx hy l r r' l' sel hi hj ni nj lt
    · exact (interchange227 ha hc hb hy hx r l l' r' sel hj hi nj ni gt).symm
  · intro s A B C X i j t ha hb hc hx l r r' l' hi hj ni nj ht it tj
    have hy : Valid227 T hn N p (insert i (insert j s)) X := by
      rw [Finset.insert_comm];exact hx
    have ex := (Step.outside227 ha l r r' l' sel hi hj ni nj (it.trans tj)).2.1
    exact (bridge_of_class227 ha hb hc hx hy l r r' l' sel hi hj ni nj ht it tj ex rfl).2.2

end Burnside253.Paths.Track
