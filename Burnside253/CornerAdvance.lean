-- SPDX-License-Identifier: GPL-3.0-only
-- Ordered extension adapted from TrackStep to the contact invariant.
import Burnside253.CornerCarry
import Burnside253.TrackOutside

/-! At exponent 227, every unturned index still admits a turn, and an
arbitrary choice of its corresponding side extends to the entire list. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)

variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {W : Wd m} {U : Span}

structure Basic227 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop
    extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  reserve : Reserve n N p s A

theorem Reserve.left_guard {s : Finset ℕ} (h : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : i+1 = j) :
    21*p j + (A.s i).contact (A.s j) ≤ (A.s j).width ∨ Marked (nextRoots T hn) A.w (p j) (A.s j) 30 := by
  by_cases own : j ∈ s
  swap
  · by_cases room : 21*p j + (A.s i).contact (A.s j) ≤ (A.s j).width
    · exact .inl room
    right
    have m := h.stamp j hj own _ ord
    have eq : j-1=i := by omega
    have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
    rw [eq] at f
    have wide := h.fresh_beside hj own fresh (by omega)
    have big : ¬touch N A i ≤ 2*p j := by omega
    have ge : 30 ≤ due N A s j (p j) := by
      by_cases opposite : j+1 ∈ s <;>
        simp [due,unpaid,Discount,eq,fresh,big,opposite] <;> split <;> omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ge
    rw [hd] at m
    exact m.weaken
  left
  have lo := h.keep j hj
  rw [if_pos own] at lo
  have eq : j-1 = i := by omega
  have f := touch_left (A:=A) hj (show On N (j-1) from eq.symm ▸ hi)
  rw [eq] at f
  rw [remaining,eq,ite_eq_right fresh,f] at lo; simp only [ite_eq_left own] at lo
  omega

theorem Reserve.right_guard {s : Finset ℕ} (h : Reserve n N p s A) (ord : Ordered (nextRoots T hn) N p A) (hj : On N j) (hi : On N i)
    (fresh : i ∉ s) (near : j+1 = i) :
    21*p j + (A.s j).contact (A.s i) ≤ (A.s j).width ∨ Marked (nextRoots T hn) A.w (p j) (A.s j) 30 := by
  by_cases own : j ∈ s
  swap
  · by_cases room : 21*p j + (A.s j).contact (A.s i) ≤ (A.s j).width
    · exact .inl room
    right
    have m := h.stamp j hj own _ ord
    have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
    rw [near] at f
    have wide := h.fresh_beside hj own fresh (by omega)
    have big : ¬touch N A j ≤ 2*p j := by omega
    have ge : 30 ≤ due N A s j (p j) := by
      by_cases opposite : j-1 ∈ s <;>
        simp [due,unpaid,Discount,near,fresh,big,opposite] <;> split <;> omega
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le ge
    rw [hd] at m
    exact m.weaken
  left
  have lo := h.keep j hj
  rw [if_pos own] at lo
  have f := touch_right (A:=A) hj (show On N (j+1) from near.symm ▸ hi)
  rw [near] at f
  rw [remaining,near,ite_eq_right fresh,f] at lo; simp only [ite_eq_left own] at lo
  omega

private structure Image (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (hn : 1 ≤ n) (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (A : Config m) (W : Wd m)
    (U : Span) (j : ℕ) (K : Span) : Prop where
  bar : On N j → Bar (nextRoots T hn) W (p j) K
  off : ¬On N j → K = ⟨0,0⟩
  center : j = i → K = U
  front : On N j → j < i →
    Front (p j) (cost j i (p j)) A.w W (A.s j) K ∧ K.start < U.start
  back : On N j → i < j →
    Back (p j) (cost i j (p j)) A.w W (A.s j) K ∧ U.start < K.start
  near : On N j → j+1 = i ∨ i+1 = j →
    Neighbors T D hn (p j) (p i) (A.s j).width K.width

private theorem image_exists {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) (j : ℕ) :
    ∃ K, Image T D hn N p i A W U j K := by
  by_cases hj : On N j
  · rcases lt_trichotomy j i with lt|e|gt
    · obtain ⟨K,bar,move,ord,near⟩ :=
        Corner.passLeft (d:=cost j i (p j)) ed sel (h.bar j hj) (h.lt j i hj hi lt) (by
          by_cases adjacent : j+1 = i
          · exact .inl ⟨by simp [cost,adjacent],
              h.reserve.right_guard h.toOrdered hj hi no adjacent⟩
          · have hm : On N (i-1) := by unfold On at *; omega
            exact .inr ⟨by simp [cost,adjacent],_,_,h.bar _ hm,
              h.lt _ _ hj hm (by omega),h.lt _ _ hm hi (by omega),
              
              h.reserve.right_guard h.toOrdered hm hi no (by omega)⟩)
      exact ⟨K,fun _ => bar,fun nh => (nh hj).elim,by omega,
        fun _ _ => ⟨move,ord⟩,by omega,fun _ _ => near⟩
    · subst j
      exact ⟨U,fun _ => (ed.bars sel hn).2,fun nh => (nh hj).elim,fun _ => rfl,
        by omega,by omega,by omega⟩
    · obtain ⟨K,bar,move,ord,near⟩ :=
        Corner.passRight (d:=cost i j (p j)) ed sel (h.bar j hj) (h.lt i j hi hj gt) (by
          by_cases adjacent : i+1 = j
          · exact .inl ⟨by simp [cost,adjacent],
              h.reserve.left_guard h.toOrdered hj hi no adjacent⟩
          · have hm : On N (i+1) := by unfold On at *; omega
            exact .inr ⟨by simp [cost,adjacent],_,_,h.bar _ hm,
              h.lt _ _ hi hm (by omega),h.lt _ _ hm hj (by omega),
              h.reserve.left_guard h.toOrdered hm hi no rfl⟩)
      exact ⟨K,fun _ => bar,fun nh => (nh hj).elim,by omega,
        by omega,fun _ _ => ⟨move,ord⟩,fun _ _ => near⟩
  · have ne : j ≠ i := by rintro rfl; contradiction
    exact ⟨⟨0,0⟩,fun y => (hj y).elim,fun _ => rfl,fun e => (ne e).elim,
      fun y => (hj y).elim,fun y => (hj y).elim,fun y => (hj y).elim⟩

/-- On the right of the turn the fixed coordinates are distances from
the end. Strict order of those coordinates forces strict order of starts. -/
private theorem back_order {F : Roots (Fin m × Bool)} {V : Wd m} {I J K M : Span}
    {a b d e : ℕ} (old : Bar F V a I) (old' : Bar F V b J)
    (now : Bar F W a K) (now' : Bar F W b M) (lt : I.start < J.start)
    (left : Back a d V W I K) (right : Back b e V W J M) : K.start < M.start := by
  have s : V.length-I.stop = W.length-K.stop := Front.same left
  have t : V.length-J.stop = W.length-M.stop := Front.same right
  have := old.order old' lt
  have := old'.bound
  have ord : K.stop < M.stop := by omega
  rcases lt_trichotomy K.start M.start with l|eq|r
  · exact l
  · have := (now.inject now' eq).1
    subst M; omega
  · have := now'.order now r
    omega

private theorem image_order {f : ℕ → Span} (ord : Ordered (nextRoots T hn) N p A)
    (images : ∀ j, Image T D hn N p i A W U j (f j)) :
    Ordered (nextRoots T hn) N p ⟨W,f⟩ := by
  refine ⟨fun j => (images j).bar,?_,fun j => (images j).off⟩
  intro j l hj hl jl
  change (f j).start < (f l).start
  have prev := ord.lt j l hj hl jl
  rcases lt_trichotomy j i with low|e|high
  · obtain ⟨front,one⟩ := (images j).front hj low
    rcases lt_trichotomy l i with ll|e|lr
    · rw [← front.same,← ((images l).front hl ll).1.same]
      exact prev
    · rw [(images l).center e]
      exact one
    · exact one.trans ((images l).back hl lr).2
  · rw [(images j).center e]
    exact ((images l).back hl (by omega)).2
  · exact back_order (ord.bar j hj) (ord.bar l hl) ((images j).bar hj) ((images l).bar hl)
      prev ((images j).back hj high).1 ((images l).back hl (by omega)).1

/-- Realize a specified side of the track, carrying all remaining places. -/
theorem Basic227.raw_side {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Ordered (nextRoots T hn) N p B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  choose f images using image_exists h sel hi no ed
  have center := (images i).center rfl
  have step : Step T D hn N p i A ⟨W,f⟩ := by
    refine ⟨?_,fun j hj lt => ((images j).front hj lt).1,
      fun j hj gt => ((images j).back hj gt).1,fun j => (images j).near⟩
    change Square.Side T D (p i) A.w W (A.s i) (f i)
    rw [center]; exact ed
  have ord := image_order h.toOrdered images
  exact ⟨⟨W,f⟩,ord,step,rfl,center⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Basic227.raw {s : Finset ℕ} (h : Basic227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Ordered (nextRoots T hn) N p B ∧ Step T D hn N p i A B := by
  have room := h.reserve.turn_room h.toOrdered hi no
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (by omega)
  obtain ⟨B,hb,step,_⟩ := h.raw_side sel hi no ed
  exact ⟨B,hb,step⟩

structure Valid227 (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) (N : ℕ)
    (p : ℕ → ℕ) (s : Finset ℕ) (A : Config m) : Prop
    extends Ordered (nextRoots T hn) N p A where
  can : A.w ∈ T.Can k
  reserve : Reserve n N p s A
  future : Future T hn N p s A (edge N p)

variable {s : Finset ℕ} {B C X Y : Config m}

theorem Valid227.basic (v : Valid227 T hn N p s A) : Basic227 T hn N p s A :=
  ⟨v.toOrdered,v.can,v.reserve⟩

theorem Future.toEdge (h : Future T hn N p s A (fun _ => 0)) :
    Future T hn N p s A (edge N p) := by
  intro D sel j B hi no step ord
  have := h sel hi no step ord
  simp only [Nat.add_zero] at this
  omega

theorem Basic227.after (h : Basic227 T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (ed : Step T D hn N p i A B)
    (ord : Ordered (nextRoots T hn) N p B) (hF : Future T hn N p s A (edge N p)) :
    Basic227 T hn N p (insert i s) B :=
  ⟨ord,ed.side.can,h.reserve.after sel h.toOrdered ord hi no ed (hF sel hi no ed ord)⟩

theorem Step.exterior {D' : RankData m}
    (l : Step T D hn N p i A B) (r : Step T D' hn N p j A C)
    (r' : Step T D' hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (sel' : D'.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (lt : i < j) :
    X.w = Y.w ∧
    T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w ∧
    (B.s i).start = (Y.s i).start ∧ C.w.length-(C.s j).stop = X.w.length-(X.s j).stop := by
  have f := r.left i hi lt
  have b := l.right j hj lt
  unfold Back at b
  have fp := f.full
  have bp := b.full
  have ex := multiplier (r.side.mirror sel') (r'.side.mirror sel') b.same bp
  simp only [T.toTower.cls_invRev,inv_inv] at ex
  have ex' := congrArg Inv.inv ex
  simp only [mul_inv_rev,inv_inv] at ex'
  rw [← mul_assoc] at ex'
  have ey := multiplier l.side l'.side f.same fp
  have w := (T.toTower.cls_eq_iff le_rfl).mp (ex'.trans ey.symm)
  rw [T.ih6 k le_rfl _ r'.side.can,T.ih6 k le_rfl _ l'.side.can] at w
  exact ⟨w,ex',l.side.fixed_start10 l'.side sel f.same fp,
    (r.side.mirror sel').fixed_start10 (r'.side.mirror sel') sel' b.same bp⟩


/-- Move the tested turn to the beginning of the square. Only its
exterior coordinate is needed, so no middle-site induction occurs. -/
theorem Future.after {c : ℕ → ℕ} (h : Future T hn N p s A c)
    (v : Valid227 T hn N p s A) (sel : D.Rel = Selection.nextRel T k)
    (hi : On N i) (no : i ∉ s) (ed : Step T D hn N p i A B)
    (_ord : Ordered (nextRoots T hn) N p B) :
    Future T hn N p (insert i s) B c := by
  intro D' sel' j X hj fresh test ordX
  rw [Finset.mem_insert,not_or] at fresh
  obtain ⟨ne,nj⟩ := fresh
  obtain ⟨C,ordC,first⟩ := v.basic.raw sel' hj nj
  have bound := h sel' hj nj first ordC
  have vh := v.basic.after sel' hj nj first ordC v.future
  obtain ⟨Y,ordY,last⟩ := vh.raw sel hi (by simp [Ne.symm ne,no])
  have eq : X.s j = Y.s j := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · obtain ⟨eq,_,front,_⟩ := Step.exterior first ed last test sel' sel hj hi lt
      exact (ordY.by_start ordX eq hj ((last.left j hj lt).same.symm.trans front)).symm
    · obtain ⟨eq,_,_,back⟩ := Step.exterior ed first test last sel sel' hi hj lt
      exact ordX.by_end ordY eq hj (back.symm.trans (Front.same (last.right j hj lt)))
  rw [eq]
  have bal := (last.width_balance no hj ne).1
  omega

/-- Realize a specified turn while propagating all future tests. -/
theorem Valid227.advance_side (h : Valid227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s)
    (ed : Square.Side T D (p i) A.w W (A.s i) U) :
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B ∧ B.w = W ∧ B.s i = U := by
  obtain ⟨B,ord,t,w,u⟩ := h.basic.raw_side sel hi no ed
  have v := h.basic.after sel hi no t ord h.future
  exact ⟨B,⟨ord,v.can,v.reserve,Future.after h.future h sel hi no t ord⟩,t,w,u⟩

/-- Every available index can be turned, independently of the number
of bars, their periods, and the order of the previous turns. -/
theorem Valid227.advance {s : Finset ℕ} (h : Valid227 T hn N p s A)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (no : i ∉ s) :
    ∃ B, Valid227 T hn N p (insert i s) B ∧ Step T D hn N p i A B := by
  have room := h.reserve.turn_room h.toOrdered hi no
  obtain ⟨W,U,ed⟩ := (h.bar i hi).turn sel h.can (by omega)
  obtain ⟨B,hb,step,_⟩ := h.advance_side sel hi no ed
  exact ⟨B,hb,step⟩

end Burnside253.Paths.Track
