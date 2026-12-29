-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerReserve

/-! Admissible sublists of the complete 47-period list. Each omission
has an overlapping marker on at least one side. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Label span Span)
variable {m n N i j : ℕ} {F : Roots (Fin m × Bool)} {W : Wd m}
    {p : ℕ → ℕ} {O : Config m}

namespace Anchors
variable (F : Roots (Fin m × Bool)) (W : Wd m) (u : Label m)
def HighLeft : Prop :=
  ∃ v ∈ Marks.all F.family W, v.start < u.start ∧ 2*u.line.p ≤ (span v).contact (span u)
def HighRight : Prop :=
  ∃ v ∈ Marks.all F.family W, u.start < v.start ∧ 2*u.line.p ≤ (span u).contact (span v)
def Full : Prop := Marked F W u.line.p (span u) 50
def Admissible : Prop := Full F W u ∨ ¬HighLeft F W u ∨ ¬HighRight F W u
def Required : Prop := Full F W u ∨ (¬HighLeft F W u ∧ ¬HighRight F W u)
def Left : Prop := Full F W u ∨ ¬HighLeft F W u
def Right : Prop := Full F W u ∨ ¬HighRight F W u

structure Policy (choose : Label m → Prop) : Prop where
  sound : ∀ u, choose u → Admissible F W u
  complete : ∀ u, Required F W u → choose u

theorem left : Policy F W (Left F W) := by
  constructor
  · rintro v (a|b)
    · exact .inl a
    · exact .inr (.inl b)
  · rintro v (a|b)
    · exact .inl a
    · exact .inr b.1

theorem right : Policy F W (Right F W) := by
  constructor
  · rintro v (a|b)
    · exact .inl a
    · exact .inr (.inr b)
  · rintro v (a|b)
    · exact .inl a
    · exact .inr b.2

theorem required : Policy F W (Required F W) :=
  ⟨fun v h => (left F W).sound v ((left F W).complete v h),fun _ h => h⟩

end Anchors

structure Index (F : Roots (Fin m × Bool)) (N : ℕ) (p : ℕ → ℕ) (O : Config m) : Prop where
  picked : ∀ i, On N i → ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧
    Anchors.Admissible F O.w u
  covers : ∀ u ∈ Marks.all F.family O.w, Anchors.Required F O.w u →
    ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p
  lt : ∀ i j, On N i → On N j → i < j → (O.s i).start < (O.s j).start

namespace Index
variable (ix : Index F N p O)

structure Chosen (_ix : Index F N p O) (choose : Label m → Prop) : Prop where
  picked : ∀ i, On N i → ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧ choose u
  covers : ∀ u ∈ Marks.all F.family O.w, choose u →
    ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p

include ix

theorem label (hi : On N i) : ∃ u ∈ Marks.all F.family O.w,
    O.s i = span u ∧ p i = u.line.p := by
  obtain ⟨u,hit,s,t,_⟩ := ix.picked i hi
  exact ⟨u,hit,s,t⟩

theorem locate {u : Label m} (hit : u ∈ Marks.all F.family O.w)
    (need : Anchors.Required F O.w u) :
    ∃ i, On N i ∧ (O.s i).start = u.start ∧ (O.s i).stop = u.stop ∧ p i = u.line.p := by
  obtain ⟨j,hj,s,t⟩ := ix.covers u hit need
  refine ⟨j,hj,by rw [s];rfl,?_,t⟩
  rw [s]
  exact Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order

theorem rich (hi : On N i) : Square.Rich F O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,t⟩ := ix.label hi
  rw [t,s]
  exact ordered_rich hit

theorem bar (hi : On N i) : Square.Bar F O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,t⟩ := ix.label hi
  rw [t,s]
  exact Square.marked_bar hit

theorem strict (hi : On N i) (hj : On N j) (lt : i < j) :
    (O.s i).start < (O.s j).start ∧ (O.s i).stop < (O.s j).stop := by
  have s := ix.lt _ _ hi hj lt
  exact ⟨s,(ix.bar hi).order (ix.bar hj) s⟩

theorem width_lower (hi : On N i) : 47*p i ≤ (O.s i).width :=
  (ix.rich hi).width

theorem safe : SafeSeed F N p O := by
  intro j hj
  obtain ⟨u,hu,e,g,keep⟩ := ix.picked _ hj
  rcases keep with full|l|r
  · left
    rw [e,g]
    exact full
  · right;left
    refine ⟨by simp,?_⟩
    by_cases h : On N (j-1)
    swap
    · simp [touch,h]
    rw [touch_left hj h]
    obtain ⟨v,hv,t,_⟩ := ix.label h
    have earlier := ix.lt _ _ h hj (by have := hj.1;omega)
    rw [e,t] at earlier
    rw [e,t,g]
    by_contra! bad
    exact l ⟨v,hv,earlier,bad.le⟩
  · right;right
    refine ⟨by simp,?_⟩
    by_cases h : On N (j+1)
    swap
    · simp [touch,h]
    rw [touch_right hj h]
    obtain ⟨v,hv,t,_⟩ := ix.label h
    have earlier := ix.lt _ _ hj h (by omega)
    rw [e,t] at earlier
    rw [e,t,g]
    by_contra! bad
    exact r ⟨v,hv,earlier,bad.le⟩

omit ix
theorem make {choose : Label m → Prop} (policy : Anchors.Policy F W choose) :
    ∃ (N : ℕ) (p : ℕ → ℕ) (O : Config m) (_ : O.w = W) (ix : Index F N p O),
      Chosen ix choose ∧ Ordered F N p O := by
  classical
  let L := (Marks.all F.family W).filter (fun u => decide (choose u))
  let N := L.length
  have ok (i : ℕ) (hi : On N i) : i-1 < L.length := by unfold On N at hi;omega
  let p := fun i => if h : On N i then (L[i-1]'(ok i h)).line.p else 0
  let O : Config m := ⟨W,fun i => if h : On N i then span (L[i-1]'(ok i h)) else ⟨0,0⟩⟩
  have spec (i : ℕ) (hi : On N i) :
      O.s i = span (L[i-1]'(ok i hi)) ∧ p i = (L[i-1]'(ok i hi)).line.p := by
    simp [O,p,hi]
  have hit (i : ℕ) (hi : On N i) :
      (L[i-1]'(ok i hi)) ∈ Marks.all F.family W ∧ choose (L[i-1]'(ok i hi)) := by
    have h : (L[i-1]'(ok i hi)) ∈ L := List.getElem_mem _
    simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  have get (i : ℕ) (hi : On N i) :
      ∃ u ∈ Marks.all F.family O.w, O.s i = span u ∧ p i = u.line.p ∧ choose u :=
    ⟨_,(hit i hi).1,(spec i hi).1,(spec i hi).2,(hit i hi).2⟩
  have all (u : Label m) (hu : u ∈ Marks.all F.family O.w) (h : choose u) :
      ∃ i, On N i ∧ O.s i = span u ∧ p i = u.line.p := by
    have mem : u ∈ L := List.mem_filter.mpr ⟨hu,decide_eq_true h⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mem
    have on : On N (j+1) := ⟨by omega,hj⟩
    exact ⟨_,on,spec _ on⟩
  have strict (i j : ℕ) (hi : On N i) (hj : On N j) (lt : i < j) :
      (O.s i).start < (O.s j).start := by
    rw [(spec i hi).1,(spec j hj).1]
    have ord : L.Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) :=
      (Marks.ordered F.family W).filter _
    exact (ord.rel_getElem_of_lt (ok i hi) (ok j hj) (by have := hi.1;omega)).1
  have idx : Index F N p O := by
    refine ⟨?_,fun u hu h => all u hu (policy.complete _ h),strict⟩
    intro i hi
    obtain ⟨u,hu,e,v,c⟩ := get i hi
    exact ⟨u,hu,e,v,policy.sound _ c⟩
  refine ⟨N,p,O,rfl,idx,⟨get,all⟩,fun _ hi => idx.bar hi,strict,?_⟩
  intro i off
  simp [O,off]

end Index
end Burnside253.Paths.Track
