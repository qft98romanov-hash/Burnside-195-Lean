-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerOverlap

/-! An unbordered cyclic cut for a primitive line. We order only
letters that occur on the line, by the index of their first occurrence.
All statements used for transport are independent of that order. -/
namespace Burnside253.Geometry
open BurnsideOdd

variable {α : Type} {x y : Line α} {S : Family α} {s t u r : ℕ}

def Line.clean (x : Line α) (s : ℕ) : Prop :=
  ∀ d, 0 < d → d < x.p →
    ¬∀ i, i < d → x.letter (s+x.p+i-d) = x.letter (s+i)

def Line.rich (x : Line α) (s t : ℕ) : Prop :=
  ∃ a, s ≤ a ∧ a+47*x.p ≤ t ∧ x.clean a

theorem Line.clean_add (x : Line α) (s : ℕ) : x.clean (s+x.p) ↔ x.clean s := by
  unfold Line.clean
  have move (d i : ℕ) (le : d < x.p) :
      x.letter (s+x.p+x.p+i-d) = x.letter (s+x.p+i-d) := by
    rw [show s+x.p+x.p+i-d = s+x.p+i-d+x.p by omega, x.periodic]
  constructor <;> intro h d pos le bad <;> apply h d pos le <;> intro i hi
  · rw [move d i le, Nat.add_right_comm s x.p i, x.periodic]
    simpa only [Nat.add_right_comm s x.p i] using bad i hi
  · have e := bad i hi
    rw [move d i le, Nat.add_right_comm s x.p i, x.periodic] at e
    rw [Nat.add_right_comm s x.p i]
    exact e

theorem Line.clean_congr (x : Line α) {s t : ℕ} (eq : s%x.p = t%x.p) :
    x.clean s ↔ x.clean t := by
  have shift (a k : ℕ) : x.clean (a+k*x.p) ↔ x.clean a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,x.clean_add,ih]
  rw [← shift s (t/x.p),← shift t (s/x.p)]
  have a := Nat.mod_add_div' s x.p
  have b := Nat.mod_add_div' t x.p
  rw [show s+t/x.p*x.p = t+s/x.p*x.p by omega]

namespace Lyndon
open Classical
private noncomputable def key (x : Line α) (a : α) : ℕ :=
  if h : ∃ i, x.letter i = a then Nat.find h else 0

private theorem key_inj (x : Line α) {i j : ℕ}
    (eq : key x (x.letter i) = key x (x.letter j)) : x.letter i = x.letter j := by
  have recovers (k : ℕ) : x.letter (key x (x.letter k)) = x.letter k := by
    have h : ∃ r, x.letter r = x.letter k := ⟨k,rfl⟩
    rw [key,dite_eq_left h]
    exact Nat.find_spec h
  exact (recovers i).symm.trans ((congrArg x.letter eq).trans (recovers j))

private def before (x : Line α) (s t : ℕ) : Prop :=
  ∃ j, key x (x.letter (s+j)) < key x (x.letter (t+j)) ∧
    ∀ i, i < j → x.letter (s+i) = x.letter (t+i)

private theorem before.trans {a b c : ℕ} (ab : before x a b) (bc : before x b c) :
    before x a c := by
  obtain ⟨j,hj,lj⟩ := ab
  obtain ⟨k,hk,lk⟩ := bc
  rcases lt_trichotomy j k with h|rfl|h
  · exact ⟨j, by rw [← lk j h]; exact hj,
      fun i hi => (lj i hi).trans (lk i (hi.trans h))⟩
  · exact ⟨j,hj.trans hk,fun i hi => (lj i hi).trans (lk i hi)⟩
  · exact ⟨k, by rw [lj k h]; exact hk,
      fun i hi => (lj i (hi.trans h)).trans (lk i hi)⟩

private theorem before.irrefl (x : Line α) (a : ℕ) : ¬before x a a := by
  rintro ⟨j,hj,_⟩
  exact (lt_irrefl _ hj)

private theorem least (x : Line α) (k : ℕ) :
    ∃ s, s ≤ k ∧ ∀ t, t ≤ k → ¬before x t s := by
  induction k with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    intro t ht
    rw [show t = 0 by omega]
    exact before.irrefl _ _
  | succ k ih =>
    obtain ⟨s,low,h⟩ := ih
    by_cases lt : before x (k+1) s
    · refine ⟨k+1,le_rfl,?_⟩
      intro t ht bad
      rcases ht.eq_or_lt with rfl|small
      · exact before.irrefl _ _ bad
      · exact h t (by omega) (bad.trans lt)
    · refine ⟨s,by omega,?_⟩
      intro t ht bad
      rcases ht.eq_or_lt with rfl|small
      · exact lt bad
      · exact h t (by omega) bad

private theorem least_full (x : Line α) : ∃ s, s < x.p ∧ ∀ t, ¬before x t s := by
  obtain ⟨s,h,small⟩ := least x (x.p-1)
  have pos := x.pos
  refine ⟨s,by omega,?_⟩
  rintro t ⟨j,hj,eq⟩
  have move (i) : x.letter (t%x.p+i) = x.letter (t+i) := by
    rw [periodic_mod x.periodic (t%x.p+i), Nat.mod_add_mod, ← periodic_mod x.periodic (t+i)]
  have := Nat.mod_lt t pos
  exact small _ (by exact Nat.le_sub_one_of_lt this) ⟨j,by rw [move];exact hj,
    fun i hi => (move _).trans (eq i hi)⟩
end Lyndon

open Lyndon in
theorem Line.exists_clean (x : Line α) : ∃ s, s < x.p ∧ x.clean s := by
  classical
  obtain ⟨s,hs,least⟩ := least_full x
  refine ⟨s,hs,?_⟩
  intro d pos le square
  let t := s+x.p-d
  have back (i) : x.letter (t+i+d) = x.letter (s+i) := by
    rw [show t+i+d=s+i+x.p by unfold t;omega,x.periodic]
  have diff : ∃ j, x.letter (t+j) ≠ x.letter (s+j) := by
    by_contra! eq
    have cap := x.shift_bound (r:=t) pos (by
      intro i lo _
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le lo
      exact (back a).trans (eq a).symm)
    omega
  let j := Nat.find diff
  have ne : x.letter (t+j) ≠ x.letter (s+j) := Nat.find_spec diff
  have eq : ∀ i, i < j → x.letter (t+i) = x.letter (s+i) := by
    intro i hi
    exact of_not_not (Nat.find_min diff hi)
  have dj : d ≤ j := by
    by_contra! bad
    apply ne
    rw [show t+j = s+x.p+j-d by unfold t;omega]
    exact square _ bad
  rcases lt_trichotomy (key x (x.letter (t+j))) (key x (x.letter (s+j))) with lt|same|gt
  · exact least t ⟨j,lt,eq⟩
  · exact ne (key_inj x same)
  · apply least (s+d)
    refine ⟨j-d,?_,?_⟩
    · rw [show s+d+(j-d)=s+j by omega,← back (j-d),show t+(j-d)+d=t+j by omega]
      exact gt
    · intro i hi
      rw [show s+d+i=s+(i+d) by omega,← eq (i+d) (by omega),← Nat.add_assoc,back]

theorem Match.no_clean_right (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s+10*x.p ≤ r) (hi : r ≤ s+u) : ¬x.clean r := by
  have lt : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hlt => h _ (by omega) (by omega))
  let d := 10*x.p-y.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le lt.le
  have ov := (overlap hx hy ne h).2.1
  have sh := h.short_shift 0 hd
  rw [zero_mul,Nat.add_zero] at sh
  intro clean
  apply clean d (by omega) (by omega)
  intro i hlt
  rw [show r+x.p+i-d = r+i-d+x.p by omega,x.periodic]
  have eq := sh (r+i-d) (by omega) (by omega)
  rw [show r+i-d+d = r+i by omega] at eq
  exact eq.symm

theorem Match.no_clean_left (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s ≤ r) (hi : r+10*x.p ≤ s+u) : ¬x.clean r := by
  intro clean
  apply h.no_clean_right hx hy ne (r:=r+10*x.p) (by omega) hi
  exact (x.clean_congr (by rw [Nat.add_mul_mod_self_right])).mpr clean

theorem Match.clean_left (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (lo : s ≤ r) (clean : x.clean r) : s+u < r+10*x.p :=
  lt_of_not_ge (fun hi => h.no_clean_left hx hy ne lo hi clean)

theorem Match.clean_right (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (hi : r ≤ s+u) (clean : x.clean r) : r < s+10*x.p :=
  lt_of_not_ge (fun lo => h.no_clean_right hx hy ne lo hi clean)

theorem Line.clean_mul (x : Line α) (s k : ℕ) : x.clean (s+k*x.p) ↔ x.clean s :=
  x.clean_congr (by rw [Nat.add_mul_mod_self_right])

theorem Line.exists_clean_at (x : Line α) (s : ℕ) :
    ∃ a, s ≤ a ∧ a < s+x.p ∧ x.clean a := by
  obtain ⟨a,lt,clean⟩ := x.exists_clean
  have q := Nat.mod_add_div' s x.p
  have r := Nat.mod_lt s x.pos
  rcases le_or_gt (s%x.p) a with le|gt
  · exact ⟨a+s/x.p*x.p,by omega,by omega,(x.clean_mul _ _).mpr clean⟩
  · exact ⟨a+s/x.p*x.p+x.p,by omega,by omega,
      (x.clean_add _).mpr ((x.clean_mul _ _).mpr clean)⟩

theorem Line.rich_of_long (x : Line α) (h : s+52*x.p ≤ t) : x.rich s t := by
  obtain ⟨a,lo,hi,clean⟩ := x.exists_clean_at s
  exact ⟨a,lo,by omega,clean⟩

theorem Line.rich_add (x : Line α) (s t : ℕ) :
    x.rich (s+x.p) (t+x.p) ↔ x.rich s t := by
  constructor
  · rintro ⟨a,lo,hi,clean⟩
    refine ⟨a-x.p,by omega,by omega,(x.clean_add _).mp ?_⟩
    rwa [Nat.sub_add_cancel (by omega : x.p ≤ a)]
  · rintro ⟨a,lo,hi,clean⟩
    exact ⟨a+x.p,by omega,by omega,(x.clean_add _).mpr clean⟩

theorem Line.clean_transfer (eq : x.p = y.p)
    (align : ∀ i, x.letter (s+i) = y.letter (t+i)) :
    x.clean s ↔ y.clean t := by
  have left (d i) (lt : d < x.p) :
      x.letter (s+x.p+i-d) = y.letter (t+y.p+i-d) := by
    rw [show s+x.p+i-d=s+(x.p+i-d) by omega,
      show t+y.p+i-d=t+(x.p+i-d) by omega,align]
  constructor <;> intro h d pos le bad <;> apply h d pos (by omega) <;> intro i hi
  · rw [left _ _ (by omega),align];exact bad i hi
  · rw [← left _ _ (by omega),← align];exact bad i hi

theorem Line.rich_transfer {a b : ℕ} (eq : x.p = y.p)
    (align : ∀ i, x.letter (s+i) = y.letter (t+i)) (len : s+b=t+a) :
    x.rich s a ↔ y.rich t b := by
  have e (i) : x.clean (s+i) ↔ y.clean (t+i) :=
    Line.clean_transfer eq (fun j => by rw [Nat.add_assoc,Nat.add_assoc,align])
  constructor
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨t+i,by omega,by omega,(e i).mp clean⟩
  · rintro ⟨r,lo,hi,clean⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le lo
    exact ⟨s+i,by omega,by omega,(e i).mpr clean⟩

end Burnside253.Geometry
