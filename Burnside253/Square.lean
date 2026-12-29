-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SquareBase
import Burnside253.MarkTables
import Burnside253.Orbit

/-! A table realization for a square of two marks. No table estimates
are required from the caller, only geometric certificates at the four
edges, one neighbour comparison per fixed bit, order and coverage. -/
namespace Burnside253.Paths

open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live site next flat SetB)
open Marks (chain Frame)
open Sweep (len)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}

theorem Neighbors.symm {p q : ℕ} {u v : ℤ} {hn : 1 ≤ n}
    (h : Neighbors T D hn p q u v) : Neighbors T D hn p q v u := by
  rcases h with eq|⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,hq,hz,pz,rz,jl,el,lg,rf,b⟩
  · exact .inl eq.symm
  exact .inr ⟨L,U,R,a,S,X,G,Y,z,j,e,f,r,g,hq,hz,pz,rz,jl,el,lg,rf,b.symm⟩

namespace Square

abbrev Diagram (m : ℕ) := Bool → Bool → Vertex m
abbrev Label (m : ℕ) := Marks.Mark (Fin m × Bool)
abbrev Priority (m : ℕ) := Label m → SetB → SetB → Bool

def span (u : Label m) : Span := ⟨u.start,u.width⟩

def Covers (a b : Label m) (v : Vertex m) (u : Label m) : Prop :=
  (v.left = span u ∧ a.line.p = u.line.p) ∨
  (v.right = span u ∧ b.line.p = u.line.p)

/-- The first bit controls the left mark. The nonzero vertices are
the only ones for which additional coverage has to be supplied. -/
structure Data (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 229 ≤ n)
    (a b : Label m) (V : Diagram m) : Prop where
  baseLeft : (V false false).left = span a
  baseRight : (V false false).right = span b
  turnLeft : ∀ j, Side T D a.line.p (V false j).word (V true j).word
    (V false j).left (V true j).left
  turnRight : ∀ i, Side T D b.line.p (V i false).word (V i true).word
    (V i false).right (V i true).right
  nearLeft : ∀ i, Neighbors T D (by omega) a.line.p b.line.p
    (V i false).left.width (V i true).left.width
  nearRight : ∀ j, Neighbors T D (by omega) b.line.p a.line.p
    (V false j).right.width (V true j).right.width
  order : ∀ i j, (V i j).left.start ≤ (V i j).right.start
  cover : ∀ i j, i = true ∨ j = true → ∀ u, u ∈ Marks.selected T (by omega) (V i j).word →
    95*u.line.p < u.width → Covers a b (V i j) u

variable {a b : Label m} {V : Diagram m}

def words (V : Diagram m) (x : State) : Wd m := (V (x 1) (x 2)).word
def starts (V : Diagram m) (x : State) (i : ℕ) : ℕ :=
  if i = 1 then (V (x 1) (x 2)).left.start else (V (x 1) (x 2)).right.start

/-- The two missing-neighbour columns are duplicated by construction.
The free coordinates are chosen solely to realize the four lengths. -/
def leftFrame (V : Diagram m) (t : SetB → SetB → Bool) : Frame where
  leftSelf := 0
  rightSelf := -((V true false).left.width : ℤ)
  leftNeighbour := fun _ => 0
  rightNeighbour := fun i =>
    if i then -((V true true).left.width : ℤ) else (V false true).left.width
  tie := t

def rightFrame (V : Diagram m) (b : Label m) (t : SetB → SetB → Bool) : Frame where
  leftSelf := (V false true).right.width
  rightSelf := 0
  leftNeighbour := fun j =>
    if j then (V true true).right.width else (b.width : ℤ) - (V true false).right.width
  rightNeighbour := fun j => if j then 0 else b.width
  tie := t

def defaultTie : Priority m := fun _ _ _ => false

def frame (V : Diagram m) (a : Label m) (t : Priority m) (u : Label m) : Frame :=
  if u.start = a.start then leftFrame V (t u) else rightFrame V u (t u)

def cells (V : Diagram m) (a b : Label m) (t : Priority m) : Chain :=
  [(leftFrame V (t a)).cell a,(rightFrame V b (t b)).cell b]

theorem chain_eq (V : Diagram m) (t : Priority m) {E : Windows.Roots (Fin m × Bool)}
    {W : Wd m} (two : Marks.all E.family W = [a,b]) :
    chain E W (frame V a t) = cells V a b t := by
  have ord := Marks.ordered E.family W
  rw [two,List.pairwise_cons] at ord
  have lt : a.start < b.start := (ord.1 b (by simp)).1
  simp [chain,two,frame,cells,lt.ne']

theorem left_value (base : (V false false).left = span a)
    (t : SetB → SetB → Bool) (l i j : Bool) :
    (leftFrame V t).F a l i j = ((V i j).left.width : ℤ) := by
  cases l <;> cases i <;> cases j <;>
    simp [leftFrame,Frame.F,Frame.left,Frame.right,base,span]

theorem right_value (base : (V false false).right = span b)
    (t : SetB → SetB → Bool) (i j r : Bool) :
    (rightFrame V b t).F b i j r = ((V i j).right.width : ℤ) := by
  cases i <;> cases j <;> cases r <;>
    simp [rightFrame,Frame.F,Frame.left,Frame.right,base,span]


theorem live_iff {i : ℕ} {t : Priority m} :
    live (cells V a b t) i ↔ i = 1 ∨ i = 2 := by
  simp only [live,cells,List.length_cons,List.length_nil]
  omega

theorem covers_all {hn : 229 ≤ n} (d : Data T D hn a b V)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (i j : Bool) (u : Label m) (hu : u ∈ Marks.selected T (by omega) (V i j).word)
    (long : 95*u.line.p < u.width) : Covers a b (V i j) u := by
  by_cases active : i = true ∨ j = true
  · exact d.cover i j active u hu long
  have ei : i = false := Bool.eq_false_iff.mpr (fun e => active (.inl e))
  have ej : j = false := Bool.eq_false_iff.mpr (fun e => active (.inr e))
  subst i j
  rw [two,List.mem_cons,List.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact .inl ⟨d.baseLeft,rfl⟩
  · exact .inr ⟨d.baseRight,rfl⟩

theorem all_neighbors {p q : ℕ} {f : Bool → ℕ} {hp : 1 ≤ n}
    (h : Neighbors T D hp p q (f false) (f true)) (i j : Bool) :
    Neighbors T D hp p q (f i) (f j) := by
  cases i <;> cases j
  · exact .inl rfl
  · exact h
  · exact h.symm
  · exact .inl rfl

variable (t : Priority m)

theorem left_cell (base : (V false false).left = span a) (l i j : Bool) :
    (site (cells V a b t) 1 true).F l i j = ((V i j).left.width : ℤ) :=
  left_value base (t a) l i j

theorem right_cell (base : (V false false).right = span b) (i j r : Bool) :
    (site (cells V a b t) 2 true).F i j r = ((V i j).right.width : ℤ) :=
  right_value base (t b) i j r

theorem left_len (base : (V false false).left = span a) (x : State) :
    len (cells V a b t) x 1 = ((V (x 1) (x 2)).left.width : ℤ) :=
  left_cell t base _ _ _

theorem right_len (base : (V false false).right = span b) (x : State) :
    len (cells V a b t) x 2 = ((V (x 1) (x 2)).right.width : ℤ) :=
  right_cell t base _ _ _

theorem left_p : (site (cells V a b t) 1 true).p = a.line.p := rfl
theorem right_p : (site (cells V a b t) 2 true).p = b.line.p := rfl

theorem neighbor {hn : 229 ≤ n} (d : Data T D hn a b V) (i : ℕ) (hi : live (cells V a b t) i)
    (dir l s r r' : Bool) :
    let u := site (cells V a b t) i dir
    Neighbors T D (by omega) u.p u.q (u.F l s r) (u.F l s r') := by
  rcases live_iff.mp hi with rfl|rfl
  · cases dir
    · exact .inl ((left_cell (b:=b) t d.baseLeft r s l).trans
        (left_cell t d.baseLeft r' s l).symm)
    · dsimp only
      rw [left_cell t d.baseLeft,left_cell t d.baseLeft]
      exact all_neighbors (f:=fun j => (V s j).left.width) (d.nearLeft s) r r'
  · cases dir
    · change Neighbors T D _ b.line.p a.line.p
        ((site (cells V a b t) 2 true).F r s l) ((site (cells V a b t) 2 true).F r' s l)
      rw [right_cell t d.baseRight,right_cell t d.baseRight]
      exact all_neighbors (f:=fun j => (V j s).right.width) (d.nearRight s) r r'
    · exact .inl ((right_cell (a:=a) t d.baseRight l s r).trans
        (right_cell t d.baseRight l s r').symm)

theorem ends {hn : 229 ≤ n} (d : Data T D hn a b V) (i : ℕ) (hi : live (cells V a b t) i)
    (dir : Bool) (miss : ¬live (cells V a b t) (next i dir)) :
    flat (site (cells V a b t) i dir) := by
  intro l s
  rcases live_iff.mp hi with rfl|rfl
  · cases dir
    · exact (left_cell (b:=b) t d.baseLeft false s l).trans
        (left_cell t d.baseLeft true s l).symm
    · exact (miss (live_iff.mpr (.inr rfl))).elim
  · cases dir
    · exact (miss (live_iff.mpr (.inl rfl))).elim
    · exact (right_cell (a:=a) t d.baseRight l s false).trans
        (right_cell t d.baseRight l s true).symm


/-- First realize the square on the explicit two-entry list. -/
theorem cells_sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    Sheet T D (cells V a b t) (words V) (starts V) hn := by
  have one : live (cells V a b t) 1 := live_iff.mpr (.inl rfl)
  have second : live (cells V a b t) 2 := live_iff.mpr (.inr rfl)
  refine ⟨sel,hx,?_,?_,?_,neighbor t d,(by intro i hi;rcases live_iff.mp hi with rfl|rfl <;> intro f <;> cases f),ends t d,?_,?_⟩
  · intro i hi
    unfold Marks.selected at two
    rcases live_iff.mp hi with rfl|rfl
    · have ha : a ∈ Marks.all (nextRoots T (by omega)).family (V false false).word := by
        rw [two]; simp
      rw [left_p,left_len t d.baseLeft]
      simp only [zero,d.baseLeft,span]
      exact_mod_cast (Marks.mem_iff.mp ha).bounds.2.2
    · have hb : b ∈ Marks.all (nextRoots T (by omega)).family (V false false).word := by
        rw [two]; simp
      rw [right_p,right_len t d.baseRight]
      simp only [zero,d.baseRight,span]
      exact_mod_cast (Marks.mem_iff.mp hb).bounds.2.2
  · intro x y eq
    unfold words
    rw [eq _ one,eq _ second]
  · intro x i hi
    rcases live_iff.mp hi with rfl|rfl
    · obtain ⟨L,U,R,q,S,X,G,Y,ready,corr,p,wi,wo,si,so,li,lo⟩ := d.turnLeft (x 2)
      refine ⟨L,U,R,q,S,X,G,Y,ready,corr,p,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [words,starts,left_len t d.baseLeft,wi,wo,si,so,li,lo]
    · obtain ⟨L,U,R,q,S,X,G,Y,ready,corr,p,wi,wo,si,so,li,lo⟩ := d.turnRight (x 1)
      refine ⟨L,U,R,q,S,X,G,Y,ready,corr,p,?_,?_,?_,?_,?_,?_⟩ <;>
        simp [words,starts,right_len t d.baseRight,wi,wo,si,so,li,lo]
  · intro x i hi
    rcases live_iff.mp hi with rfl|rfl
    · exact d.order (x 1) (x 2)
    · exact le_rfl
  · intro x u hu long
    rcases covers_all d two (x 1) (x 2) u hu long with ⟨eq,p⟩|⟨eq,p⟩
    · refine ⟨1,one,congrArg Span.start eq,p,?_⟩
      rw [left_len t d.baseLeft,eq]; rfl
    · refine ⟨2,second,congrArg Span.start eq,p,?_⟩
      rw [right_len t d.baseRight,eq]; rfl

/-- The real list obtained from the initial word is used here. The tie
priority is arbitrary and can be replaced by the word-defined one. -/
theorem sheet (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    Sheet T D (chain (nextRoots T (by omega)) (V false false).word (frame V a t))
      (words V) (starts V) hn := by
  rw [chain_eq V t two]
  exact cells_sheet hn sel hx two d t

/-- Existential form with the same interface as the isolated case. -/
theorem realize (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    {W : Wd m} (hx : Strip T D 84 W)
    (two : Marks.selected T (by omega) W = [a,b])
    (d : Data T D hn a b V) (base : W = (V false false).word) :
    ∃ (f : Label m → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  subst W
  exact ⟨frame V a defaultTie,words V,starts V,sheet hn sel hx two d defaultTie,rfl⟩

theorem output (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 (V false false).word)
    (two : Marks.selected T (by omega) (V false false).word = [a,b])
    (d : Data T D hn a b V) (t : Priority m) :
    ∃ B, Orbit T D hn (V false false).word B ∧ Strip T D 44 B ∧
      Connected T D (n-40) (V false false).word B := by
  have g := sheet hn sel hx two d t
  exact ⟨_,⟨_,_,_,g,rfl,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,g.trajectory⟩

end Square
end Burnside253.Paths

