-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Face

/-! Realizing a square directly from the input. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

variable {a b : Label m} {I' J' K' M' : Span} {hn : 1 ≤ n}

theorem marked_room (lb : 188 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (ha : a ∈ Marks.selected T (by omega) A) :
    Roomy n a.line.p (span a) := by
  have hit := Marks.mem_iff.mp ha
  have fit : Fits (nextRoots T (by omega)).set (n+84) A := by
    rw [nextRoots_eq T D (by omega) sel];exact hx.2
  have lg := hit.bounds.2.2
  exact Roomy.of_strip lb (by change 32*a.line.p ≤ a.width;omega)
    (Marks.reading_fit fit hit.current hit.run.toReads)

/-- Any two actual marks, even in a longer list. -/
theorem two_marks (lb : 188 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (ha : a ∈ Marks.selected T (by omega) A)
    (hb : b ∈ Marks.selected T (by omega) A) (lt : a.start < b.start) :
    ∃ B C E I' J' K M K' M', Face T D (by omega) a.line.p b.line.p A B C E
      (span a) (span b) I' M K J' K' M' :=
  face sel hx.1 (marked_bar ha) (marked_bar hb) lt (marked_room lb sel hx ha)
    (marked_room lb sel hx hb)

def diagram (A B C E : Wd m) (I J I' M K J' K' M' : Span) : Diagram m
  | false,false => ⟨A,I,J⟩
  | true,false => ⟨B,I',M⟩
  | false,true => ⟨C,K,J'⟩
  | true,true => ⟨E,K',M'⟩

theorem Face.full (h : Face T D hn p q A B C E I J I' M K J' K' M')
    (sel : D.Rel = Selection.nextRel T k) (zero : Full (nextRoots T hn) A p q I J 52)
    (i j : Bool) :
    let v := diagram A B C E I J I' M K J' K' M' i j
    Full (nextRoots T hn) v.word p q v.left v.right 95 := by
  obtain ⟨bi,bi'⟩ := h.left.bars sel hn
  obtain ⟨bj,bj'⟩ := h.right.bars sel hn
  obtain ⟨bk,bk'⟩ := h.leftAfter.bars sel hn
  obtain ⟨bm,bm'⟩ := h.rightAfter.bars sel hn
  have left : Full (nextRoots T hn) B p q I' M 73 :=
    zero.nextLeft sel h.left bj bm h.before h.fixedRight le_rfl
  have right : Full (nextRoots T hn) C p q K J' 73 :=
    zero.nextRight sel h.right bi bk h.before h.fixedLeft le_rfl
  dsimp only
  intro r N bar big
  cases i <;> cases j
  · exact zero.mono (s:=95) (by decide) bar big
  · exact right.mono (s:=95) (by decide) bar big
  · exact left.mono (s:=95) (by decide) bar big
  · exact left.nextRight sel h.rightAfter bi' bk' h.afterLeft h.fixedLeft' (by decide) bar (by have := Nat.mul_le_mul_right r (show 73+21 ≤ 95 by decide);omega)

theorem build (lb : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 A) (two : Marks.selected T (by omega) A = [a,b]) :
    ∃ V, Data T D lb a b V ∧ A = (V false false).word := by
  have pair := Marks.ordered (nextRoots T (by omega)).family A
  unfold Marks.selected at two
  rw [two] at pair
  have lt := ((List.pairwise_cons.mp pair).1 b (by simp)).1
  obtain ⟨B,C,E,U,V,K,M,K',M',h⟩ := two_marks (by omega) sel hx
    (a:=a) (b:=b) (by unfold Marks.selected;rw [two];simp)
    (by unfold Marks.selected;rw [two];simp) lt
  let v := diagram A B C E (span a) (span b) U M K V K' M'
  refine ⟨v,⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩,rfl⟩
  · rintro (_|_)
    · exact h.left
    · exact h.leftAfter
  · rintro (_|_)
    · exact h.right
    · exact h.rightAfter
  · rintro (_|_)
    · exact h.nearLeft
    · exact h.nearLeft'
  · rintro (_|_)
    · exact h.nearRight
    · exact h.nearRight'
  · intro i j
    cases i <;> cases j
    · exact h.before.le
    · exact h.afterRight.le
    · exact h.afterLeft.le
    · exact h.afterBoth.le
  · intro i j _ u hu big
    exact Full.covers (v:=v i j) (h.full sel (Full.first two) i j) hu big

end Burnside253.Paths.Square

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Geometry LocalGeometry Marks
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m} {W : Wd m}

theorem up_to_two (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 2) :
    ∃ (f : Marks.Mark (Fin m × Bool) → Frame), ∃ w s,
      Sheet T D (chain (nextRoots T (by omega)) W f) w s hn ∧ W = w zero := by
  by_cases le : (Marks.selected T (by omega) W).length ≤ 1
  · exact isolated hn sel hx le
  have two : ∃ a b, Marks.selected T (by omega) W = [a,b] := by
    generalize h : Marks.selected T (by omega) W = xs at *
    match xs with
    | [] => simp at le
    | [_] => simp at le
    | [a,b] => exact ⟨a,b,rfl⟩
    | _::_::_::_ => simp at small
  obtain ⟨a,b,eq⟩ := two
  obtain ⟨V,d,start⟩ := Square.build hn sel hx eq
  exact Square.realize hn sel hx eq d start

theorem two_output (hn : 229 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (hx : Strip T D 84 W) (small : (Marks.selected T (by omega) W).length ≤ 2) :
    ∃ B, Orbit T D hn W B ∧ Strip T D 44 B ∧ Connected T D (n-40) W B := by
  obtain ⟨_,_,_,g,e⟩ := up_to_two hn sel hx small
  exact ⟨_,⟨_,_,_,g,e,rfl⟩,⟨g.can _,g.models.output (by omega)⟩,by
    conv => lhs; rw [e]
    exact g.trajectory⟩
end Burnside253.Paths
