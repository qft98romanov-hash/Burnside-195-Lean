-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AnchorPosition
import Burnside253.SpanCarry
import Burnside253.SpanCover

/-! A face with two freely specified active places, including
intersecting readings and arbitrary other marks. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

variable {I' J' K' M' : Span} {hn : 1 ≤ n}

/-- Margins sufficient for both choices at the adjacent mark. -/
def Roomy (n p : ℕ) (I : Span) : Prop :=
  32*p ≤ I.width ∧ I.width+52*p ≤ n*p+2

theorem Roomy.of_strip (hn : 188 ≤ n) (big : 32*p ≤ I.width)
    (fit : 2*I.width ≤ (n+84)*p) : Roomy n p I := by
  have := Nat.mul_le_mul_right p hn
  rw [Nat.add_mul] at fit
  exact ⟨big,by omega⟩

theorem Side.opposite_big (h : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (r : Roomy n p I) : 32*p ≤ I'.width := by
  have := (h.cost sel).1
  have := r.2
  omega

theorem Bar.ends (h : Bar F A p I) (g : Bar F A q J)
    (e : A.length-I.stop = A.length-J.stop) : I = J := by
  have := h.bound
  have := g.bound
  rcases lt_trichotomy I.start J.start with lt|eq|gt
  · have := h.order g lt;omega
  · exact (h.inject g eq).1
  · have := g.order h gt;omega

/-- All four edges. Both outer endpoints, before and after a turn,
are given in the metric of their own word. -/
structure Face (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (hn : 1 ≤ n)
    (p q : ℕ) (A B C E : Wd m) (I J I' M K J' K' M' : Span) : Prop where
  left : Side T D p A B I I'
  right : Side T D q A C J J'
  leftAfter : Side T D p C E K K'
  rightAfter : Side T D q B E M M'
  before : I.start < J.start
  afterLeft : I'.start < M.start
  afterRight : K.start < J'.start
  afterBoth : K'.start < M'.start
  fixedLeft : I.start = K.start
  fixedRight : A.length-J.stop = B.length-M.stop
  fixedLeft' : I'.start = K'.start
  fixedRight' : C.length-J'.stop = E.length-M'.stop
  nearLeft : Neighbors T D hn p q I.width K.width
  nearRight : Neighbors T D hn q p J.width M.width
  nearLeft' : Neighbors T D hn p q I'.width K'.width
  nearRight' : Neighbors T D hn q p J'.width M'.width

theorem Side.complete (l : Side T D p A B I I') (r : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) (ord : I.start < J.start)
    (li : Roomy n p I) (rj : Roomy n q J) :
    ∃ E K M K' M', Face T D hn p q A B C E I J I' M K J' K' M' := by
  obtain ⟨bi,bi'⟩ := l.bars sel hn
  obtain ⟨bj,bj'⟩ := r.bars sel hn
  obtain ⟨K,bk,lk,ordC,_,upK,nl⟩ := r.carry sel bi ord li.1
  obtain ⟨M,bm,rM,ordB,_,upM,nr⟩ := l.carryRight sel bj ord rj.1
  obtain ⟨E,K',l'⟩ := bk.turn sel r.can (by have := li.2;omega)
  obtain ⟨Y,M',r'⟩ := bm.turn sel l.can (by have := rj.2;omega)
  have same := l.diamond r sel ord l' r' li.1 rj.1 lk rM
  subst Y
  have lk' := l.parallel r sel ord l' li.1 lk
  have rM' := l.parallel_right r sel ord r' rj.1 rM
  obtain ⟨V,bv,e,ordE,_,_,nl'⟩ := r'.carry sel bi' ordB (l.opposite_big sel li)
  obtain ⟨W,bw,f,_,_,_,nr'⟩ := l'.carryRight sel bj' ordC (r.opposite_big sel rj)
  have v := (bv.inject (l'.bars sel hn).2 (e.symm.trans lk')).1
  have w := bw.ends (r'.bars sel hn).2 (f.symm.trans rM')
  subst V W
  exact ⟨E,K,M,K',M',l,r,l',r',ord,ordB,ordC,ordE,lk,rM,lk',rM',nl,nr,nl',nr'⟩

theorem face (sel : D.Rel = Selection.nextRel T k) (can : A ∈ T.Can k)
    (bi : Bar (nextRoots T hn) A p I) (bj : Bar (nextRoots T hn) A q J)
    (ord : I.start < J.start) (li : Roomy n p I) (rj : Roomy n q J) :
    ∃ B C E I' J' K M K' M', Face T D hn p q A B C E I J I' M K J' K' M' := by
  obtain ⟨B,I',l⟩ := bi.turn sel can (by have := li.2;omega)
  obtain ⟨C,J',r⟩ := bj.turn sel can (by have := rj.2;omega)
  obtain ⟨E,K,M,K',M',result⟩ := l.complete r sel hn ord li rj
  exact ⟨B,C,E,I',J',K,M,K',M',result⟩

end Burnside253.Paths.Square
