-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Anchor
import Burnside253.SpanDiamond

/-! The inverse image has a fixed outside endpoint, even when
the other boundary of the original reading has moved. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Wd m} {I J K M : Span} {F : Roots (Fin m × Bool)}

theorem Bar.shared {P V R S : Wd m}
    (h : Bar F (P++V++R) p I) (g : Bar F (P++V++S) p J)
    (hp : p ≤ V.length) (a : I.start ≤ P.length) (b : P.length+p ≤ I.stop)
    (c : J.start ≤ P.length) (d : P.length+p ≤ J.stop) :
    I.start = J.start := by
  obtain ⟨_,x,hx,px,rx⟩ := h
  obtain ⟨_,y,hy,py,ry⟩ := g
  have same : SamePrefix (P++V++R) (P++V++S) (P.length+V.length) := by
    intro i hi
    have hi' : i < (P++V).length := by rw [List.length_append];omega
    rw [List.getElem?_append_left hi',List.getElem?_append_left hi']
  have matchxy : Match x y P.length p := by
    intro i hi hj
    exact Option.some.inj ((rx.at_pos i (by omega) (by omega)).symm.trans
      ((same i (by omega)).trans (ry.at_pos i (by omega) (by omega))))
  have eq := eq_of_one matchxy (px.trans py.symm) px.le
  subst y
  rcases lt_trichotomy I.start J.start with lt|e|gt
  · exact (ry.left (J.start-1) (by omega)
      ((same _ (by omega)).symm.trans (rx.at_pos _ (by omega) (by omega)))).elim
  · exact e
  · exact (rx.left (I.start-1) (by omega)
      ((same _ (by omega)).trans (ry.at_pos _ (by omega) (by omega)))).elim

theorem same_period_prefix {a a' U U' S S' : Wd m} (hn : 1 ≤ n)
    (x : U++S = (List.replicate n a).flatten)
    (y : U'++S' = (List.replicate n a').flatten)
    (pa : a.length = p) (pb : a'.length = p)
    (long : 10*p ≤ U.length) (pre : U.take (10*p) = U'.take (10*p)) : a = a' := by
  have pr (b : Wd m) : b <+: (List.replicate n b).flatten := by
    simpa using S41.pow_prefix_pow b hn
  have one : a <+: U.take (10*p) :=
    List.prefix_of_prefix_length_le (pr a) ((List.take_prefix _ U).trans ⟨S,x⟩)
      (by rw [List.length_take];omega)
  have two : a' <+: U.take (10*p) :=
    List.prefix_of_prefix_length_le (pr a')
      ((show U.take (10*p) <+: U' by rw [pre]; exact List.take_prefix _ _).trans ⟨S',y⟩)
      (by rw [List.length_take];omega)
  exact (List.prefix_of_prefix_length_le one two (by omega)).eq_of_length (by omega)

theorem Side.fixed_start10 (h : Side T D p A B I J) (g : Side T D p C E K M)
    (sel : D.Rel = Selection.nextRel T k) (st : I.start = K.start)
    (pre : A.take (I.start+10*p) = C.take (K.start+10*p)) :
    J.start = M.start := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := h;exact r.pos
  have j := (h.bars sel hn).2
  have t := (g.bars sel hn).2
  have cb := h.can
  have ce := g.can
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,pa,rfl,rfl,l,x,u,y⟩ := h
  obtain ⟨L',U',R',a',S',X',G',Y',r',w',pa',rfl,rfl,l',x',u',y'⟩ := g
  have ub := r.large
  have ub' := r'.large
  rw [l,l',List.append_assoc,List.append_assoc,List.take_length_add_append,
    List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre (by omega)
  have hphase := same_period_prefix hn r.eq r'.eq pa.symm pa'.symm (by omega) same
  subst a'
  obtain ⟨P,Q,b,out,le,hP⟩ := r.anchor sel w
  obtain ⟨P',Q',b',out',le',hP'⟩ := r'.anchor sel w'
  rw [b] at cb j
  rw [b'] at ce t
  have inv := r.root.inverse le_rfl
  have mark : Marker T k (ten (invRev a)) := ⟨_,inv.prim,inv.red,inv.fresh,rfl⟩
  have sameP := fixed_prefix T le_rfl mark cb ce (hP.trans hP'.symm)
  subst P'
  exact j.shared t (by rw [ten_size];omega) (by omega) (by unfold Span.stop;omega)
    (by omega) (by unfold Span.stop;omega)

theorem Side.fixed_start (h : Side T D p A B I J) (g : Side T D p C E K M)
    (sel : D.Rel = Selection.nextRel T k) (st : I.start = K.start)
    (pre : A.take (I.start+11*p) = C.take (K.start+11*p)) :
    J.start = M.start := by
  apply h.fixed_start10 g sel st
  have eq := congrArg (fun W => List.take (I.start+10*p) W) pre
  simp only [List.take_take, Nat.min_eq_left (by omega : I.start+10*p ≤ I.start+11*p),
    Nat.min_eq_left (by omega : I.start+10*p ≤ K.start+11*p)] at eq
  rwa [←st]

variable {I' J' K' M' : Span}

theorem Side.parallel (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C E K K') (bigLeft : 32*p ≤ I.width)
    (lenLeft : I.start = K.start) : I'.start = K'.start :=
  left.fixed_start left' sel lenLeft (left.keep right sel ord left' bigLeft lenLeft)
theorem Side.parallel_right (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (right' : Side T D q B E M M') (bigRight : 32*q ≤ J.width)
    (lenRight : A.length-J.stop = B.length-M.stop) :
    C.length-J'.stop = E.length-M'.stop := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,r,_⟩ := left;exact r.pos
  have i := (left.bars sel hn).1
  have j := (right.bars sel hn).1
  have lt := i.order j ord
  have sz := j.bound
  exact (right.mirror sel).parallel (left.mirror sel) sel
    (by simp only [Span.reflect];omega) (right'.mirror sel) bigRight lenRight

end Burnside253.Paths.Square
