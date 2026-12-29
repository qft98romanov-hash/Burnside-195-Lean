-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DiamondAuto
import Burnside253.SpanRun

/-! # Two ordered turns expressed in span coordinates -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C X Y : Wd m} {I I' J J' K K' M M' : Span}

theorem Side.diamond (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C Y K K') (right' : Side T D q B X M M')
    (bigLeft : 32*p ≤ I.width) (bigRight : 32*q ≤ J.width)
    (lenLeft : I.start = K.start) (lenRight : A.length-J.stop = B.length-M.stop) :
    X = Y := by
  obtain ⟨L,U,R,a,S,_,_,_,l,g,pa,ea,eb,st,_,wd,_⟩ := left
  obtain ⟨P,V,Q,b,W,_,_,_,r,h,qb,ea',ec,sj,_,wj,_⟩ := right
  obtain ⟨L',U',R',a',S',_,_,_,l',g',_,ec',ey,sk,_,_,_⟩ := left'
  obtain ⟨P',V',Q',b',W',_,_,_,r',h',_,eb',ex,sm,_,wm,_⟩ := right'
  rw [ex,ey,← h'.result,← g'.result]
  refine l.diamond_auto r sel (ea.symm.trans ea') (by omega) l' r'
    (g.result.trans (eb.symm.trans eb')) (h.result.trans (ec.symm.trans ec'))
    (by omega) (by omega) (by omega) ?_
  simp only [Span.stop,ea',eb',sj,wj,sm,wm,List.length_append] at lenRight
  omega

theorem Side.keep (left : Side T D p A B I I') (right : Side T D q A C J J')
    (sel : D.Rel = Selection.nextRel T k) (ord : I.start < J.start)
    (left' : Side T D p C Y K K') (bigLeft : 32*p ≤ I.width)
    (lenLeft : I.start = K.start) :
    A.take (I.start+11*p) = C.take (K.start+11*p) := by
  obtain ⟨L,U,R,a,S,_,_,_,l,_,pa,ea,_,st,_,wd,_⟩ := left
  obtain ⟨P,V,Q,b,W,_,_,_,r,h,_,ea',ec,sj,_,_,_⟩ := right
  obtain ⟨L',U',R',a',S',_,_,_,l',_,pa',ec',_,sk,_,_,_⟩ := left'
  obtain ⟨e,keep⟩ := Diamond.keep_start l r sel (ea.symm.trans ea') (by omega) l'
    (h.result.trans (ec.symm.trans ec')) (by omega) (by omega)
  have size := keep.length_le
  rw [List.length_take] at size
  have eq := List.prefix_iff_eq_take.mp keep
  rw [List.length_take,Nat.min_eq_left (by omega)] at eq
  rw [ea,ec',st,sk,pa,List.append_assoc,List.append_assoc,
    List.take_length_add_append,List.take_length_add_append,
    List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega),eq,e]

end Burnside253.Paths.Square
