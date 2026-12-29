-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SpanRun
import Burnside253.Carry31

/-! Carrying a bar along a side of a two-mark square. The unchanged
end is measured from the left for a left neighbour and from the right
for a right neighbour. Both directions produce the actual witness for
the neighbour relation used by a sheet. -/

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B : Wd m} {I J I' J' : Span} {hn : 1 ≤ n}

/-- Carry a left bar along a turn of the bar on its right. The common
absolute phase and the two runs witness `Neighbors` directly. -/
theorem Side.carry (ed : Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A p I) (lt : I.start < J.start)
    (big : 32*p ≤ I.width) :
    ∃ K, Bar (nextRoots T hn) B p K ∧ I.start = K.start ∧ K.start < J'.start ∧
      I.width < K.width+21*p ∧ K.width < I.width+21*p ∧
      Neighbors T D hn p q I.width K.width := by
  have early := old.order (ed.bars sel hn).1 lt
  obtain ⟨L,U,R,a,S,X,G,Y,ready,corr,rfl,rfl,rfl,st,st',wd,_⟩ := ed
  obtain ⟨y,z,l,c,d,_,change,run,hc,_,hd⟩ := ready.left_change_plus sel corr
  obtain ⟨_,x,cx,rfl,read⟩ := old
  rw [st] at lt
  change I.stop < J.start + J.width at early
  rw [st,wd] at early
  have long : I.start + 32*x.p ≤ I.stop := Nat.add_le_add_left big _
  obtain ⟨f,carried,lo,_,stay,loss,gain⟩ := change.carry_order read cx lt early long run hc hd
  let K : Span := ⟨I.start,f-I.start⟩
  have stop : K.stop = f := by simp only [K,Span.stop]; omega
  have bar : Bar (nextRoots T hn) (X++G++Y) x.p K := by
    refine Bar.of_long (by dsimp only [K]; omega) cx rfl ?_
    rw [stop]; exact carried
  unfold Span.stop at loss gain
  refine ⟨K,bar,rfl,lo.trans_eq st'.symm,by dsimp only [K]; omega,by dsimp only [K]; omega,?_⟩
  refine .inr ⟨L,U,R,a,S,X,G,Y,x,I.start,I.stop,f,ready,corr,rfl,cx,rfl,read,lt,early,
    by omega,carried,.inl ⟨?_,?_⟩⟩
  · unfold Span.stop; omega
  · dsimp only [K]; omega

/-- Reflect the whole turn, carry, and reflect the result back.
The untouched coordinate is the distance to the end of the word. -/
theorem Side.carryRight (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (old : Bar (nextRoots T hn) A q J) (lt : I.start < J.start)
    (big : 32*q ≤ J.width) :
    ∃ K, Bar (nextRoots T hn) B q K ∧ A.length-J.stop = B.length-K.stop ∧
      I'.start < K.start ∧ J.width < K.width+21*q ∧ K.width < J.width+21*q ∧
      Neighbors T D hn q p J.width K.width := by
  obtain ⟨before,after⟩ := ed.bars sel hn
  have lt' : (J.reflect A.length).start < (I.reflect A.length).start := by
    have := before.order old lt
    have := old.bound
    simp only [Span.reflect]; omega
  obtain ⟨M,bar,same,ord,loss,gain,near⟩ :=
    (ed.mirror sel).carry sel (old.mirror sel) lt' big
  have back := bar.mirror sel
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at back
  have e := bar.order (after.mirror sel) ord
  have bound := bar.bound
  rw [FreeGroup.invRev_length] at bound
  refine ⟨M.reflect B.length,back,?_,?_,loss,gain,near⟩
  · rw [Span.end_refl bound]
    change A.length-J.stop = M.start at same
    unfold Span.stop at bound
    omega
  · rw [Span.end_refl after.bound] at e
    simp only [Span.reflect]; omega

end Burnside253.Paths.Square
