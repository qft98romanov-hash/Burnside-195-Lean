-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Lyndon
import Burnside253.CornerLoss


/-! Measure a run by the number of periods between two clean cuts.
Changing the neighbour leaves all but the last twenty periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J K : Span}

namespace Marked

theorem reflect_lt {X : Wd m} {a b : ℕ} (h : Bar F X a I) (g : Bar F X b J) :
    (J.reflect X.length).start < (I.reflect X.length).start ↔ I.start < J.start := by
  have bound := g.bound
  simp only [Span.reflect]
  constructor
  · intro lt
    rcases lt_trichotomy I.start J.start with e|e|e
    · exact e
    · have := (h.inject g e).1
      subst I;omega
    · have := g.order h e
      omega
  · intro lt
    have := h.order g lt
    omega


theorem reroot {G : Roots (Fin m × Bool)} (h : Marked F A p I j)
    (now : Bar G A p I) : Marked G A p I j := by
  obtain ⟨x,_,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨wide,y,cy,py,ry⟩ := now
  have eq := eq_of_one (rx.common ry.toReads (l:=I.start) (r:=I.start+x.p)
    le_rfl le_rfl (by unfold Span.stop;omega) (by unfold Span.stop;omega)) py.symm (by omega)
  subst y
  exact ⟨x,cy,py,ry,a,lo,hi,clean⟩

theorem width (h : Marked F A p I j) : j*p ≤ I.width := by
  obtain ⟨_,_,_,_,a,l,u,_⟩ := h
  unfold Span.stop at u
  omega

theorem weaken (h : Marked F A p I (j+d)) : Marked F A p I j := by
  obtain ⟨x,c,e,r,a,l,u,t⟩ := h
  rw [Nat.add_mul] at u
  exact ⟨x,c,e,r,a,l,by omega,t⟩

theorem of_long (bar : Bar F A p I) (long : (j+1)*p ≤ I.width) :
    Marked F A p I j := by
  obtain ⟨_,x,cx,rfl,r⟩ := bar
  obtain ⟨a,lo,hi,clean⟩ := x.exists_clean_at I.start
  rw [Nat.succ_mul] at long
  exact ⟨x,cx,rfl,r,a,lo,by unfold Span.stop;omega,clean⟩

theorem mirror (h : Marked F A p I j) (big : 2 ≤ j)
    (rev : Bar F (invRev A) p (I.reflect A.length)) :
    Marked F (invRev A) p (I.reflect A.length) j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := rev
  have fit := rx.bound
  have size := Nat.mul_le_mul_right x.p big
  let c := a+x.p
  let r := A.length-c
  have cc : x.clean c := (x.clean_add _).mpr clean
  have clean' : y.clean r := by
    intro d hd lt sq
    have equal (i : ℕ) (l : r-x.p ≤ i) (u : i < r+x.p) :
        some (y.letter i) = (A[A.length-1-i]?).map (fun g => (g.1,!g.2)) := by
      rw [←ry.at_pos i (by unfold r c at *;simp only [Span.reflect];omega)
        (by rw [Span.end_refl fit];unfold r c at *;omega)]
      unfold FreeGroup.invRev
      rw [List.getElem?_reverse (by rw [List.length_map];unfold r c at *;omega),
        List.length_map,List.getElem?_map]
    apply cc d hd (by omega)
    intro i il
    have sp := sq (d-1-i) (by omega)
    have le : d ≤ r := by unfold r c;omega
    rw [show r+y.p+(d-1-i)-d = r-1-i+y.p by omega, y.periodic] at sp
    have cmp := congrArg some sp
    rw [equal (r-1-i) (by omega) (by omega),equal (r+(d-1-i)) (by omega) (by omega),
      show A.length-1-(r-1-i) = c+i by unfold r c;omega,
      show A.length-1-(r+(d-1-i)) = c+i-d by unfold r c;omega,
      rx.at_pos _ (by unfold c;omega) (by unfold c;omega),
      rx.at_pos _ (by unfold c;omega) (by unfold c;omega)] at cmp
    rw [show c+x.p+i-d = c+i-d+x.p by unfold c;omega, x.periodic]
    simp at cmp
    exact Prod.ext cmp.1.symm cmp.2.symm
  let b := A.length-(a+j*x.p)
  refine ⟨y,cy,py,ry,b,?_,?_,?_⟩
  · simp only [Span.reflect,b];omega
  · rw [Span.end_refl fit];unfold b;omega
  · have eq : r = b+(j-1)*y.p := by
      rw [py, Nat.sub_mul,one_mul]
      unfold r c b
      omega
    rw [eq] at clean'
    exact (y.clean_mul _ _).mp clean'

theorem unmirror (bar : Bar F A p I) (big : 2 ≤ j)
    (h : Marked F (invRev A) p (I.reflect A.length) j) : Marked F A p I j := by
  have target : Bar F (invRev (invRev A)) p ((I.reflect A.length).reflect (invRev A).length) := by
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound];exact bar
  have back := h.mirror big target
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at back

theorem copy_front (h : Marked F A p I j) (now : Bar F B p K) (same : I.start = K.start)
    (full : SamePrefix A B (I.start+p)) (size : p ≤ I.width)
    (len : I.width ≤ K.width) : Marked F B p K j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  unfold Span.stop at hi
  exact ⟨x,cy,py,ry,a,by omega,by unfold Span.stop;omega,clean⟩

theorem pay17 (h : Marked F A p I (j+17)) (now : Bar F B p K) (same : I.start = K.start)
    (full : SamePrefix A B (I.start+p)) (size : p ≤ I.width)
    (len : I.width ≤ K.width+17*p) : Marked F B p K j := by
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by unfold Span.stop;omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  rw [Nat.add_mul] at hi
  unfold Span.stop at hi
  exact ⟨x,cy,py,ry,a,by omega,by unfold Span.stop;omega,clean⟩

theorem pay_front (h : Marked F A p I (j+20)) (now : Bar F B p K)
    (right : Bar F A q J) (lt : I.start < J.start)
    (same : I.start = K.start) (full : SamePrefix A B (I.start+p))
    (loss : I.width ≤ K.width+10*p+I.contact J) : Marked F B p K j := by
  have early := (show Bar F A p I by
    obtain ⟨x,c,e,r,rest⟩ := h
    have := Marked.width (show Marked F A p I (j+20) from ⟨x,c,e,r,rest⟩)
    rw [Nat.add_mul] at this
    exact Bar.of_long (by omega) c e r).order right lt
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  obtain ⟨_,z,cz,_,rz⟩ := right
  have ck := (x.clean_mul _ (j+20)).mpr clean
  have upper : a+(j+20)*x.p < J.start+10*x.p := by
    by_cases inter : J.start ≤ I.stop
    · have mt : Match x z J.start (I.contact J) :=
        rx.common rz.toReads lt.le le_rfl le_rfl early.le
      exact mt.clean_right cx cz (rx.distinct rz lt early inter)
        (by rw [Span.contact, Nat.add_sub_of_le inter];exact hi) ck
    · have := x.pos;omega
  rw [Nat.add_mul] at hi upper
  have endpos : a+j*x.p ≤ K.stop := by
    unfold Span.contact at loss
    unfold Span.stop at loss hi ⊢
    omega
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  exact ⟨x,cy,py,ry,a,by omega,endpos,clean⟩


theorem take_prefix (h : A.take (I.start+10*p) = B.take (K.start+10*p))
    (same : I.start = K.start) : SamePrefix A B (I.start+p) := by
  intro i lt
  have eq := congrArg (fun W : Wd m => W[i]?) h
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_take_of_lt (by omega)] at eq
  exact eq

theorem slide_front {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start) (keep : Front p d A B I I')
    (big : 47 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+20) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+20) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have mult := Nat.mul_le_mul_right p big
  constructor
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    apply h.pay_front after old lt keep.same (take_prefix keep.full keep.same)
    have := (before.contact old lt).1
    exact (ed.loss_left sel before after keep.same (by omega)).le
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    have gain := keep.gain
    apply h.pay_front before now lt' keep.same.symm (take_prefix keep.full.symm keep.same.symm)
    exact (ed.gain_left sel before after lt keep.same (by omega)).le

theorem slide_back {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start) (keep : Back p d A B I I')
    (big : 47 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+20) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+20) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  obtain ⟨left,right⟩ := slide_front (ed.mirror sel) sel (before.mirror sel) (after.mirror sel)
    ((Marked.reflect_lt old before).mpr lt) ((Marked.reflect_lt now after).mpr lt') keep big budget
  exact ⟨fun h => unmirror after (by omega) (left (h.mirror (by omega) (before.mirror sel))),
    fun h => unmirror before (by omega) (right (h.mirror (by omega) (after.mirror sel)))⟩

end Marked
end Burnside253.Paths.Track
