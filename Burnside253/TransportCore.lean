-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackBridge
import Burnside253.VertexSeed

/-! Transport across two old-rank splice positions. The two ten-copy
blocks may overlap. In particular no quantitative separation from the
turn at the centre is needed. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k s t s' t' u v q d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {W A B C E L R X Y : Wd m} {hn : 1 ≤ n} {I J : Span}
local notation "cv" => T.toTower.cls k

/-- Half-open interval with absolute endpoints. -/
def part (W : Wd m) (s t : ℕ) := (W.drop s).take (t-s)

theorem size (b : t ≤ W.length) : (part W s t).length = t-s := by
  rw [part,List.length_take,List.length_drop,Nat.min_eq_left (by omega)]

theorem join (W : Wd m) (le : s ≤ t) :
    W.take s ++ part W s t ++ W.drop t = W := by
  rw [part,List.take_drop,Nat.add_sub_of_le le]
  have eq := List.take_append_drop s (W.take t)
  rw [List.take_take,Nat.min_eq_left le] at eq
  rw [eq,List.take_append_drop]

theorem take_eq (W : Wd m) (le : s ≤ u) (hi : u ≤ t) :
    W.take u = W.take s ++ (part W s t).take (u-s) := by
  rw [part,List.take_take,Nat.min_eq_left (by omega),List.take_drop,Nat.add_sub_of_le le]
  simpa only [List.take_take,Nat.min_eq_left le] using (List.take_append_drop s (W.take u)).symm

theorem phase_eq (W : Wd m) (le : s ≤ u) (hi : u+q ≤ t) :
    (W.drop u).take q = ((part W s t).drop (u-s)).take q := by
  rw [part,List.drop_take,List.drop_drop,Nat.add_sub_of_le le,List.take_take,
    Nat.min_eq_left (by omega)]

theorem reflect (le : s ≤ t) (hi : t ≤ W.length) :
    part (invRev W) (W.length-t) (W.length-s) = invRev (part W s t) := by
  have e := congrArg invRev (join W le)
  rw [FreeGroup.invRev_append,FreeGroup.invRev_append,← List.append_assoc] at e
  have left : (invRev (W.drop t)).length = W.length-t := by
    rw [FreeGroup.invRev_length,List.length_drop]
  have mid : (invRev (part W s t)).length = W.length-s-(W.length-t) := by
    rw [FreeGroup.invRev_length,size hi]; omega
  rw [part,← e,List.append_assoc,← mid,← left,List.drop_left,List.take_left]

theorem prefixes (w : W ∈ T.Can k) (le : s ≤ t) (b : t ≤ W.length)
    (h : u ≤ t-s) (h' : v ≤ t-s)
    (same : cv ((part W s t).take u) = cv ((part W s t).take v)) : u = v := by
  have rel : cv (W.take (s+u)) = cv (W.take (s+v)) := by
    rw [take_eq W (Nat.le_add_right _ _) (by omega : s+u ≤ t),
      take_eq W (Nat.le_add_right _ _) (by omega : s+v ≤ t),
      Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,
      T.toTower.cls_append,T.toTower.cls_append,same]
  exact Nat.add_left_cancel (canonical_simple T le_rfl w _ _ (by omega : s+u ≤ W.length)
    (by omega : s+v ≤ W.length) ((T.toTower.cls_eq_iff le_rfl).mp rel))

/-- Replace the left exterior, then the right. This works even if the
right gate starts before the left gate has ended. -/
theorem splice (hx : Marker T k X) (hy : Marker T k Y)
    (xa : X <+: A) (xb : X <+: B) (ya : Y <:+ A) (yb : Y <:+ B)
    {L' R' : Wd m} (ca : L++A++R ∈ T.Can k) (cb : L'++B++R' ∈ T.Can k) :
    L++B++R ∈ T.Can k := by
  have first : L++B++R' ∈ T.Can k := by
    obtain ⟨P,e⟩ := xa
    obtain ⟨Q,f⟩ := xb
    rw [← e] at ca
    rw [← f] at cb ⊢
    simp only [List.append_assoc] at ca cb ⊢
    simpa only [List.append_assoc] using splice_marker T le_rfl hx
      (L₁:=L) (L₂:=L') (R₁:=P++R) (R₂:=Q++R')
      (by simpa only [List.append_assoc] using ca) (by simpa only [List.append_assoc] using cb)
  obtain ⟨P,e⟩ := ya
  obtain ⟨Q,f⟩ := yb
  rw [← e,← List.append_assoc L] at ca
  rw [← f,← List.append_assoc L] at first ⊢
  exact splice_marker T le_rfl hy first ca

private theorem front_mark (bar : Bar (nextRoots T hn) A q I)
    (front : Front q d A B I J) (room : 6*q+d ≤ I.width)
    (ha : I.start+10*q ≤ t) (hb : J.start+10*q ≤ t') :
    A.take I.start = B.take I.start ∧
    ∃ a, Selection.Root T k a ∧ ten a <+: part A I.start t ∧ ten a <+: part B I.start t' := by
  obtain ⟨L,a,R,root,per,len,eq⟩ := Bridge.block (d:=0) (e:=0) bar (by have := bar.large;omega)
  rw [Nat.add_zero] at len
  let X := ten a
  have lx : X.length = 10*q := by unfold X ten;rw [length_flatten_replicate,per]
  have copy := front.take11 (by omega)
  rw [← front.same] at copy
  have take (u : ℕ) (le : u ≤ I.start+10*q) : A.take u = B.take u := by
    have h := congrArg (List.take u) copy
    simpa only [List.take_take,Nat.min_eq_left le] using h
  have start : (A.drop I.start).take (10*q) = X := by
    change A = L++X++R at eq
    rw [eq,← len,List.append_assoc,List.drop_left,← lx,List.take_left]
  have start' : (B.drop I.start).take (10*q) = X := by
    rw [List.take_drop,← take _ (by omega),← List.take_drop,start]
  refine ⟨take _ (by omega),a,root,?_,?_⟩
  · change X <+: _
    apply List.prefix_iff_eq_take.mpr
    rw [part,lx,List.take_take,Nat.min_eq_left (by omega),start]
  · have := front.same
    change X <+: _
    apply List.prefix_iff_eq_take.mpr
    rw [part,lx,List.take_take,Nat.min_eq_left (by omega),start']



private theorem revtake (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

private theorem revprefix (h : X <+: invRev W) : invRev X <:+ W := by
  obtain ⟨Q,h⟩ := h
  exact ⟨invRev Q,by rw [← FreeGroup.invRev_append,h,FreeGroup.invRev_invRev]⟩

private theorem back_mark {D : RankData m} (sel : D.Rel = Selection.nextRel T k)
    (bar : Bar (nextRoots T hn) A q I) (bar' : Bar (nextRoots T hn) B q J)
    (back : Back q d A B I J) (room : 6*q+d ≤ I.width)
    (ha : s+10*q ≤ I.stop) (hb : s+10*q ≤ J.stop) :
    A.drop I.stop = B.drop J.stop ∧
    ∃ Y, Marker T k Y ∧ Y <:+ part A s I.stop ∧ Y <:+ part B s J.stop := by
  have ba := bar.bound
  have bb := bar'.bound
  have marks := front_mark (t:=A.length-s) (t':=B.length-s)
    (bar.mirror sel) back room (by simp only [Span.reflect];omega) (by simp only [Span.reflect];omega)
  have eq : A.length-I.stop = B.length-J.stop := Front.same back
  simp only [Span.reflect] at marks
  obtain ⟨first,a,root,pa,pb⟩ := marks
  rw [revtake,eq,revtake] at first
  rw [reflect (by omega) ba] at pa
  rw [eq,reflect (by omega) bb] at pb
  have rt := root.inverse le_rfl
  refine ⟨by simpa only [FreeGroup.invRev_invRev] using congrArg invRev first,
    invRev (ten a),⟨_,rt.prim,rt.red,rt.fresh,?_⟩,revprefix pa,revprefix pb⟩
  exact S41.invRev_pow _ _

/-- The two candidate interiors are old-rank canonical in their given
outer contexts and they share the two endpoint gates. -/
structure Gates (T : TowerFull m n 10 0 (k : ℕ∞)) (A B : Wd m) (s t u : ℕ) : Prop where
  pre : A.take s = B.take s
  suf : A.drop t = B.drop u
  left : ∃ X, Marker T k X ∧ X <+: part A s t ∧ X <+: part B s u
  right : ∃ Y, Marker T k Y ∧ Y <:+ part A s t ∧ Y <:+ part B s u

theorem gates {D : RankData m} {I' J' : Span} {q' e : ℕ}
    (sel : D.Rel = Selection.nextRel T k)
    (left : Bar (nextRoots T hn) A q I) (right : Bar (nextRoots T hn) A q' J)
    (left' : Bar (nextRoots T hn) B q I') (right' : Bar (nextRoots T hn) B q' J')
    (ord : I.start < J.start) (ord' : I'.start < J'.start)
    (front : Front q d A B I I') (back : Back q' e A B J J')
    (room : 6*q+d ≤ I.width) (room' : 6*q'+e ≤ J.width) :
    Gates T A B I.start J.stop J'.stop := by
  have x := left.order right ord
  have y := left'.order right' ord'
  have st := front.same
  have := left.large
  have := right.large
  obtain ⟨pr,a,ha,old,now⟩ := front_mark (t:=J.stop) (t':=J'.stop) left front room
    (by unfold Span.stop at *; omega) (by have := left'.1;unfold Span.stop at *;omega)
  obtain ⟨sf,b,hb,last,fin⟩ := back_mark (s:=I.start) sel right right' back room'
    (by unfold Span.stop;omega) (by have := right'.1;unfold Span.stop;omega)
  exact ⟨pr,sf,⟨ten a,⟨_,ha.prim,ha.red,ha.fresh,rfl⟩,old,now⟩,b,hb,last,fin⟩

end Burnside253.Paths.Track.Transport

