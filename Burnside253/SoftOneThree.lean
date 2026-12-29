import Burnside253.SoftOneExact
-- SPDX-License-Identifier: GPL-3.0-only

/-! Three consecutive complete marks in the visible middle. Each
free part forces its next cut before the end of the next mark, and
the periodic part alone cannot span two consecutive marks. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

structure ThreeMiddle (mark : CyclicMark T one W a P Q i) (O Y : Config m)
    (F G U M V : Wd m) (c s d : ℕ) : Prop where
  sl : GridSlice O.w Y.w c s d
  word : O.w=U++M++V
  eq : Y.w=F++ten W++G
  hw : Primitive W
  st : Stream12 T one W
  lo : F.length ≤ c
  hi : d ≤ F.length+10*W.length
  start : s ≤ U.length
  stop : s+(d-c) ≤ U.length+M.length
  count : 3 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d

/-- Positions are in the source. The three cells are those indexed
by t, t+1 and t+2 in the target. -/
structure MiddleSplits (H : Grid) (c s d t l r : ℕ) : Prop where
  first : c ≤ H.lo t
  last : H.hi (t+2) ≤ d
  left : s+(H.lo t-c) < l ∧ l < s+(H.hi t-c)
  middle : l < s+(H.lo (t+1)-c) ∧ s+(H.hi (t+1)-c) < r
  right : s+(H.lo (t+2)-c) < r ∧ r < s+(H.hi (t+2)-c)

namespace ThreeMiddle
variable (h : ThreeMiddle mark O Y F G U M V c s d)
include h

theorem oneWindow : OneWindow T one U M V :=
  ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,h.sl,h.word,h.eq,h.hw,h.st,h.lo,h.hi,h.start,h.stop,
    le_trans (by decide) h.count,.inr h.count⟩

theorem where_three :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    t+2 < H.size ∧ c ≤ H.lo t ∧ H.hi (t+2) ≤ d ∧ U.length ≤ s+(H.lo t-c) := by
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  have num : 3 ≤ H.whole z d := h.count
  unfold Grid.whole at num
  obtain ⟨_,early,_⟩ := (H.contains_iff (a:=z) (b:=d) (i:=H.starts z)).mpr ⟨le_rfl,by omega⟩
  have fit := H.ends_spec.mp (show H.starts z+2 < H.ends d by omega)
  exact ⟨fit.1,(Nat.le_add_right _ _).trans early,fit.2,
    by change U.length ≤ s+(H.lo (H.starts z)-c);unfold z at early ⊢;omega⟩

theorem not_periodic : ¬SoftFraction T M := by
  intro frac
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨_,front,back,start⟩ := h.where_three
  have f₁ : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have f₂ : H.lo (t+2) ≤ H.hi (t+2) := Nat.le_add_right _ _
  have off := h.sl.frac_piece mark h.eq h.word h.hw h.hi frac front
    (f₁.trans (f₂.trans back)) start
  have stop := h.stop
  change U.length+M.length < s+(H.hi (t+1)-c) at off
  change H.hi (t+2) ≤ d at back
  omega

theorem between (mid : M=D++J++K) (fd : Sec72.Free (nextRoots T one).set 10 D)
    (fk : Sec72.Free (nextRoots T one).set 10 K) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    (U++D).length < s+(H.hi t-c) ∧ s+(H.lo (t+2)-c) < (U++D++J).length := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨ok,front,back,start⟩ := h.where_three
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have pos := h.sl.free_piece (L:=U) (R:=J++K++V) (j:=t) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fd
    (lt_trans (show t < t+2 by omega) ok) front
    (nxt.trans ((bound _).trans (nxt'.trans ((bound _).trans back)))) start
  refine ⟨by rw [List.length_append];exact pos,?_⟩
  by_contra! bad
  have endp := h.sl.free_piece (L:=U++D++J) (R:=V) (j:=t+2) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fk ok
    (front.trans ((bound _).trans (nxt.trans ((bound _).trans nxt')))) back bad
  have stop := h.stop
  rw [mid] at stop
  change _ < s+(H.hi (t+2)-c) at endp
  change H.hi (t+2) ≤ d at back
  simp only [List.length_append] at stop endp
  omega

theorem not_threeFree : ¬ ThreeFree T one M := by
  rintro ⟨D,J,K,mid,fd,fj,fk⟩
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨ok,front,back,_⟩ := h.where_three
  obtain ⟨first,last⟩ := h.between mid fd fk
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have endp := h.sl.free_piece (L:=U++D) (R:=K++V) (j:=t+1) mark h.eq
    (by simp only [h.word,mid,List.append_assoc]) fj
    (lt_trans (by exact Nat.lt_succ_self _) ok) (front.trans ((bound _).trans nxt))
    (nxt'.trans ((bound _).trans back))
    (first.le.trans (Nat.add_le_add_left (Nat.sub_le_sub_right nxt _) _))
  have le := (Nat.add_le_add_left (Nat.sub_le_sub_right nxt' c) s).trans last.le
  rw [List.length_append] at le
  exact endp.not_ge le

theorem split_periodic (mid : M=D++J++K) (fd : Sec72.Free (nextRoots T one).set 10 D)
    (fk : Sec72.Free (nextRoots T one).set 10 K) (root : Selection.Root T k b)
    (fr : FracPower b J) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    MiddleSplits H c s d t (U++D).length (U++D++J).length ∧
      J.length < 12*b.length := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨_,front,back,_⟩ := h.where_three
  obtain ⟨first,last⟩ := h.between mid fd fk
  change c ≤ H.lo t at front
  change H.hi (t+2) ≤ d at back
  change (U++D).length < s+(H.hi t-c) at first
  change s+(H.lo (t+2)-c) < (U++D++J).length at last
  have nxt : H.hi t ≤ H.lo (t+1) := next_cell H t
  have nxt' : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have bound (r : ℕ) : H.lo r ≤ H.hi r := Nat.le_add_right ..
  have left : (U++D).length < s+(H.lo (t+1)-c) :=
    lt_of_lt_of_le first (Nat.add_le_add_left (Nat.sub_le_sub_right nxt _) _)
  have right : s+(H.hi (t+1)-c) < (U++D++J).length :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le_sub_right nxt' _) _) last
  have wj : O.w = U++D++J++(K++V) := by simp only [h.word,mid,List.append_assoc]
  have hi := h.sl.frac_piece (j:=t+1) mark h.eq wj h.hw h.hi (.inr ⟨_,root,fr⟩)
    (front.trans ((bound _).trans nxt)) back left.le
  rw [←List.length_append] at hi
  change (U++D++J).length < s+(H.hi (t+2)-c) at hi
  have lo : s+(H.lo t-c) < (U++D).length := by
    by_contra! f
    have endp := h.sl.frac_piece (j:=t) mark h.eq wj h.hw h.hi (.inr ⟨_,root,fr⟩)
      front (nxt'.trans ((bound _).trans back)) f
    rw [←List.length_append] at endp
    exact endp.not_ge right.le
  refine ⟨⟨front,back,⟨lo,first⟩,⟨left,right⟩,⟨last,hi⟩⟩,?_⟩
  obtain ⟨v,rd⟩ := (frac_iff root.prim (U++D) J (K++V)).mp fr
  rw [←wj] at rd
  have cx : (nextRoots T one).family.current (lineOf b root.prim v) := ⟨_,root,v,rfl⟩
  rw [List.length_append] at hi
  obtain ⟨y,cy,per,read⟩ := h.sl.transfer cx rd (by omega) (by omega)
  have := h.lo
  have := h.hi
  have short := stream_short (c:=12) (Stream12.short h.st) h.eq cy read (by omega) (by omega)
  change y.p = b.length at per
  omega

end ThreeMiddle
end Burnside253.Paths.Track
