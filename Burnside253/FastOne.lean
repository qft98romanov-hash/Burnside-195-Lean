-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastThrough
import Burnside253.FastMargin

open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)
theorem wideFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    21*r.b.length < r.x.length ∧ 21*r.b.length < r.y.length := by
  have fu : FracPower r.b (r.x++r.E++r.y) := ⟨n,(show _ <+: _ from ⟨_,r.axis⟩).isInfix⟩
  have size := r.cost h
  have fl := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) left).2.infix r.px.isInfix
  have fr := (TailChart.fixed_strip35 NarrowBound.get (by omega) (NarrowBound.odd (T:=T)) right).2.infix r.yq.isInfix
  have root : r.b ∈ roots (withRoots T) n := by
    rw [←nextRoots_eq T (withRoots T) one rfl];exact r.root
  have l := fl r.b root r.x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m' := r.mid r.b root r.E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have ry := fr r.b root r.y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [List.length_append,List.length_append] at size
  rw [Nat.add_mul] at l ry
  have := Nat.mul_le_mul_right r.b.length lb
  constructor <;> omega

end TwoSeam
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i j c s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C b J K : Wd m}
    {O Y : Config m} {mark : CyclicMark T one W a P Q i}

namespace TwoSeam
variable (r : TwoSeam T X Z U M V)

theorem returningFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    ∀ z, z ≤ s+(H.lo t-c) → Protect.ReturnAt T r.P r.b X O.w z := by
  let H := mark.sheet F.length
  let t := H.starts (c+(U.length-s))
  obtain ⟨idx,front,back,_⟩ := h.where_three
  have ord : H.lo (t+2) ≤ H.hi (t+2) := Nat.le_add_right ..
  have next : H.hi (t+1) ≤ H.lo (t+2) := next_cell H (t+1)
  have first : H.lo t ≤ H.hi t := Nat.le_add_right ..
  have adj : H.hi t ≤ H.lo (t+1) := next_cell H t
  change c ≤ H.lo t at front
  change H.hi (t+2) ≤ d at back
  have fin := next.trans (ord.trans back)
  obtain ⟨split,bound⟩ := r.splits h
  obtain ⟨l,u⟩ := split.middle
  change (U++r.d₃).length < s+(H.lo (t+1)-c) at l
  change s+(H.hi (t+1)-c) < (U++r.d₃++r.J).length at u
  rw [List.length_append] at u
  obtain ⟨B,R,S,eq,sub,ready,high⟩ := Protect.readyFast lb left r.px
    ((List.prefix_append _ _).trans (List.prefix_append _ _)) r.root r.occ (i:=n) ⟨_,r.axis⟩
      (r.wideFast h lb left right).1.le
  have wideFast := (r.wideFast h lb left right).1.trans_le sub.length_le
  obtain ⟨L',A,R',corr⟩ := ready.exists_corresponding rfl
  have cls := Protect.type2_cls r.cut.triD r.cut.hL
  have pow : r.d₂++r.J <+: invRev (List.replicate n r.b).flatten :=
    ⟨r.e₁++invRev (r.x++r.E++r.y),by rw [r.power,List.append_assoc _ r.e₁]⟩
  have old : O.w ∈ T.Can k := by
    have v := r.cut.hres
    change (setData T (withRoots T)).can k _ = _ at v
    rw [setData_can_of_le T (withRoots T) le_rfl] at v
    have word : O.w = U++r.d₃++r.J++r.e₃++V := by
      simp only [h.word,r.parts,List.append_assoc]
    rw [word,←v]
    exact T.toTower.can_mem _ le_rfl _
  have pre : U++r.d₃++r.J <+: O.w :=
    ⟨r.e₃++V,by simp only [h.word,r.parts,List.append_assoc]⟩
  have short : r.d₂.length+r.J.length+B.length+10*r.b.length ≤ n*r.b.length := by
    have := (r.lengths one).1
    have := Nat.mul_le_mul_right r.b.length lb
    rw [Nat.add_mul] at high
    omega
  obtain ⟨I,mi,suf⟩ := Protect.end_marker mark
  have late := Protect.end_gate (j:=t+1) h.sl mark h.eq (Nat.lt_trans (Nat.lt_succ_self _) idx)
    (front.trans (first.trans adj)) fin
  have reach : O.w.take (s+(H.hi (t+1)-c)) <+: L'++A := by
    apply Protect.through ready corr old pre cls pow short mi (suf.trans late) _ u.le
    have width : H.width=P.length := (mark.cells h.eq).width
    have := suf.length_le
    change (U++r.d₃).length+I.length ≤ s+(H.hi (t+1)-c)
    unfold Grid.hi
    omega
  have stop := Protect.image_late (j:=t) ready corr h.sl mark h.hw h.eq h.hi front fin reach
  change s+(H.lo t-c) < L'.length at stop
  intro _ _ z hz
  change z ≤ s+(H.lo t-c) at hz
  have le := hz.trans stop.le
  refine ⟨_,_,_,_,_,_,eq,(le_trans (by omega) wideFast.le),high,ready,corr,?_,le⟩
  have ord' : H.lo (t+1) ≤ H.hi (t+1) := Nat.le_add_right ..
  have fit := h.sl.oldBound
  have slim : z ≤ (O.w.take (s+(H.hi (t+1)-c))).length := by
    rw [List.length_take];omega
  obtain ⟨D,de⟩ := reach
  rw [←List.take_append_of_le_length (l₂:=A) le,←de,List.take_append_of_le_length slim,
    List.take_take,Nat.min_eq_left (by omega)]

end TwoSeam


theorem ThreeMiddle.beforeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : ThreeMiddle mark O Y F G U M V c s d)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V) :
    let H := mark.sheet F.length
    let t := H.starts (c+(U.length-s))
    ∃ D b, Sec72.Free (nextRoots T one).set 10 D ∧
      ∀ z, z ≤ s+(H.lo t-c) → Protect.ReturnAt T (U++D) b X O.w z := by
  obtain ⟨r⟩ := h.type2 shape
  refine ⟨r.d₁,r.b,soft_side ⟨_,_,_,r.cut.triD,.inl rfl⟩,?_⟩
  rw [←r.cut.hL]
  exact r.returningFast h lb left right

end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain entry live State)
open Windows.Terminal (endOK back delta)
open Square (Bar Span)
variable {m n k i j N s t u v q c d π l r b e L c' π' f : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n}
    {O Y O' Y' : Config m} {p p' : ℕ → ℕ} {A B : Chain} {x : State}
    {g : Cube T (withRoots T) one N p O}
    {P Q a W F G X Z U M V R D : Wd m} {H H' : Grid}
    {mark : CyclicMark T one W a P Q i}
variable {b' : ℕ}


theorem Room.chosenFast [NarrowBound T] {A₁ A₂ : Prop} (h : Room H H' L c c' d e b b' A₁ A₂)
    (num : H.whole d (L-e)=3) :
    H.ends b+3 ≤ H.starts d ∨ H'.ends b'+3 ≤ H'.starts e := by
  have := h.total
  have := h.reverse.space
  rw [h.mirror.middle (by omega)] at num
  omega

theorem ThreeMiddle.chosenFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T]
    (h : ThreeMiddle mark (plain D) (plain R) F G U M V c π L)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V)
    (account : Tally mark F X U D R c π l d b)
    (early : d < l) (no : ¬ArmReader T one X U)
    (cut : d=c+(U.length-π)) (chosenFast : (mark.sheet F.length).ends b+3 ≤ (mark.sheet F.length).starts d) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π L d b := by
  let H := mark.sheet F.length
  have base : H.starts c ≤ H.ends b+2 := account.result.base
  have small : H.ends d ≤ H.ends b+2 := account.result.small ⟨early,no⟩
  change H.ends b+3 ≤ H.starts d at chosenFast
  have adj := H.starts_le_ends_add_one d
  have pos : π < U.length := by
    by_contra! bad
    have eq : d = c := by omega
    rw [eq] at chosenFast
    omega
  have full : H.ends d = H.ends b+2 := by omega
  have jump : H.starts d = H.ends d+1 := by omega
  have num := h.count
  rw [←cut] at num
  change 3 ≤ H.whole d L at num
  unfold Grid.whole at num
  obtain ⟨idx,last⟩ := H.ends_spec.mp (show H.ends d+3 < H.ends L by omega)
  obtain ⟨lo,first,_⟩ := (H.contains_iff (a:=c) (b:=L) (i:=H.ends d)).mpr ⟨by omega,by omega⟩
  have start := (H.starts_spec.mp (show H.ends d < H.starts d by omega)).2
  have stop : d < H.hi (H.ends d) := lt_of_not_ge fun bad =>
    Nat.lt_irrefl _ (H.ends_spec.mpr ⟨lo,bad⟩)
  have within : c ≤ L := h.sl.order
  refine ⟨cut,pos,no,⟨start,stop⟩,idx,first,last,
    account.receive h.eq (within.trans h.hi) early no full,?_,?_⟩
  · intro u v mk past
    have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) h.sl h.st h.eq h.lo h.hi mk past
    obtain ⟨z,hit,rfl,rfl⟩ := mk
    have data := Marks.mem_iff.mp hit
    apply lt_of_not_ge
    intro bad
    have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
      (Nat.le_add_right _ _).trans ((next_cell H _).trans
        ((Nat.le_add_right _ _).trans (next_cell H _)))
    exact h.sl.soft_blocked (j:=H.ends d+2) mark h.hw h.eq h.hi (first.trans more)
      last data.current data.run.toReads bad
      ((Nat.add_le_add_left (Nat.sub_le_sub_right last _) _).trans late.le)
  obtain ⟨K,a,free,back⟩ := h.beforeFast lb left right shape
  refine ⟨K,a,free,back _ ?_⟩
  rw [←cut]
  change π+(H.hi (H.ends d)-c) ≤ π+(H.lo (H.starts d)-c)
  rw [jump]
  exact Nat.add_le_add_left (Nat.sub_le_sub_right (next_cell H _) _) _


theorem Spread.return_threeFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : ExactShape T one X Z U M V)
    (lv : LevelThree mark X Z U M V D R F G c π c' π' d e) :
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-e) d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-d) e b' := by
  obtain ⟨num,no,no',_,l,r,_⟩ := lv
  rcases h.room.chosen num with a|a
  · have pos : π < U.length := by
      by_contra! bad
      have eq : d = c := by have := h.cuts.1;omega
      rw [eq] at a
      have := h.room.first.base
      omega
    exact .inl ((l pos).chosenFast lb left right shape h.left h.room.space no h.cuts.1 a)
  have pos : π' < V.length := by
    by_contra! bad
    have eq : e = c' := by have := h.cuts.2;omega
    rw [eq] at a
    have := h.room.last.base
    omega
  exact .inr ((r pos).chosenFast lb (fixed_rev227 (by omega) right) (fixed_rev227 (by omega) left)
    shape.mirror h.right h.room.reverse.space no' (by rw [FreeGroup.invRev_length];exact h.cuts.2) a)

end Burnside253.Paths.Track

