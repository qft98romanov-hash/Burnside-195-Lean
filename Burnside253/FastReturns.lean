-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastOnly
import Burnside253.FastThrough

open Burnside253.Paths.Hub
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
open Protect
variable {c π c' π' d e l r j t b b' : ℕ} {S H J K : Wd m}
    {mark : CyclicMark T one W a P Q i}

namespace FourData

theorem thirdFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {Y : Wd m} {z : ℕ} {p : Wd m}
    (h : FourData T one D U M V e l r)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (word : D=U++M++V) (px : L++x <+: X) (yq : y++S <:+ Z)
    (fit : Fits (roots (withRoots T) n) 62 E) (rt : Selection.Root T k p)
    (pw : x++E++y <+: (List.replicate z p).flatten)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L (x++E++y) S)
    (mid : M=H++J++Y)
    (fh : Sec72.Free (nextRoots T one).set 10 H)
    (fj : Sec72.Free (nextRoots T one).set 10 J)
    (fy : Sec72.Free (nextRoots T one).set 10 Y)
    (info : H≠[] → Y≠[] → V=S ∧ Type3Info T L (x++E++y) S p U H Y) :
    AtShoulder T one X U D e := by
  have first := h.first U H (J++Y++V) (by simp only [word,mid,List.append_assoc]) fh h.start
  have last := h.last (U++H++J) Y (by simp only [word,mid,List.append_assoc]) fy
  have edge := h.edge
  have room : l < (U++H).length := by
    by_contra! bad
    have lim := h.first (U++H) J (Y++V) (by simp only [word,mid,List.append_assoc]) fj bad
    rw [List.length_append] at last;omega
  have nh : H ≠ [] := by
    intro nil
    rw [nil,List.append_nil] at room
    exact room.not_ge h.start
  have ny : Y ≠ [] := by
    intro nil
    rw [nil,List.append_nil] at mid
    have lim := h.last (U++H) J (by simp only [word,mid,List.append_assoc]) fj
    rw [List.length_append] at lim;omega
  have pr := (info nh ny).2
  obtain ⟨d₁,d₂,d₃,e₁,e₂,v₀,Y₀,K,p1,_,src,_⟩ := pr
  have size : n*p.length ≤ (x++E++y).length+32*p.length := by
    have a := p1.len
    have b := p1.hD₂
    rw [src]
    simp only [List.length_append,FreeGroup.invRev_length]
    omega
  have big := (seam_endsFast lb left right px yq fit rt ⟨z,pw.isInfix⟩ size).1
  refine ⟨d₁,p,soft_side ⟨_,_,_,p1.tri,.inl rfl⟩,?_⟩
  rw [←p1.hL]
  exact (info nh ny).2.return_atFast (by omega) left px ⟨E++y,by rw [List.append_assoc]⟩ rt occ big pw
    ny ⟨J++Y++V,by simp only [word,mid,List.append_assoc]⟩ (by omega)
end FourData

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem two_returnFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (typed : DetailedShape T one X Z U M V) :
    AtShoulder T one X U D (π+((H₁).hi ((H₁).ends d)-c)) ∨
    AtShoulder T one (invRev Z) (invRev V) (invRev D) (π'+((H₂).hi ((H₂).ends e)-c')) := by
  obtain ⟨frame,lo,hi,good,lpos,rpos⟩ := h.two_frame lv
  rcases typed with free|⟨L,x,E,y,S,p,z,px,yq,fit,rt,pw,old,occ,_,det⟩
  · exact False.elim (lv.2.1 free)
  rcases det with ⟨_,_,fr⟩|⟨N,d₁,d₂,d₃,B,e₁,e₂,e₃,v₀,Y₀,mid,hv,cut,p1⟩|
    ⟨H,J,Y,mid,_,fh,fj,fy,info⟩
  · exact False.elim (frame.prohibit (.inr ⟨_,rt,fr⟩))
  swap
  · exact .inl (frame.thirdFast lb left right h.word px yq fit rt pw occ mid fh fj fy info)
  have words : D=U++d₃++B++e₃++V := by simp only [h.word,mid,List.append_assoc]
  have fp : FracPower (invRev p) N := by
    refine ⟨n,[],invRev (x++E++y),?_⟩
    rw [←S41.invRev_pow,←hv];simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.nil_append]
  have fr : FracPower (invRev p) B := Sec72.fracPower_infix fp ⟨d₂,e₁,cut.hv.symm⟩
  have short := frame.width _ _ _ _ mid (rt.inverse le_rfl) fr
  rw [FreeGroup.invRev_length] at short
  have len : n*p.length ≤ (x++E++y).length+32*p.length := by
    have compl : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl p (x++E++y) N :=
      ⟨invRev N,hv,by change N=winv TowerGlue.linv (invRev N);rw [TowerGlue.winv_linv,FreeGroup.invRev_invRev]⟩
    obtain ⟨small₁,small₂,sz⟩ := (selected_axioms one (D:=withRoots T) rfl).cost_sides
      ((at_root rfl one).mpr rt) compl cut
    change d₂.length < 10*p.length at small₁
    change e₁.length < 10*p.length at small₂
    have len := congrArg List.length hv
    rw [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at len
    omega
  obtain ⟨wideFast,wideFast'⟩ := seam_endsFast lb left right px yq fit rt ⟨z,pw.isInfix⟩ len

  have last := frame.last (U++d₃++B) e₃ words (soft_side ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩)
  have leftEdge := frame.start
  have ord := frame.edge
  have size := congrArg List.length words
  simp only [List.length_append] at size last
  have start : V.length+e₃.length ≤ π'+((H₂).lo ((H₂).ends e+2)-c') := by omega
  have stop : π'+((H₂).hi ((H₂).ends e+2)-c') ≤ V.length+e₃.length+B.length+d₃.length := by omega
  have disjoint : π+((H₁).hi ((H₁).ends d)-c)+(π'+((H₂).hi ((H₂).ends e+2)-c')) ≤ D.length := by omega
  have xu : x <+: x++E++y := ⟨E++y,by rw [List.append_assoc]⟩
  rcases type2_fourFast (j:=(H₂).ends e) (Y:=plain (invRev R)) (by omega) left right px xu
    yq (List.suffix_append _ _) rt occ wideFast wideFast' hv cut p1 short.le words h.reverse mark.rev
    (S41.primitive_invRev h.hw) h.inv_eq h.endp' lo hi good start stop disjoint with ans|ans
  · exact .inl ⟨d₁,p,soft_side ⟨_,_,_,cut.triD,.inl rfl⟩,by rwa [←cut.hL]⟩
  right
  have free : Sec72.Free (nextRoots T one).set 10 e₂ :=
    soft_side ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  have inv : Sec72.Free (nextRoots T one).set 10 (invRev e₂) :=
    S72.free_invRev (Rt:=(nextRoots T one).set)
      (fun _ hr => (show Selection.Root T k _ from hr).inverse le_rfl) free
  rw [cut.hR,FreeGroup.invRev_append] at ans
  exact ⟨_,_,inv,ans⟩

end Spread
end Burnside253.Paths.Track
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

end Burnside253.Paths.Hub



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


theorem Spread.return_twoFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : Protect.DetailedShape T one X Z U M V)
    (lv : LevelTwo mark X Z U M V D R F G c π c' π' d e b b') :
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-c') d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-c) e b' := by
  have back := h.two_returnFast lv lb left right shape
  obtain ⟨count,_,arm,arm',n₁,n₂,inside,_,west,east⟩ := lv
  rcases back with forward|backward
  · exact .inl (forward.complete inside h.cuts.1 arm n₁ west h.slice h.st h.hw h.eq h.low h.endp)
  obtain ⟨da,db,ca,cb,idx,_⟩ := h.room.balanced ⟨n₁,n₂⟩ count
  have rev := h.room.reverse.inside db.ge da.ge cb ca
    (t:=2) (by rw [←h.room.mirror.size,Nat.add_comm ((mark.rev.sheet (invRev G).length).starts e)];exact idx)
  exact .inr (backward.complete rev (by rw [FreeGroup.invRev_length];exact h.cuts.2)
    (by rw [FreeGroup.invRev_length];exact arm') n₂ east h.reverse
    (stream12_back h.st) (S41.primitive_invRev h.hw) h.inv_eq
    (by rw [FreeGroup.invRev_length];exact h.high) h.endp')

theorem Spread.return_allFast [Burnside253.Paths.Hub.Stable T] [FlipGuard T] [NarrowBound T] (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T)
    (shape : SoftShape T one X Z U M V) (typed : Protect.DetailedShape T one X Z U M V)
    (guard : OneSafe T one X Z U M V) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' ∨
    OneReturn T one X U D (mark.sheet F.length) F.length c π (R.length-c') d b ∨
    OneReturn T one (invRev Z) (invRev V) (invRev D) (mark.rev.sheet (invRev G).length)
      (invRev G).length c' π' (R.length-c) e b' := by
  rcases h.casesFast shape lb guard left right with zero|two|three
  · exact .inl zero
  · exact .inr (h.return_twoFast lb left right typed two)
  obtain ⟨le,le',_⟩ := h.zone
  exact .inr ((h.return_threeFast lb left right typed.exact_shape three).imp
    (fun hr => hr.extend (Nat.sub_le_sub_left le' _))
    (fun hr => hr.extend (Nat.sub_le_sub_left le _)))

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

theorem OneReturn.impossibleFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T]
    (h : OneReturn T one X U D (mark.sheet F.length) F.length c π L d b)
    (reg : Registered T one D R F.length c π b)
    (sl : GridSlice D R c π L) (eq : R=F++ten W++G)
    (lb : 195 ≤ n) (hw : Primitive W) (stream : Stream32 T one W)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: D)
    (st : Stream12 T one W) (hi : L ≤ F.length+10*W.length) : False := by
  obtain ⟨split,_⟩ := h.full reg sl eq fixed pre src st hi
  obtain ⟨K,a',free,ret⟩ := h.result
  have fit : U.length=π+(d-c) := by have := h.cut;have := h.arm;omega
  exact reg.no_fullFast (mark:=mark) h.receives fixed sl eq hi lb hw stream st pre src h.arm fit
    (split.1.trans split.2.1) h.idx h.first h.last h.edge.2 free ret

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem only_zeroFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X) (suf : V <:+ Z)
    (shape : SoftShape T one X Z U M V)
    (typed : Protect.DetailedShape T one X Z U M V)
    (guard : OneSafe T one X Z U M V) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' := by
  rcases h.return_allFast lb left right shape typed guard with zero|west|east
  · exact zero
  · have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
    exact (west.impossibleFast (mark:=mark) (h.left.registered west.arm)
      h.slice h.eq lb h.hw h.stream left pre src h.st h.endp).elim
  have src : V <:+ D := ⟨U++M,h.word.symm⟩
  exact (east.impossibleFast (mark:=mark.rev) (h.right.registered east.arm)
    h.reverse h.inv_eq lb (S41.primitive_invRev h.hw) (reverse_stream h.stream)
    (fixed_rev227 (by omega) right) (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src)
    (stream12_back h.st) h.endp').elim

end Spread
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

theorem Room.no_returnFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {A₂ : Prop}
    (rm : Room (mark.sheet F.length) H' L c c' d e b b' (ArmReader T one X U) A₂)
    (lb : 195 ≤ n) (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: D)
    (nil : (mark.sheet F.length).whole d (L-e)=0) (arm : π < U.length)
    (cut : d=c+(U.length-π)) (no : ¬ArmReader T one X U)
    (recp : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (sl : GridSlice D R c π (L-c')) (eq : R=F++ten W++G) (hw : Primitive W)
    (st : Stream12 T one W) (stream : Stream32 T one W)
    (lo : F.length ≤ c) (hi : L-c' ≤ F.length+10*W.length)
    (reg : Registered T one D R F.length c π b) :
    ¬AtShoulder T one X U D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) := by
  intro back
  let H := mark.sheet F.length
  obtain ⟨idx,low,high,strict₁,strict₂,_⟩ := rm.extra nil no
  have data : OneReturn T one X U D H F.length c π (L-c') d b := by
    refine ⟨cut,arm,no,⟨strict₁,strict₂⟩,idx,low,high,recp,?_,back⟩
    intro u v mk past
    have late := GridSlice.raw_exit (O:=plain D) (Y:=plain R) sl st eq lo hi mk past
    obtain ⟨z,hit,rfl,rfl⟩ := mk
    have data := Marks.mem_iff.mp hit
    apply lt_of_not_ge
    intro bad
    have more : H.lo (H.ends d) ≤ H.lo (H.ends d+2) :=
      (Nat.le_add_right _ _).trans ((next_cell H _).trans
        ((Nat.le_add_right _ _).trans (next_cell H _)))
    exact sl.soft_blocked (Y:=plain R) (j:=H.ends d+2) mark hw eq hi (low.trans more)
      high data.current data.run.toReads bad
      ((Nat.add_le_add_left (Nat.sub_le_sub_right high _) _).trans late.le)
  exact data.impossibleFast (mark:=mark) reg sl eq lb hw stream fixed pre src st hi

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem no_returnFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (right : Z ∈ Decided.fixedWords T) (pre : U <+: X) (suf : V <:+ Z)
    (zero : LevelZero mark X Z U M V D R F G c π c' π' d e b b') :
    (Donor T one X U c π d H₁ ∧ ¬AtShoulder T one (invRev Z) (invRev V) (invRev D)
      (π'+((H₂).hi ((H₂).ends e)-c'))) ∨
    (Donor T one (invRev Z) (invRev V) c' π' e H₂ ∧ ¬AtShoulder T one X U D
      (π+((H₁).hi ((H₁).ends d)-c))) := by
  obtain ⟨nil,_,west,east,_,_,choice⟩ := zero
  rcases choice with ⟨give,no,recp⟩|⟨give,no,recp⟩
  · have src : V <:+ D := ⟨U++M,h.word.symm⟩
    have ar : π' < (invRev V).length := by rwa [FreeGroup.invRev_length]
    exact .inl ⟨give.1,h.room.reverse.no_returnFast (mark:=mark.rev) lb
      (fixed_rev227 (by omega) right) (prefix_invRev_of_suffix suf) (prefix_invRev_of_suffix src)
      (h.room.same.symm.trans nil) ar (by rw [FreeGroup.invRev_length];exact h.cuts.2)
      no recp h.reverse h.inv_eq (S41.primitive_invRev h.hw) (stream12_back h.st) (reverse_stream h.stream)
      (by rw [FreeGroup.invRev_length];exact h.high) h.endp' (h.right.registered ar)⟩
  have src : U <+: D := ⟨M++V,by rw [h.word,List.append_assoc]⟩
  exact .inr ⟨give.1,h.room.no_returnFast (mark:=mark) lb left pre src nil west h.cuts.1 no recp
    h.slice h.eq h.hw h.st h.stream h.low h.endp (h.left.registered west)⟩
end Spread
end Burnside253.Paths.Track


