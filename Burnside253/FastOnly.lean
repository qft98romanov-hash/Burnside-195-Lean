-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastOne

open Burnside253.Paths.Hub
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

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))


theorem alternativesFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (shape : SoftShape T one X Z U M V) (lb : 195 ≤ n) (guard : OneSafe T one X Z U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    (¬ArmReader T one X U ∧ ¬ArmReader T one (invRev Z) (invRev V)) ∨
    (π < U.length ∧ π' < V.length ∧ Sec72.Free (nextRoots T one).set 10 M ∧
      ¬(ArmReader T one X U ∧ ArmReader T one (invRev Z) (invRev V))) := by
  have vis := h.at_least_one shape
  by_cases l : π < U.length
  · by_cases r : π' < V.length
    · have narrow := GridSlice.narrow211 (O:=plain D) (Y:=plain R) h.slice
        h.word h.st h.eq h.low h.endp l.le (by have := h.len;rw [h.west];omega)
      exact (shape.protect_or_singleFast (by omega) left right narrow).imp_right (fun u => ⟨l,r,u⟩)
    exact .inl (guard (.inl (h.singleR (by omega) l.le)))
  exact .inl (guard (.inr (h.singleL (by omega) (by omega))))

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

namespace Spread
variable (h : Spread mark X Z U M V D R F G c π c' π' d e b b')
include h
local notation "H₁" => mark.sheet F.length
local notation "H₂" => mark.rev.sheet (List.length (invRev G))

theorem casesFast [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (shape : SoftShape T one X Z U M V) (lb : 195 ≤ n) (guard : OneSafe T one X Z U M V)
    (left : X ∈ Decided.fixedWords T) (right : Z ∈ Decided.fixedWords T) :
    LevelZero mark X Z U M V D R F G c π c' π' d e b b' ∨
    LevelTwo mark X Z U M V D R F G c π c' π' d e b b' ∨
    LevelThree mark X Z U M V D R F G c π c' π' d e := by
  have rm := h.room
  have ord := h.order
  have lcap := le_trans (show c ≤ R.length-c' by omega) h.endp
  have rcap := le_trans (show c' ≤ R.length-c by omega) h.endp'
  rcases h.alternativesFast shape lb guard left right with no|⟨l,r,free,single⟩
  · have high := h.upper shape
    obtain ⟨min₂,l₃,r₃⟩ := rm.two no
    by_cases count : (H₁).whole d (R.length-e) = 2
    · obtain ⟨dl,dr,cl,cr,sum,term⟩ := rm.balanced no count
      have lc := h.cuts.1
      have rc := h.cuts.2
      have a₁ : c ≠ d := fun eq => by have := l₃ eq;omega
      have a₂ : c' ≠ e := fun eq => by have := r₃ eq;omega
      exact .inr (.inl ⟨count,fun free => by have := h.empty free;omega,by omega,by omega,
        no.1,no.2,rm.inside dl.ge dr.ge cl cr sum,term,
        h.left.receive h.eq lcap rm.space no.1 dl,
        h.right.receive h.inv_eq rcap rm.reverse.space no.2 dr⟩)
    exact .inr (.inr (h.three shape no (by omega)))
  have nil := h.empty free
  by_cases yes : ArmReader T one X U
  · have no : ¬ArmReader T one (invRev Z) (invRev V) := fun a => single ⟨yes,a⟩
    obtain ⟨dl,dr,cl,cr,sum,term⟩ := rm.tight no nil
    exact .inl ⟨nil,free,l,r,rm.inside (t:=0) (by omega) dr.ge cl cr sum,term,
      .inl ⟨h.left.source h.eq lcap rm.space dl,no,
      h.right.receive h.inv_eq rcap rm.reverse.space no dr⟩⟩
  obtain ⟨dr,dl,cr,cl,sum,term⟩ := rm.reverse.tight yes (rm.same.symm.trans nil)
  have := rm.mirror.size
  exact .inl ⟨nil,free,l,r,rm.inside (t:=0) dl.ge (by omega) cl cr (by omega),by omega,
    .inr ⟨h.right.source h.inv_eq rcap rm.reverse.space dr,yes,
      h.left.receive h.eq lcap rm.space yes dl⟩⟩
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

open Cube (patch)

theorem Registered.no_fullFast [Burnside253.Paths.Hub.Stable T] [NarrowBound T] {J₀ a₀ : Wd m}
    (reg : Registered T one D R F.length c π b)
    (recp : Receiving T one X D (mark.sheet F.length) F.length c π d b)
    (fixed : X ∈ Decided.fixedWords T) (sl : GridSlice D R c π L)
    (eq : R=F++ten W++G) (bound : L ≤ F.length+10*W.length)
    (lb : 195 ≤ n) (hw : Primitive W) (stream : Stream32 T one W) (st : Stream12 T one W)
    (pre : U <+: X) (src : U <+: D) (arm : π < U.length) (fit : U.length=π+(d-c))
    (full : F.length < c)
    (idx₃ : (mark.sheet F.length).ends d+3 < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo ((mark.sheet F.length).ends d))
    (hi₃ : (mark.sheet F.length).hi ((mark.sheet F.length).ends d+3) ≤ L)
    (early : d < (mark.sheet F.length).hi ((mark.sheet F.length).ends d))
    (free : Sec72.Free (nextRoots T one).set 10 J₀)
    (ret : Protect.ReturnAt T (U++J₀) a₀ X D
      (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c))) : False := by
  let H := mark.sheet F.length
  let j := H.ends d
  change j+3 < H.size at idx₃
  change H.hi (j+3) ≤ L at hi₃
  have idx : (mark.sheet F.length).ends d < (mark.sheet F.length).size :=
    show j < H.size by omega
  have step (r : ℕ) : H.hi r ≤ H.hi (r+1) := (next_cell H r).trans (Nat.le_add_right _ _)
  have hi : H.hi j ≤ L := (step j).trans ((step (j+1)).trans ((step (j+2)).trans hi₃))
  have num : 4 ≤ H.whole c L := by
    have cells := H.ends_spec.mpr ⟨idx₃,hi₃⟩
    have low : H.starts c ≤ j := le_of_not_gt (fun bad => (H.starts_spec.mp bad).2.not_ge lo)
    unfold Grid.whole;omega
  obtain ⟨N,p,O,A,g,rfl,rfl,ix,fw,h,tg,z,bit,f,u,s,v,face,solo,stop,uc,align,reg⟩ := reg
  obtain ⟨pos,near⟩ := recp.previous lo idx (face.cut.trans uc) (fun lt => (reg lt).2.2)
  change 0 < j at pos
  change c ≤ H.lo j at lo
  change H.hi j ≤ L at hi
  have adj := next_cell H (j-1)
  rw [Nat.sub_add_cancel pos] at adj
  have width : 10*a.length ≤ H.width := mark.start
  have below : H.lo (j-1)+10*a.length ≤ H.lo j := (Nat.add_le_add_left width _).trans adj
  have gate := mark.mark_gate (r:=j-1) eq
    (adj.trans ((Nat.le_add_right _ H.width).trans (hi.trans bound)))
  obtain ⟨C,E,K,rt,old,len,endp⟩ := sl.initial_separator mark eq idx lo hi
  change E.length=π+(H.lo j-c) at len
  obtain ⟨B,init,small⟩ := solo.before (q:=E.length) stop gate near
    (show H.lo (j-1)+10*a.length ≤ _ by omega)
  have past : s ≤ E.length := by omega
  have kept : (g.v (patch z false true false)).w = (B++E.drop s)++ten C++K := by
    rw [init,old,List.drop_append_of_le_length (by rw [List.length_append];omega),
      List.drop_append_of_le_length past]
    simp only [List.append_assoc]
  have beforeFast : (O.s z).stop ≤ π := by have := face.old;omega
  obtain ⟨U₀,J,S,W',G',Y',init₀,large,_,ready,corr,take,high⟩ := ret
  have prefixE : E++ten C <+: W' := by
    have prefix₀ : E++ten C <+: O.w := ⟨K,old.symm⟩
    have prefix₁ := List.prefix_of_prefix_length_le prefix₀
      (List.take_prefix (π+((mark.sheet F.length).hi ((mark.sheet F.length).ends d)-c)) O.w)
      (by rw [List.length_take];exact le_min endp prefix₀.length_le)
    rw [take] at prefix₁
    exact prefix₁.trans (List.take_prefix _ _)
  obtain ⟨N',p',O',B',g',iy,ew,h',tg',front,test⟩ := front_fixed one fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  have pair := g.return_pair g' ix iy (mem_active.mp bit).1 old kept
    (beforeFast.trans (by omega)) (by rw [List.length_append,List.length_drop];exact small.le)
    rt ready corr (word.symm.trans init₀) prefixE
  obtain ⟨rfl,rfl,_⟩ := reg full
  have on := (mem_active.mp bit).1
  have live : LeftFace T one O (g.v (Incoming.solve A n)) z f u s L :=
    ⟨face.old,face.absorbed,face.start,face.stop,face.cut,face.output,
      sl.order,sl.bound,sl.oldBound,sl.copy⟩
  have flat := live.return_flat eq mark g ix on stream hw full.le bound num
  have prefix₀ := pre.trans (show X <+: O'.w from by rw [word])
  have gap := GridSlice.return_gap (O:=O) (Y:=plain (g.v (Incoming.solve A n)).w)
    (d:=d) sl prefix₀ src fit (early.le.trans hi) st eq full.le bound
  have init₁ := word.symm.trans init₀
  have tail : Geometry.Side (nextRoots T one).family O'.w U.length (U++J₀).length := by
    rw [init₁,List.length_append]
    simpa only [List.append_assoc] using side_of_free (nextRoots T one) free U (U₀++J)
  obtain ⟨_,_,_,absorb⟩ := ix.grid_prefix iy on prefix₀ src face.old face.absorbed arm
  have cost := ((ReturnGap.side absorb).append gap).append (ReturnGap.side tail)
  have off := h.return_fullFast h' ix iy tg tg' test pair ready init₁ (by omega) flat lb cost (by decide)
  exact Bool.noConfusion (off.symm.trans (mem_active.mp bit).2)

end Burnside253.Paths.Track


