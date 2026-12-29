-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceSoftPair
import Burnside253.SideCapacity

/-! Capacity of a full soft arm. The next site of the fixed operand
starts before the end of the first tenfold separator. If the whole arm
is displayed, that site continues beyond its inner edge. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live)
open Track.Cube (patch)
variable {m n k N M z i σ c d π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y O' : Config m} {A B : Chain}
    {D D' : RankData m} {g : Cube T D hn N p O} {f : Cube T D' hn M q O'}
    {P Q a F G W X U : Wd m}

namespace Hub.CyclicMark

/-- Input coordinate of the end of the initial separator in the first
complete mark. The output copy starts at c, the input copy at π. -/
def pinEnd (mark : CyclicMark T hn W a P Q i) (s c π : ℕ) : ℕ :=
  let H := mark.sheet s
  π + (H.lo (H.starts c) - c) + 10*a.length

/-- Input coordinate of the end of the complete mark numbered t from zero. -/
def cellEnd (mark : CyclicMark T hn W a P Q i) (s c π t : ℕ) : ℕ :=
  let H := mark.sheet s
  π + (H.hi (H.starts c+t) - c)

theorem pin_before (mark : CyclicMark T hn W a P Q i) {s : ℕ}
    (num : 1 ≤ (mark.sheet s).whole c d) :
    π < mark.pinEnd s c π ∧ mark.pinEnd s c π ≤ mark.cellEnd s c π 0 := by
  let H := mark.sheet s
  change 1 ≤ H.whole c d at num
  unfold Grid.whole at num
  have lo := ((H.contains_iff (a:=c) (b:=d) (i:=H.starts c)).mpr ⟨le_rfl,by omega⟩).2.1
  have len : 10*a.length ≤ H.width := mark.start
  have pos := ((nextRoots T hn).primitive _ mark.root).length_pos
  change π < π+(H.lo (H.starts c)-c)+10*a.length ∧
    π+(H.lo (H.starts c)-c)+10*a.length ≤ π+(H.hi (H.starts c)-c)
  unfold Grid.hi
  omega
end Hub.CyclicMark

namespace Track.Records
variable (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (src : U <+: O.w) (bit : z ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y z σ c π d)
    (single : SingleFace T hn O (g.v (patch z false true false)) z π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T hn W a P Q i) (hw : Primitive W)
    (num : 4 ≤ (mark.sheet F.length).whole c d)
include h ix fw tg src bit face single stream eq lo hi mark hw num

/-- The next site is forced already by the *first separator* in the
common prefix, even if the remaining part of this mark is invisible. -/
theorem soft_reader (hf : Records f B) (iy : Index (nextRoots T hn) M q O') [fy : Directed iy]
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (test : Incoming.ZeroTest B n) (pre : U <+: O'.w)
    (fit : mark.pinEnd F.length c π ≤ U.length) :
    On M (z+1) ∧ (O'.s (z+1)).start < mark.pinEnd F.length c π ∧
      (U.length ≤ π+(d-c) → U.length < (O'.s (z+1)).stop) := by
  obtain ⟨on,win⟩ := mem_active.mp bit
  obtain ⟨L,b,J,R,ex,root,per,old,two⟩ := face.soft_pair eq mark (by omega)
  have first : (L++ten b).length = mark.pinEnd F.length c π := by
    rw [List.length_append,ten,length_flatten_replicate,old,per];rfl
  have start : π ≤ L.length := (Nat.le_add_right _ _).trans old.ge
  have ex' : O.w = L++ten b++(J++ten b++R) := by simp only [ex,List.append_assoc]
  have common : L++ten b <+: O'.w :=
    (List.prefix_of_prefix_length_le (show L++ten b <+: O.w from ⟨_,ex'.symm⟩)
      src (first.le.trans fit)).trans pre
  obtain ⟨S,ey⟩ := common
  have forced : ¬(On M (z+1) → (L++ten b).length ≤ (O'.s (z+1)).start) := by
    intro later
    have off := h.transfer_last hf ix iy tg tf test on ex ey.symm root root
      (face.old.trans start) (fun alt => two.trans
        (face.soft_two_inner eq mark ix on stream hw lo hi num alt))
      later (.inr (single.kept ex' start))
    exact Bool.noConfusion (off.symm.trans win)
  have live' : On M (z+1) := of_not_not (fun no => forced (fun on => (no on).elim))
  have early := lt_of_not_ge (fun bad => forced (fun _ => bad))
  refine ⟨live',early.trans_eq first,?_⟩
  intro endp
  have visible := (mark.pin_before (π:=π) (by omega : 1 ≤ (mark.sheet F.length).whole c d)).1.trans_le fit
  obtain ⟨on',_,_,absorb⟩ := ix.grid_prefix iy on pre src face.old face.absorbed visible
  have sub := face.slice.of_prefix (e:=c+(U.length-π)) pre src (by omega) (by omega) (by omega)
  have exit := iy.grid_exit on' live' (by omega) absorb sub stream eq lo (by omega)
  omega

/-- If three marks entered the fixed operand, the second and the third
would lie in one current reading. -/
theorem soft_full [Burnside253.Paths.Hub.Stable T] (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) :
    U.length < mark.cellEnd F.length c π 2 := by
  by_contra! fit
  obtain ⟨M,q,O',B,f,iy,ew,hf,tf,front,test⟩ := front_fixed hn fixed
  have word := ew.symm
  haveI : Directed iy := ⟨front⟩
  rw [word] at pre
  let H := mark.sheet F.length
  change 4 ≤ H.whole c d at num
  change π+(H.hi (H.starts c+2)-c) ≤ U.length at fit
  unfold Grid.whole at num
  obtain ⟨_,lc,rc⟩ := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+2)).mpr
    ⟨by omega,by omega⟩
  have first := (H.contains_iff (a:=c) (b:=d) (i:=H.starts c+1)).mpr
    ⟨by omega,by omega⟩
  have adj : H.hi (H.starts c) ≤ H.lo (H.starts c+1) := next_cell H _
  have nxt : H.hi (H.starts c+1) ≤ H.lo (H.starts c+2) := next_cell H _
  have mid : H.lo (H.starts c+1) ≤ H.hi (H.starts c+1) := Nat.le_add_right _ _
  have last : H.lo (H.starts c+2) ≤ H.hi (H.starts c+2) := Nat.le_add_right _ _
  have pin := mark.pin_before (π:=π) (by change 1 ≤ H.whole c d;unfold Grid.whole;omega :
    1 ≤ (mark.sheet F.length).whole c d)
  have low : mark.pinEnd F.length c π ≤ π+(H.hi (H.starts c)-c) := pin.2
  obtain ⟨live',early,_⟩ := h.soft_reader ix tg src bit face single stream eq lo hi mark hw
    num hf iy tf test pre (by omega)
  obtain ⟨on,_,_,absorb⟩ := ix.grid_prefix iy (mem_active.mp bit).1 pre src face.old
    face.absorbed (by have := pin.1;omega)
  have sub := face.slice.of_prefix pre src (lc.trans last) rc fit
  have late := iy.soft_start (j:=H.starts c+1) on live' (by omega) absorb sub stream eq
    lo (rc.trans hi) mark hw first.2.1 le_rfl
  exact (early.trans_le (low.trans (Nat.add_le_add_left (Nat.sub_le_sub_right adj c) π))).not_ge late.le

end Track.Records
end Burnside253.Paths
