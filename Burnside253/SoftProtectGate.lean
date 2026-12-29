import Burnside253.SoftProtectLoss
import Burnside253.SoftRawReturnFirst
import Burnside253.SideFaceSoft
-- SPDX-License-Identifier: GPL-3.0-only

/-! At the end of a complete mark there is a tenfold separator,
in general in a different phase from its initial ten periods. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j : ℕ} {Y : Config m} {b : Wd m}

namespace Protect

theorem end_marker (mark : CyclicMark T one W a P Q i) :
    ∃ I, Marker T k I ∧ I <:+ P := by
  obtain ⟨b,hb,_,R,_,_,eq⟩ := mark.rev.phase_root
  have rt := (show Selection.Root T k b from hb).inverse le_rfl
  refine ⟨ten (invRev b),⟨_,rt.prim,rt.red,rt.fresh,rfl⟩,invRev R,?_⟩
  have rev := congrArg invRev eq
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_append,ten,S41.invRev_pow] at rev
  exact rev.symm

theorem end_gate (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (eq : Y.w = F++ten W++G) (good : j < (mark.sheet F.length).size)
    (lo : c ≤ (mark.sheet F.length).lo j) (hi : (mark.sheet F.length).hi j ≤ d) :
    P <:+ X.take (π+((mark.sheet F.length).hi j-c)) := by
  have hd := sl.initial_part (mark.cells eq) (List.prefix_refl _) good lo hi
  have fit := sl.oldBound
  have width := (mark.cells eq).width
  unfold Grid.hi at hi ⊢
  let u := π+((mark.sheet F.length).lo j-c)
  have e : π+((mark.sheet F.length).lo j+(mark.sheet F.length).width-c) =
      u+P.length := by unfold u;omega
  rw [e,Transport.take_eq X (Nat.le_add_right u P.length) le_rfl,hd,Nat.add_sub_cancel_left,List.take_length]
  exact List.suffix_append _ _

theorem image_late {S R' : Wd m} (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+1) ≤ d)
    (pre : X.take (π+((mark.sheet F.length).hi (j+1)-c)) <+: A++B) :
    π+((mark.sheet F.length).lo j-c) < A.length := by
  have pos := sl.oldBound
  have len := pre.length_le
  rw [List.length_take,List.length_append] at len
  obtain ⟨u,cu,_,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) one rfl)
    g.1 ((at_root (D:=withRoots T) rfl one).mpr (r.root.inverse le_rfl)) (r.cost rfl g).2.2.2
  let e := π+((mark.sheet F.length).hi (j+1)-c)
  have same : SamePrefix (A++B++R') X e := by
    obtain ⟨K,ke⟩ := pre
    intro t ht
    have b : t < (X.take e).length := by rw [List.length_take];unfold e at *;omega
    rw [←ke,List.append_assoc,List.getElem?_append_left b,List.getElem?_take_of_lt ht]
  by_contra! h
  have ord := next_cell (mark.sheet F.length) j
  unfold Grid.hi at ord
  have le : A.length ≤ e := by unfold e;unfold Grid.hi;omega
  exact sl.soft_blocked (j:=j) mark hw eq hi lo fin cu
    ((run.restrict (a:=A.length) (b:=e) le_rfl le
       (by unfold e;omega)).copy same le_rfl (by unfold e;omega)) h le_rfl


theorem initial_bound {S R' : Wd m} (r : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B R')
    (sl : GridSlice X Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (pre : X.take (π+((mark.sheet F.length).hi (j+2)-c)) <+: A++B) :
    X.take (π+((mark.sheet F.length).hi j-c)) =
       A.take (π+((mark.sheet F.length).hi j-c)) ∧
       π+((mark.sheet F.length).hi j-c) ≤ A.length := by
  let H := mark.sheet F.length
  have next := next_cell H j
  have later := next_cell H (j+1)
  have ord : H.lo j ≤ H.hi j := Nat.le_add_right _ _
  have ord' : H.lo (j+1) ≤ H.hi (j+1) := Nat.le_add_right _ _
  have ord'' : H.lo (j+2) ≤ H.hi (j+2) := Nat.le_add_right _ _
  have chain : H.hi j ≤ H.hi (j+2) := next.trans (ord'.trans (later.trans ord''))
  have early := image_late (j:=j+1) r g sl mark hw eq hi ((lo.trans ord).trans next) fin pre
  have le : π+(H.hi j-c) ≤ A.length := (Nat.add_le_add_left (Nat.sub_le_sub_right next _) _).trans early.le
  refine ⟨?_,le⟩
  have fit := sl.oldBound
  change H.hi (j+2) ≤ d at fin
  change X.take (π+(H.hi (j+2)-c)) <+: A++B at pre
  obtain ⟨Z,pz⟩ := pre
  have slim : π+(H.hi j-c) ≤ (X.take (π+(H.hi (j+2)-c))).length := by
    rw [List.length_take];omega
  change X.take (π+(H.hi j-c)) = A.take (π+(H.hi j-c))
  rw [←List.take_append_of_le_length (l₂:=B) le,←pz,List.take_append_of_le_length slim,
    List.take_take,Nat.min_eq_left (by omega)]

end Protect
end Burnside253.Paths.Track

