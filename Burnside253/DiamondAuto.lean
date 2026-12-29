-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Closed
import Burnside253.Diamond
import Burnside253.ReverseEdge

/-! # Commutation using only the outer coordinates of two new readings

A 32-period source retains eleven periods towards the unchanged end.
Maximality at that coordinate then forces the phase, with no condition
on the new length beyond that already in Ready. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W L' U' R' S' P' V' Q' W' M : Wd m}

namespace Diamond

/-- At a fixed start a long maximal reading cannot be properly contained
in a different current reading. -/
theorem ordered_ends (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length) :
    L.length+U.length < P.length+V.length := by
  have roots := nextRoots_ctx T D left.pos sel
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc roots left.maximal ((at_root sel left.pos).mpr left.root)
    ⟨n,(show U <+: _ from ⟨S,left.eq⟩).isInfix⟩
  obtain ⟨y,hy,py,other⟩ := run_of_maxOcc roots right.maximal ((at_root sel left.pos).mpr right.root)
    ⟨n,(show V <+: _ from ⟨W,right.eq⟩).isInfix⟩
  rw [same] at run
  have := left.large
  have := right.large
  by_contra! bad
  have e := Closed.of_maxOcc roots right.maximal hx run.toReads ord.le bad
  omega

private theorem keep_prefix {α : Type} {A B : List α} {l t : ℕ}
    (h : SamePrefix A B l) (le : t ≤ l) : A.take t = B.take t := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < t
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj]
    exact h j (by omega)
  · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
      List.getElem?_eq_none (by rw [List.length_take];omega)]

theorem keep_start (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length)
    (left' : Ready T D L' U' R' a' S')
    (after : T.can k (P++invRev W++Q) = L'++U'++R')
    (big : 32*a.length ≤ U.length) (pos : L.length = L'.length) :
    L = L' ∧ U.take (11*a.length) <+: U' := by
  have ends := ordered_ends left right sel same ord
  have roots := nextRoots_ctx T D right.pos sel
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc roots left.maximal ((at_root sel right.pos).mpr left.root)
    ⟨n,(show U <+: _ from ⟨S,left.eq⟩).isInfix⟩
  rw [same] at run
  obtain ⟨X,G,Y,corr⟩ := right.exists_corresponding sel
  obtain ⟨y,z,l,c,d,_,change,_⟩ := right.left_change sel corr
  have bound := (change.old_cost run hx ord ends (by omega)).1
  have eq := keep_prefix (t := L.length+11*a.length) change.same (by omega)
  rw [← corr.result,after,← same] at eq
  obtain ⟨u,hu,pu,run'⟩ := run_of_maxOcc roots left'.maximal
    ((at_root sel right.pos).mpr left'.root)
    ⟨n,(show U' <+: _ from ⟨S',left'.eq⟩).isInfix⟩
  have unchanged : Reads (L'++U'++R') x L.length (L.length+11*a.length) := by
    have ch := change.same
    rw [← corr.result,after] at ch
    have lbig := change.newRead.bound
    have cut := change.newCut
    have cd := change.newRead.order
    rw [← corr.result,after] at lbig
    exact (run.restrict (by omega) (by omega) (by omega)).copy ch (by omega) (by omega)
  have long : 11*a.length ≤ U'.length := by
    have := left'.large
    by_contra! bad
    have e := Closed.of_maxOcc roots left'.maximal hx unchanged (by omega) (by omega)
    omega
  have cut {A B C : Wd m} (sz : 11*a.length ≤ B.length) :
      (A++B++C).take (A.length+11*a.length) = A++B.take (11*a.length) := by
    rw [List.append_assoc,List.take_length_add_append,
      List.take_append_of_le_length sz]
  rw [cut (by omega : 11*a.length ≤ U.length),pos,cut long] at eq
  have e := congrArg (List.take L.length) eq
  rw [List.take_left,pos,List.take_left] at e
  refine ⟨e,?_⟩
  rw [e] at eq
  rw [List.append_cancel_left eq]
  exact List.take_prefix _ _

end Diamond


theorem Diamond.keep_end (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (ord : L.length < P.length)
    (right' : Ready T D P' V' Q' b' W')
    (after : T.can k (L++invRev S++R) = P'++V'++Q')
    (big : 32*b.length ≤ V.length) (pos : Q.length = Q'.length) :
    Q = Q' ∧ V.drop (V.length-11*b.length) <:+ V' := by
  have ends := Diamond.ordered_ends left right sel same ord
  have len := congrArg List.length same
  simp only [List.length_append] at len
  have same' : invRev Q++invRev V++invRev P = invRev R++invRev U++invRev L := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using congrArg invRev same.symm
  have after' : T.can k (invRev R++invRev (invRev S)++invRev L) =
      invRev Q'++invRev V'++invRev P' := by
    have e := congrArg invRev after
    rw [← T.ih7 k le_rfl] at e
    simpa only [FreeGroup.invRev_append,List.append_assoc] using e
  obtain ⟨q,pre⟩ := Diamond.keep_start (right.mirror_edge sel) (left.mirror_edge sel)
    sel same' (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega)
    (right'.mirror_edge sel) after'
    (by simpa only [List.length_rotate,FreeGroup.invRev_length] using big)
    (by simpa only [FreeGroup.invRev_length] using pos)
  refine ⟨by simpa only [FreeGroup.invRev_invRev] using congrArg invRev q,?_⟩
  rw [List.length_rotate,FreeGroup.invRev_length] at pre
  have e : invRev (V.drop (V.length-11*b.length)) <+: invRev V' := by
    apply List.IsPrefix.trans _ pre
    apply List.prefix_of_prefix_length_le (prefix_invRev_of_suffix (List.drop_suffix _ _))
      (List.take_prefix _ _)
    rw [FreeGroup.invRev_length,List.length_drop,List.length_take,FreeGroup.invRev_length]
    omega
  obtain ⟨X,hX⟩ := e
  refine ⟨invRev X,?_⟩
  simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev] using congrArg invRev hX

/-- Both second turns are fixed by the outer coordinates alone, given
maximal readings of at least eleven periods at those coordinates. -/
theorem Ready.diamond_auto (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (sel : D.Rel = Selection.nextRel T k)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L' U' R' a' S') (right' : Ready T D P' V' Q' b' W')
    (afterLeft : T.can k (L++invRev S++R) = P'++V'++Q')
    (afterRight : T.can k (P++invRev W++Q) = L'++U'++R')
    (bigLeft : 32*a.length ≤ U.length) (bigRight : 32*b.length ≤ V.length)
    (lenLeft : L.length = L'.length) (lenRight : Q.length = Q'.length) :
    T.can k (P'++invRev W'++Q') = T.can k (L'++invRev S'++R') := by
  obtain ⟨rfl,beg⟩ := Diamond.keep_start left right sel same order left' afterRight bigLeft lenLeft
  obtain ⟨rfl,tail⟩ := Diamond.keep_end left right sel same order right' afterLeft bigRight lenRight
  exact left.diamond right same order left' right' afterLeft afterRight (by omega) (by omega) beg tail

end Burnside253.Paths
