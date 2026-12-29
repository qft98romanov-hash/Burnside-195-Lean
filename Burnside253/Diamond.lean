-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DiamondCore

/-! # A diamond for ordered maximal turns -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
variable {a a' b b' L U R S P V Q W L' U' R' S' P' V' Q' W' M : Wd m}

namespace Diamond

/-- The common middle includes the overlap exactly once. -/
theorem middle (same : L++U++R = P++V++Q) (order : L.length < P.length) :
    ∃ M, L++U++R = L++M++Q := by
  have pre : L <+: P++V++Q := by
    rw [← same]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  obtain ⟨A,h⟩ := List.prefix_of_prefix_length_le pre
    ((List.prefix_append P V).trans (List.prefix_append _ Q)) order.le
  exact ⟨A++V,by rw [same,← h,List.append_assoc L A V]⟩

theorem direct (same : L++U++R = L++M++Q)
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (right : W++V = W'++V') :
    T.can k (P'++FreeGroup.invRev W'++Q) =
      T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) := by
  have e := rightClass T P' V' Q W'
  rw [← afterLeft,← right,leftClass T L U R S,same,T.toTower.cls_can le_rfl] at e
  apply (T.toTower.cls_eq_iff le_rfl).mp
  rw [e]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

end Diamond

/-- Both second turns are literal normalizations of a single word
with the inverse left relator inserted at the start of the first
reading and the inverse right relator inserted at the end of the second. -/
theorem Ready.diamond_word (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L U' R' a' S') (right' : Ready T D P' V' Q b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : U.take (11*a.length) <+: U')
    (keepRight : V.drop (V.length-11*b.length) <:+ V') :
    ∃ M, L++U++R = L++M++Q ∧
      T.can k (P'++FreeGroup.invRev W'++Q) =
        T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) ∧
      T.can k (L++FreeGroup.invRev S'++R') =
        T.can k (L++FreeGroup.invRev (U++S)++M++FreeGroup.invRev (W++V)++Q) := by
  have e := Diamond.atStart left.root left'.root left.eq left'.eq longL keepLeft
  have f := Diamond.atEnd right.pos right.root right'.root right.eq right'.eq longR keepRight
  obtain ⟨M,hm⟩ := Diamond.middle same order
  have direct := Diamond.direct hm afterLeft f
  exact ⟨M,hm,direct,(Diamond.commute same afterLeft afterRight e f).symm.trans direct⟩

theorem Ready.diamond (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L U' R' a' S') (right' : Ready T D P' V' Q b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q)
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : U.take (11*a.length) <+: U')
    (keepRight : V.drop (V.length-11*b.length) <:+ V') :
    T.can k (P'++FreeGroup.invRev W'++Q) = T.can k (L++FreeGroup.invRev S'++R') := by
  obtain ⟨_,_,e,f⟩ := left.diamond_word right same order left' right' afterLeft afterRight longL longR
    keepLeft keepRight
  exact e.trans f.symm

theorem Ready.diamond' (left : Ready T D L U R a S) (right : Ready T D P V Q b W)
    (same : L++U++R = P++V++Q) (order : L.length < P.length)
    (left' : Ready T D L' U' R' a' S') (right' : Ready T D P' V' Q' b' W')
    (afterLeft : T.can k (L++FreeGroup.invRev S++R) = P'++V'++Q')
    (afterRight : T.can k (P++FreeGroup.invRev W++Q) = L'++U'++R')
    (longL : 11*a.length ≤ U.length) (longR : 11*b.length ≤ V.length)
    (keepLeft : L++U.take (11*a.length) = L'++U'.take (11*a.length))
    (keepRight : V.drop (V.length-11*b.length)++Q = V'.drop (V'.length-11*b.length)++Q')
    (lenLeft : L.length = L'.length) (lenRight : Q.length = Q'.length) :
    T.can k (P'++FreeGroup.invRev W'++Q') = T.can k (L'++FreeGroup.invRev S'++R') := by
  have le := congrArg (List.take L.length) keepLeft
  rw [List.take_left,lenLeft,List.take_left] at le
  subst L'
  have re : Q = Q' := by
    have s : Q <:+ V'.drop (V'.length-11*b.length)++Q' := by
      rw [← keepRight]; exact List.suffix_append _ _
    exact (List.suffix_of_suffix_length_le s (List.suffix_append _ _) lenRight.le).eq_of_length
      lenRight
  subst Q'
  apply left.diamond right same order left' right' afterLeft afterRight longL longR
  · rw [List.append_cancel_left keepLeft]
    exact List.take_prefix _ _
  · rw [List.append_cancel_right keepRight]
    exact List.drop_suffix _ _

end Burnside253.Paths
