-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackAll

/-! Reflection of turns, keeping the direction of each move.
The reflected complement is moved to the end of the power, changing
the phase of the reflected root by its length. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open FreeGroup (invRev)
variable {m n k c q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y : Wd m}

private theorem invert_data {L U R a S : Wd m} (sel : D.Rel = Selection.nextRel T k)
    (hn : 1 ≤ n) (eq : X = L++U++R) (root : Selection.Root T k a)
    (maximal : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (pow : U++S = (List.replicate n a).flatten)
    (out : T.can k (L++invRev S++R) = Y) :
    ∃ b : Wd m, invRev X = invRev R++invRev U++invRev L ∧ Selection.Root T k b ∧
      ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (invRev R) (invRev U) (invRev L) ∧
      invRev U++invRev S = (List.replicate n b).flatten ∧ b.length = a.length ∧
      T.can k (invRev R++invRev (invRev S)++invRev L) = invRev Y := by
  have ri := root.inverse le_rfl
  refine ⟨(invRev a).rotate S.length,?_,ri.rotate hn le_rfl _,reverse_occ hn sel maximal,
    ?_,by rw [List.length_rotate,FreeGroup.invRev_length],?_⟩
  · rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  · rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← pow,FreeGroup.invRev_append,
      ← FreeGroup.invRev_length (L₁:=S),List.rotate_append_length_eq]
  · rw [← out,← T.ih7 k le_rfl,FreeGroup.invRev_append,FreeGroup.invRev_append,
      List.append_assoc]

theorem ChartWords.LongTurn.inv {X Y : Wd m} (h : ChartWords.LongTurn T D X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n) :
    ChartWords.LongTurn T D (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel (by omega) eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

theorem FullTurn.inv (h : FullTurn T D c X Y)
    (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    FullTurn T D c (invRev X) (invRev Y) := by
  obtain ⟨L,U,R,a,S,eq,root,occ,pow,big,out⟩ := h
  obtain ⟨b,e,rb,rev,p,size,o⟩ := invert_data sel hn eq root occ pow out
  exact ⟨_,_,_,b,_,e,rb,rev,p,by rw [size,FreeGroup.invRev_length];exact big,o⟩

theorem Move.inv (h : Move T D q X Y) (sel : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) : Move T D q (invRev X) (invRev Y) :=
  ⟨strip_inv T D hn sel h.1,strip_inv T D hn sel h.2.1,h.2.2.inv sel (by omega)⟩

theorem mirror_move {X Y : Wd m} (sel : D.Rel = Selection.nextRel T k) (hn : 229 ≤ n)
    (h : Move T D 83 X Y) : Move T D 83 (invRev X) (invRev Y) :=
  h.inv sel (by omega)

theorem Connected.inv (h : Connected T D q X Y) (sel : D.Rel = Selection.nextRel T k)
    (hn : 110 ≤ n) : Connected T D q (invRev X) (invRev Y) := by
  induction h with
  | rel a b h => exact .rel _ _ (h.inv sel hn)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

end Burnside253.Paths
