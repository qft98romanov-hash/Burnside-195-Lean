-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.GlueHeads
import Burnside253.GlueIndexShift
import Burnside253.GlueVertex
import Burnside253.HubRecognition

/-! From the geometry of maximal readings to head comparison. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Records

theorem prefix_match (h : Records g A) (hf : Records f B) (ix : Index F N p X)
    (iy : Index F M q Y) [Forward ix P.length] [Forward iy P.length] (ex : X.w = P++U) (ey : Y.w = P++W)
    (endOn : On N u) (last : (X.s u).stop < P.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) : PrefixMatch A B u := by
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ u) :=
    ix.prefix_sites iy ex ey endOn last j ⟨lo,hi.trans endOn.2⟩ hi
  refine ⟨h.isOn.mpr endOn,hf.isOn.mpr (mks u endOn.1 le_rfl).1,?_,?_⟩
  · intro j lo hi
    obtain ⟨oy,_,per⟩ := mks j lo hi
    rw [h.period _ (h.isOn.mpr ⟨lo,hi.trans endOn.2⟩),hf.period _ (hf.isOn.mpr oy),per]
  · intro j lo hi
    have nxt : On N (j+1) := ⟨by omega,Nat.le_trans hi endOn.2⟩
    have b := (ix.le_stop nxt endOn hi).trans last.le
    apply h.prefix_entry hf ⟨lo,hi.le.trans endOn.2⟩ nxt (mks (j+1) nxt.1 hi).1 _ _ tg tf
    · rw [ex,ey,List.take_append_of_le_length b,List.take_append_of_le_length b]
    · exact fun a l z => (mks a l (z.trans hi)).2

end Records
end Burnside253.Paths.Track
