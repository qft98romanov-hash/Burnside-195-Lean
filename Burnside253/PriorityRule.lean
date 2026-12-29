-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityPosition

/-! Centre from the two left endpoints. An empty allowed set is handled
by a dummy zero. It is never used at an active position of a valid chain. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State SetB)
variable {m n k N i j u q K r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p : ℕ → ℕ}
    {O : Config m} {L a U : Wd m}

namespace Cube
variable (g : Cube T D hn N p O)

def selectEnd (s : Bool) (L : SetB) (c : Bool → ℤ) :=
  if L false then
    if L true then (if s then min (c false) (c true) else max (c false) (c true))
    else c false
  else if L true then c true else 0

noncomputable def leftAt (j : ℕ) (b l : Bool) :=
  g.coord (patch j l b false) j

noncomputable def center (j : ℕ) (L : SetB) :=
  selectEnd false L (g.leftAt j false) + selectEnd true L (g.leftAt j true)

noncomputable def priority (code : Wd m → ℕ) : Priorities :=
  fun j L _ => Priority.winner code (O.phase p j) ((n:ℤ)*p j) (g.center j L)

/-- The choice of the right neighbour has no effect on the left
coordinate, even if other distant positions are changed simultaneously. -/
theorem coord_left {x y : State} (l : On N i) (r : On N (i+1))
    (bl : x i = y i) (br : x (i+1) = y (i+1)) :
    g.coord x (i+1) = g.coord y (i+1) :=
  g.consecutive g l r l r rfl rfl bl br (z:=1) (by rw [one_mul]) (by rw [one_mul])

theorem actual_left (hj : On N j) (pos : 1 < j) (x : State) :
    g.coord x j = g.leftAt j (x j) (x (j-1)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.1.ne'
  apply g.coord_left (i:=i) ⟨by omega,by have := hj.2;omega⟩ hj
  · simp [patch]
  · simp [patch]

end Cube

namespace LongList
variable (h : LongList N O p i r L a q K u) (g : Cube T D hn N p O)
include h

theorem data (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i ≤ j) (hi : j ≤ i+u*r) :
    O.phase p j = O.phase p (j+r) ∧
    T.toTower.cls k (O.pre (j+r)) = T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (O.pre j) := by
  obtain ⟨_,l,r,b⟩ := h.block j lo hi
  exact O.vertex_period T e l r (h.periods _ lo hi) b

theorem left_coords (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) (b : Bool) :
    g.leftAt j b = g.leftAt (j+r) b := by
  have pos := h.first
  have top : (u+1)*r=u*r+r := Nat.succ_mul u r
  obtain ⟨ha,ea⟩ := h.data (T:=T) (j:=j-1) e (by omega) (by omega)
  obtain ⟨hb,eb⟩ := h.data (T:=T) e lo.le hi
  funext l
  let x := Cube.patch j l b false
  let y := Cube.patch (j+r) l b false
  have bl : x (j-1) = y (j-1+r) := by
    simp [x,y,Cube.patch,show j-1 ≠ j by omega,
      show j-1+r=j+r-1 by omega,show j+r-1 ≠ j+r by omega]
  have br : x j = y (j+r) := by simp [x,y,Cube.patch]
  have key := g.consecutive g (x:=x) (y:=y) (h.valid (j:=j-1) (by omega) (by omega))
    (h.valid (by omega) (by omega)) (h.valid (j:=j-1+r) (by omega) (by omega))
    (h.valid (by omega) (by omega)) ha
  rw [show j-1+1=j by omega,show j-1+r+1=j+r by omega] at key
  exact key hb bl br ea eb

theorem tie (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j ≤ i+u*r) (code : Wd m → ℕ) :
    g.priority code j = g.priority code (j+r) := by
  funext s t
  unfold Cube.priority Cube.center
  rw [(h.data (T:=T) e lo.le hi).1,h.periods _ lo.le hi,
    h.left_coords g e lo hi false,h.left_coords g e lo hi true]

end LongList
end Burnside253.Paths.Track
