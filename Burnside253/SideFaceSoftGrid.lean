-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceTerminal
import Burnside253.SideGridPrefix
import Burnside253.ClearTerminalPhase

/-! The soft grid uses only the maximal cyclic mark in each rotation.
Its cells are not rigid. The intervening gap plus the beginning of the
next cell supply the obstruction to a single current reading. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Windows.Terminal (grid)
open Square (Bar Span)
variable {m n k i j N M z f c d π l b : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {P Q a F G W X : Wd m}

namespace Hub.CyclicMark
variable (mark : CyclicMark T one W a P Q i)

abbrev sheet (mark : CyclicMark T one W a P Q i) (s : ℕ) : Grid :=
  grid s i W.length P.length mark.mark_pos mark.mark_fit

theorem cells (eq : X = F++ten W++G) : Cells X P (mark.sheet F.length) := by
  refine ⟨rfl,?_⟩
  intro t ht u hu
  change t < 9+Terminal.delta i W.length P.length at ht
  have large := Nat.mul_le_mul_right W.length
    (show t ≤ 8+Terminal.delta i W.length P.length by omega)
  have bound := (Terminal.back_spec mark.phase mark.mark_pos mark.mark_fit).2.1
  have fit := mark.mark_fit
  have room : i+t*W.length+u < 10*W.length := by omega
  change X[F.length+i+t*W.length+u]? = P[u]?
  rw [eq,show F.length+i+t*W.length+u=F.length+(i+t*W.length+u) by omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),ten,Sec72.getElem?_pow room,
    show i+t*W.length+u=u+i+t*W.length by omega,periodic_add_mul (pw_add_length W),
    ← Sec72.pw_rotate,pw_of_lt (show u < (W.rotate i).length by rw [List.length_rotate];omega),mark.word,
    List.getElem?_append_left hu]

theorem no_pair (hw : Primitive W) (eq : X = F++ten W++G)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads X x l b)
    (early : l ≤ (mark.sheet F.length).lo j) (late : (mark.sheet F.length).hi (j+1) ≤ b)
    (bound : (mark.sheet F.length).hi (j+1) ≤ F.length+10*W.length) : False := by
  have sz : (mark.sheet F.length).hi (j+1) =
      (mark.sheet F.length).lo j + W.length + P.length := by
    simp only [sheet,grid,Grid.lo,Grid.hi,Nat.add_mul,Nat.one_mul,Nat.add_assoc]
  have big := mark.start
  apply mark.front hw eq (s:=(mark.sheet F.length).lo j) (t:=j) rfl (by omega) cx
  exact rd.restrict early (by omega) (by omega)
end Hub.CyclicMark

namespace Track
variable {B : Wd m}

theorem GridSlice.soft_blocked (s : GridSlice B Y.w c π d)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+1) ≤ d)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads B x l b) (early : l ≤ π+((mark.sheet F.length).lo j-c))
    (late : π+((mark.sheet F.length).hi (j+1)-c) ≤ b) : False := by
  let H := mark.sheet F.length
  have ord : H.lo j ≤ H.hi (j+1) :=
    (Nat.le_add_right _ _).trans ((next_cell H j).trans (Nat.le_add_right _ _))
  unfold H at ord
  have part := rd.restrict early (show π+((mark.sheet F.length).lo j-c) ≤ π+((mark.sheet F.length).hi (j+1)-c) by omega) late
  obtain ⟨y,cy,_,read⟩ := s.transfer cx part (by omega) (by omega)
  exact mark.no_pair (j:=j) hw eq cy read (by omega) (by omega) (fin.trans hi)

/-- A later input site cannot start before two consecutive copied marks.
The same statement applies to the common prefix of a second word. -/
theorem Index.soft_start (ix : Index (nextRoots T one) N p O) [Directed ix]
    (on : On N z) (after : On N l) (lt : z < l)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w Y.w c π d) (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (early : c ≤ (mark.sheet F.length).lo j) (late : (mark.sheet F.length).hi (j+1) ≤ d) :
    π+((mark.sheet F.length).lo j-c) < (O.s l).start := by
  have exit := ix.grid_exit on after lt side s stream eq lo hi
  obtain ⟨u,hit,span,per⟩ := ix.label after
  have bar : Bar (nextRoots T one) O.w (p l) (O.s l) := by
    rw [span,per];exact Square.marked_bar hit
  obtain ⟨_,x,cx,_,run⟩ := bar
  by_contra! bad
  exact s.soft_blocked mark hw eq hi early late cx run.toReads bad (by omega)

end Track
end Burnside253.Paths
