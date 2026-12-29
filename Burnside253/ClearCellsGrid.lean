-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearCells
import Burnside253.ClearTerminal
import Burnside253.ClearMark

/-! The terminal estimates leave six consecutive complete markers
between the two flanks. The two outside ones serve as guards. -/
namespace Burnside253.Windows.Terminal
variable {q h v w ρ b e : ℕ}

theorem six_between (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e)) :
    let G := grid q h v w pos fit
    ∃ i, i+5 < G.size ∧ b ≤ G.lo i ∧ G.hi (i+5) ≤ e ∧
      G.hi i ≤ G.lo (i+5) ∧ 4 ≤ G.whole (G.hi i) (G.lo (i+5)) := by
  let G := grid q h v w pos fit
  have all : G.whole q (q+10*v) = 9+delta h v w := total phase pos fit
  have sides := bound phase pos fit big left right
  have enough : 6 ≤ G.whole b e := by
    have cut1 := G.one_cut q b (q+10*v)
    have cut2 := G.one_cut b e (q+10*v)
    change G.whole q b + G.whole e (q+10*v) ≤ 1+delta h v w at sides
    omega
  unfold Grid.whole at enough
  let i := G.starts b
  obtain ⟨last,_,high⟩ := (G.contains_iff (a:=b) (b:=e) (i:=i+5)).mpr
    ⟨by unfold i;omega,by unfold i;omega⟩
  have low := ((G.contains_iff (a:=b) (b:=e) (i:=i)).mpr
    ⟨le_rfl,by unfold i;omega⟩).2.1
  have pre : G.starts (G.hi i) ≤ i+1 := by
    by_contra! bad
    exact (G.starts_spec.mp bad).2.not_ge (next_cell G i)
  have post : i+4 < G.ends (G.lo (i+5)) :=
    G.ends_spec.mpr ⟨by omega,next_cell G (i+4)⟩
  have mid := G.ends_le_starts (G.lo (i+5))
  have lt : G.hi i ≤ G.lo (i+5) := by
    by_contra! bad
    have := G.starts_mono bad.le
    omega
  exact ⟨i,last,low,high,lt,by change 4 ≤ G.ends (G.lo (i+5))-G.starts (G.hi i);omega⟩

end Burnside253.Windows.Terminal

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (State)
open Windows.Terminal (back grid endOK)
variable {m n k N i j r s c d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p : ℕ → ℕ} {O Y : Config m} {x : State}
    {P Q a F G W Z : Wd m}

namespace Hub.CyclicMark
theorem mark_pos (mark : CyclicMark T one W a P Q i) : 0 < P.length := by
  have := ((nextRoots T one).primitive a mark.root).length_pos
  have := mark.start
  omega

theorem mark_fit (mark : CyclicMark T one W a P Q i) : P.length ≤ W.length := by
  have := congrArg List.length mark.word
  rw [List.length_rotate,List.length_append] at this
  omega

/-- Place ten periods at the start of any complete mark. This includes
index nine whenever the partial final turn is long enough. -/
theorem mark_gate (mark : CyclicMark T one W a P Q i) (eq : Z = F++ten W++G)
    (base : F.length+i+r*W.length+P.length ≤ F.length+10*W.length) :
    ClearGate (nextRoots T one) Z (F.length+i+r*W.length)
      (F.length+i+r*W.length+10*a.length) := by
  let t := F.length+i+r*W.length
  have hp := (nextRoots T one).primitive a mark.root
  have long := mark.start
  obtain ⟨u,occ⟩ := mark.power.letters
  obtain ⟨b,shift⟩ := Windows.align hp u 0 t
  have len : Z.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  refine ⟨lineOf a hp b,⟨_,mark.root,b,rfl⟩,rfl,?_⟩
  change Reads Z _ t (t+10*a.length)
  refine ⟨by omega,by unfold t;omega,?_⟩
  intro l lo hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  have lt : k < P.length := by omega
  have le : k < (W.rotate i).length := by rw [mark.word,List.length_append];omega
  have bd : k+i+r*W.length < 10*W.length := by omega
  rw [shift,lineOf_pw,Nat.zero_add,←occ k lt,eq,
    show t+k=F.length+(k+i+r*W.length) by unfold t;omega,
    at_middle _ _ _ (by rw [ten,length_flatten_replicate];omega),ten,
    Sec72.getElem?_pow bd,periodic_add_mul (pw_add_length W),←Sec72.pw_rotate,
    pw_of_lt le,mark.word,List.getElem?_append_left lt]

end Hub.CyclicMark
end Burnside253.Paths
