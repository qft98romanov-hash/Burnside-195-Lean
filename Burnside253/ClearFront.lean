-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearResidue
import Burnside253.ClearTerminal
import Burnside253.ClearMark

/-! Apply the phase obstruction to a full cyclic mark of the actual
word at any position of the grid, including the final mark. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Windows.Terminal
open FreeGroup (invRev)
variable {m n k i b s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z F G : Wd m} {y V : Line (Fin m × Bool)}

theorem CyclicMark.length_eq (h : CyclicMark T one W a P Q i) :
    W.length = P.length+Q.length := by
  simpa only [List.length_rotate,List.length_append] using congrArg List.length h.word

theorem CyclicMark.position (h : CyclicMark T one W a P Q i)
    (vp : V.p = W.length)
    (cell : ∀ j, j < W.length → (W.rotate i)[j]? = some (V.letter (s+j))) :
    ∃ x, (nextRoots T one).family.current x ∧ x.p = a.length ∧ Match V x s P.length ∧
      (P.length < V.p → V.letter (s+V.p-1) ≠ x.letter (s+x.p-1)) := by
  have ha := (nextRoots T one).primitive _ h.root
  have pos := ha.length_pos
  have len := h.length_eq
  obtain ⟨r,rd⟩ := h.power.letters
  obtain ⟨u,align'⟩ := Windows.align ha r 0 s
  let x := lineOf a ha u
  have txt (j : ℕ) (hj : j < P.length) : P[j]? = some (x.letter (s+j)) := by
    unfold x
    rw [align',zero_add,lineOf_pw,rd _ hj]
  refine ⟨x,⟨_,h.root,u,rfl⟩,rfl,?_,?_⟩
  · intro j lo hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le lo
    have e := cell d (by omega)
    rw [h.word,List.getElem?_append_left (by omega),txt _ (by omega)] at e
    exact (Option.some.inj e).symm
  · intro lt same
    have q : Q ≠ [] := by intro nil;rw [nil,List.length_nil] at len;omega
    let z := Q.getLast q
    have split : Q = Q.dropLast++[z] := (List.dropLast_concat_getLast q).symm
    have last : some z = some (x.letter (s+a.length-1)) := by
      have e := cell (W.length-1) (by omega)
      rw [h.word,split,←List.append_assoc,List.getElem?_append_right
        (by rw [List.length_append,List.length_dropLast];omega),
        show W.length-1-(P++Q.dropLast).length = 0 by
          rw [List.length_append,List.length_dropLast];omega,
        show s+(W.length-1)=s+V.p-1 by omega,same] at e
      exact e
    apply h.left _ _ split
    apply fracPower_of_letters pos (ρ:=u+(s+a.length-1))
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero,←lineOf_pw ha]
      exact last
    | succ j =>
      rw [List.length_cons] at hj
      rw [List.getElem?_cons_succ,txt _ (by omega),show u+(s+a.length-1)+(j+1)=u+(s+j)+a.length by omega,
        pw_add_length,lineOf_pw]

theorem CyclicMark.front (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Z = F++ten W++G)
    (at_grid : s = F.length+i+t*W.length)
    (fin : s+(W.length+2*a.length) ≤ F.length+10*W.length)
    (cy : (nextRoots T one).family.current y)
    (rd : Reads Z y s (s+(W.length+2*a.length))) : False := by
  obtain ⟨V,vp,rv⟩ := ten_reads hw F G
  rw [eq] at rd
  have cell (j : ℕ) (hj : j < W.length) : (W.rotate i)[j]? = some (V.letter (s+j)) := by
    have bound : i+t*W.length+j < 10*W.length := by omega
    have e := rv.at_pos (F.length+(i+t*W.length+j)) (by omega) (by omega)
    rw [at_middle _ _ _ (by rw [length_flatten_replicate];omega),
      Sec72.getElem?_pow bound,show F.length+(i+t*W.length+j)=s+j by omega,
      show i+t*W.length+j=j+i+t*W.length by omega,
      periodic_add_mul (pw_add_length W)] at e
    rwa [←pw_of_lt (by rw [List.length_rotate];exact hj),Sec72.pw_rotate]
  obtain ⟨x,cx,xp,hx,block⟩ := h.position vp cell
  have len := h.length_eq
  have start := h.start
  apply terminal_forward cx cy hx (by omega) (by omega) block
  intro j lo hi
  exact Option.some.inj ((rv.at_pos j (by omega) (by omega)).symm.trans
    (rd.at_pos j lo (by omega)))

end Burnside253.Paths.Hub

