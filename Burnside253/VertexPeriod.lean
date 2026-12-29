-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube

/-! Shifting a marked position by one copy of a repeated word.
The word statements require no canonicality or primitivity assumption.
The identity of prefix classes holds in the old group at every rank. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k q z d j r N : ℕ} {L a U W : Wd m}
    {p : ℕ → ℕ} {F : Roots (Fin m × Bool)}

/-- The prefix of length z+|a| in the block is a copy of a followed by
the same z-letter prefix that occurs at the start of the block. -/
theorem block_prefix (U : Wd m) (h : z+a.length ≤ q*a.length) :
    ((List.replicate q a).flatten++U).take (z+a.length) =
      a ++ ((List.replicate q a).flatten++U).take z := by
  cases q with
  | zero =>
    simp only [Nat.zero_mul] at h
    have e : a = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e]
  | succ q =>
    rw [Nat.succ_mul] at h
    have small : z ≤ (List.replicate q a).flatten.length := by
      rw [length_flatten_replicate]; omega
    conv => lhs; rw [S71d.pow_succ_eq,List.append_assoc,Nat.add_comm z a.length,
      List.take_length_add_append,List.take_append_of_le_length small]
    rw [S71d.pow_succ_eq',List.append_assoc,List.take_append_of_le_length small]

/-- Every window contained in both translates reads the same word. -/
theorem block_window (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length+d ≤ q*a.length) :
    (W.drop (L.length+z)).take d = (W.drop (L.length+(z+a.length))).take d := by
  have f := congrArg (List.drop (a.length+z))
    (block_prefix (z:=z+d) (a:=a) (q:=q) U (by omega))
  rw [List.drop_take,List.drop_length_add_append,List.drop_take,
      show z+d+a.length-(a.length+z) = d by omega,
      show z+d-z = d by omega] at f
  rw [e,List.append_assoc,List.drop_length_add_append,List.drop_length_add_append,
    Nat.add_comm z a.length]
  exact f.symm

theorem block_letter (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length < q*a.length) :
    W[L.length+z]? = W[L.length+(z+a.length)]? := by
  have eq := congrArg List.head? (block_window (d:=1) e h)
  simpa only [List.head?_take,List.head?_drop,ite_eq_right (by decide : 1 ≠ 0)] using eq

/-- The prefix class acquires the conjugate of the period, on the left. -/
theorem block_class (T : TowerFull m n 10 0 (k : ℕ∞))
    (e : W = L++(List.replicate q a).flatten++U)
    (h : z+a.length ≤ q*a.length) :
    T.toTower.cls k (W.take (L.length+(z+a.length))) =
      T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (W.take (L.length+z)) := by
  rw [e,List.append_assoc,List.take_length_add_append,List.take_length_add_append,
    block_prefix U h]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem Config.vertex_period (O : Config m) (T : TowerFull m n 10 0 (k : ℕ∞))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r)) (b : z+a.length+p j ≤ q*a.length) :
    (O.w.drop (O.s j).start).take (p j) = (O.w.drop (O.s (j+r)).start).take (p (j+r)) ∧
    T.toTower.cls k (O.w.take (O.s (j+r)).start) =
      T.toTower.cls k (L++a++invRev L) * T.toTower.cls k (O.w.take (O.s j).start) := by
  rw [s,s',← hp]
  exact ⟨block_window e b,block_class T e (by omega)⟩

/-- Bars with the same period and the same letters through the first
right boundary must end together. It is enough to compare the letter
at the boundary with the one a period before it. -/
private theorem width_le {I J : Span} {t : ℕ}
    (hi : Bar F W t I) (hj : Bar F W t J)
    (copy : ∀ x, x ≤ min I.width J.width → W[I.start+x]? = W[J.start+x]?) :
    J.width ≤ I.width := by
  by_contra! bad
  have tp := hi.pos
  obtain ⟨li,u,_,pu,ri⟩ := hi
  obtain ⟨_,v,_,pv,rj⟩ := hj
  let x := I.width-t
  have xlt : x < I.width := by unfold x; omega
  have ueq : u.letter I.stop = u.letter (I.start+x) := by
    rw [show I.stop = I.start+x+u.p by unfold Span.stop x; omega,u.periodic]
  have veq : v.letter (J.start+I.width) = v.letter (J.start+x) := by
    rw [show J.start+I.width = J.start+x+v.p by unfold x; omega,v.periodic]
  apply ri.right
  calc
    W[I.stop]? = W[J.start+I.width]? := copy I.width (by omega)
    _ = some (v.letter (J.start+I.width)) := rj.at_pos _ (by omega) (by unfold Span.stop;omega)
    _ = some (v.letter (J.start+x)) := by rw [veq]
    _ = W[J.start+x]? := (rj.at_pos _ (by omega) (by unfold Span.stop;omega)).symm
    _ = W[I.start+x]? := (copy x (by omega)).symm
    _ = some (u.letter (I.start+x)) := ri.at_pos _ (by omega) (by unfold Span.stop;omega)
    _ = some (u.letter I.stop) := by rw [ueq]

/-- If a period shift keeps the first right boundary in the block,
the entire marked reading has the same length in both positions. -/
theorem Ordered.period_width {O : Config m} (ord : Ordered F N p O)
    (hj : On N j) (hj' : On N (j+r))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r))
    (b : z+a.length+min (O.s j).width (O.s (j+r)).width < q*a.length) :
    (O.s j).width = (O.s (j+r)).width := by
  have bar := ord.bar j hj
  have bar' := ord.bar (j+r) hj'
  rw [← hp] at bar'
  have copy (x : ℕ) (h : x ≤ min (O.s j).width (O.s (j+r)).width) :
      O.w[(O.s j).start+x]? = O.w[(O.s (j+r)).start+x]? := by
    rw [s,s',Nat.add_assoc,Nat.add_assoc,
      show z+a.length+x = z+x+a.length by omega]
    exact block_letter e (by omega)
  exact le_antisymm (width_le bar' bar (fun x h => (copy x (by omega)).symm))
    (width_le bar bar' copy)

/-- The full mark and both neighbouring letters repeat when the
second mark is strictly in the block and the first has a left margin.
The width equality is a conclusion, not an input. -/
theorem Ordered.period_mark {O : Config m} (ord : Ordered F N p O)
    (hj : On N j) (hj' : On N (j+r))
    (e : O.w = L++(List.replicate q a).flatten++U)
    (s : (O.s j).start = L.length+z)
    (s' : (O.s (j+r)).start = L.length+(z+a.length))
    (hp : p j = p (j+r)) (left : 0 < z)
    (b : z+a.length+(O.s (j+r)).width < q*a.length) :
    (O.s j).width = (O.s (j+r)).width ∧
    (O.w.drop (O.s j).start).take (O.s j).width =
      (O.w.drop (O.s (j+r)).start).take (O.s (j+r)).width ∧
    O.w[(O.s j).start-1]? = O.w[(O.s (j+r)).start-1]? ∧
    O.w[(O.s j).stop]? = O.w[(O.s (j+r)).stop]? := by
  have eq := ord.period_width hj hj' e s s' hp (by omega)
  refine ⟨eq,?_,?_,?_⟩
  · rw [s,s',eq]
    exact block_window e b.le
  · rw [s,s',show L.length+z-1 = L.length+(z-1) by omega,
      show L.length+(z+a.length)-1 = L.length+(z-1+a.length) by omega]
    exact block_letter e (by omega)
  · rw [Span.stop,Span.stop,s,s',eq,Nat.add_assoc,Nat.add_assoc,
      show z+a.length+(O.s (j+r)).width = z+(O.s (j+r)).width+a.length by omega]
    exact block_letter e (by omega)

end Burnside253.Paths.Track
