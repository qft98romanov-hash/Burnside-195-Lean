-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearTerminalRev

/-! The root in the phase of a cyclic mark, its terminal remainder,
and the period bound for every current reading through the mark. -/
namespace Burnside253.Paths.Hub.CyclicMark
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k i s t z : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a b P Q R Z : Wd m} {y : Line (Fin m × Bool)}

theorem phase_root (h : CyclicMark T one W a P Q i) :
    ∃ b ∈ (nextRoots T one).set, b.length = a.length ∧
      ∃ R, R <+: b ∧ R.length < b.length ∧ P = ten b ++ R := by
  have pos := (nextRoots T one).primitive _ h.root
  obtain ⟨j,M,pre⟩ := S44b.frac_prefix_rot pos.length_pos h.power
  let b := a.rotate j
  have size : b.length = a.length := List.length_rotate a j
  have hit : b ∈ (nextRoots T one).set := (nextRoots T one).rotate _ h.root j
  have start := h.start
  have stop := h.stop
  have lower : ten b <+: P :=
    S44b.prefix_pow_comparable (List.prefix_refl _) pre
      (by rw [ten,length_flatten_replicate,size];exact start)
  have upper : P <+: (List.replicate (10+1) b).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,size];exact stop.le)
  obtain ⟨R,eq⟩ := lower
  obtain ⟨U,up⟩ := upper
  have base : R <+: b := by
    rw [←eq,List.append_assoc,S71d.pow_succ_eq'] at up
    exact ⟨U,List.append_cancel_left up⟩
  have len := congrArg List.length eq
  rw [List.length_append,ten,length_flatten_replicate] at len
  exact ⟨b,hit,size,R,base,by omega,eq.symm⟩

theorem remainder_pos (h : CyclicMark T one W a P Q i)
    (hw : Primitive W) (nil : Q = []) (eq : P = ten b ++ R) : 0 < R.length := by
  by_contra! small
  have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small)
  have rot : W.rotate i = ten b := by
    rw [h.word,nil,eq,empty,List.append_nil,List.append_nil]
  have := L515.primitive_rotate hw i b 10 rot
  omega

theorem full_phase (h : CyclicMark T one W a P [] i) (hw : Primitive W) :
    ∃ b ∈ (nextRoots T one).set, b.length = a.length ∧
      ∃ R, R <+: b ∧ 0 < R.length ∧ R.length < b.length ∧ P = ten b ++ R := by
  obtain ⟨b,hit,size,R,pre,lt,eq⟩ := h.phase_root
  exact ⟨b,hit,size,R,pre,h.remainder_pos hw rfl eq,lt,eq⟩

theorem period_of_letters (h : CyclicMark T one W a P Q i)
    (cy : (nextRoots T one).family.current y)
    (rd : ∀ j, j < 10*a.length → P[j]? = some (y.letter (z+j))) : y.p < 10*a.length := by
  obtain ⟨r,hp⟩ := h.power.letters
  have start := h.start
  let x := lineOf a ((nextRoots T one).primitive _ h.root) r
  have cx : (nextRoots T one).family.current x := ⟨a,h.root,r,rfl⟩
  by_contra! bad
  apply (nextRoots T one).family.exclude cx cy bad 0 z
  intro j hj
  change j < 10*a.length at hj
  apply Option.some.inj
  unfold x
  rw [Nat.zero_add,lineOf_pw,←hp _ (by omega),rd _ hj]

theorem read_period (h : CyclicMark T one W a P Q i)
    (cy : (nextRoots T one).family.current y) (rd : Reads Z y s t)
    (lo : s ≤ z) (hi : z+P.length ≤ t)
    (cell : ∀ j, j < P.length → Z[z+j]? = P[j]?) : y.p < 10*a.length := by
  have start := h.start
  apply h.period_of_letters (z:=z) cy
  intro j hj
  rw [←cell _ (by omega),rd.at_pos _ (by omega) (by omega)]

theorem frac_period (h : CyclicMark T one W a P Q i)
    (root : b ∈ (nextRoots T one).set) (fr : FracPower b P) : b.length < 10*a.length := by
  obtain ⟨r,hp⟩ := fr.letters
  have start := h.start
  let y := lineOf b ((nextRoots T one).primitive _ root) r
  have cy : (nextRoots T one).family.current y := ⟨b,root,r,rfl⟩
  apply h.period_of_letters (z:=0) cy
  intro j hj
  unfold y
  rw [Nat.zero_add,lineOf_pw,hp _ (by omega)]

end Burnside253.Paths.Hub.CyclicMark

