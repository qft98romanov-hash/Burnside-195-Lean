-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextStrict
import Burnside253.TransportLong

/-! A long current reading anywhere on the periodic stream can be
moved into three copies of the period. Its maximal extension then
supplies a strict site inside the given tenth power. -/

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
variable {m n k K : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {v : ℕ → ℕ} {Y : Track.Config m}
    {F G W Z a P : Wd m}

/-- The stream of a new free word has less than the sum of the two
periods in common with each current line, and less than two of its own. -/
theorem Hub.NewFree.stream_bounds (ha : NewFree T W) (one : 1 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) (root : a ∈ (nextRoots T one).set)
    (pw : FracPower W P) (pa : FracPower a P) :
    P.length < W.length+a.length ∧ P.length < 2*W.length := by
  have sel : Selection.Root T k a := root
  rw [nextRoots_eq T (withRoots T) one rfl] at root
  refine ⟨?_,splice_overlap one rfl ha.1 ha.2.2 old sub root pw pa⟩
  by_contra! long
  obtain ⟨M,occ⟩ := pw
  obtain ⟨j,d,eq⟩ := fw_power sel.prim (List.length_pos_iff.mp ha.1.length_pos) pa occ long
  have unit := ha.1 _ _ eq
  rw [unit,S41.pow_one] at eq
  apply ha.2.2 (k+1) le_rfl
  rw [setData_rel_succ]
  exact (Selection.root_iff one).mpr (eq.symm ▸ sel.rotate one le_rfl j)

namespace Track.Index

theorem no_long (il : Index (nextRoots T one) K v Y) (core : il.Core) (ha : NewFree T W)
    (old : Y.w ∈ T.Can k) (eq : Y.w = F++ten W++G)
    (none : ∀ i, ¬InsideTen Y K F.length W.length i) :
    ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
      FracPower W P → FracPower a P → P.length < 52*a.length := by
  intro a root P pw pa
  have short := (ha.stream_bounds one old ⟨F,G,eq.symm⟩ root pw pa).2
  obtain ⟨j,d,pre⟩ := S44b.frac_prefix_rot ha.1.length_pos pw
  have two : P <+: (List.replicate 2 (W.rotate j)).flatten :=
    S44b.prefix_pow_comparable pre (List.prefix_refl _)
      (by rw [length_flatten_replicate,List.length_rotate];omega)
  have three := two.isInfix.trans (rotation_infix W j 2)
  by_contra! long
  obtain ⟨i,r,block⟩ := il.long_of_cube (M:=10) (u:=0) core eq (by decide) (by decide)
    ha.1 root pa three le_rfl long
  have last : On K (i+(0+1)*r) := ⟨by have := block.first; omega,block.last⟩
  have first : On K i := ⟨block.first,(Nat.le_add_right _ _).trans last.2⟩
  exact none i ⟨first,block.left,(il.le_stop first last (Nat.le_add_right _ _)).trans_lt block.right⟩

end Track.Index
end Burnside253.Paths
