import Burnside253.DonorLowStreams
import Burnside253.NextNoRigid
-- SPDX-License-Identifier: GPL-3.0-only

/-! A maximal cyclic reading in the absence of a rigid rotation. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {W a P Q Z : Wd m}

def Soft (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ i, i < W.length → ¬Rigid (nextRoots T one) (W.rotate i)

def Stream12 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower a P → P.length < 12*a.length ∧
      (11*a.length ≤ P.length → 10*a.length < W.length ∧ W.length < 11*a.length)

theorem Stream12.short (st : Stream12 T one W) :
    ∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
      FracPower W P → FracPower a P → P.length < 12*a.length :=
  by intro b ha P pw pa; exact (st ha pw pa).1

theorem Soft.stream12 (none : Soft T one W) (hw : NewFree T W)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) : Stream12 T one W := by
  intro a root P pw pa
  have lt := (hw.stream_bounds one old sub root pw pa).1
  by_cases long : 11*a.length ≤ W.length
  swap
  · omega
  have part := (List.take_prefix (11*a.length) P).isInfix
  have len : (P.take (11*a.length)).length = min (11*a.length) P.length := List.length_take
  have := (nextRoots T one).short_of_no_rigid hw.1 none root
    (Sec72.fracPower_infix pw part) (Sec72.fracPower_infix pa part) (by omega)
  omega

structure CyclicMark (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (W a P Q : Wd m) (i : ℕ) : Prop where
  root : a ∈ (nextRoots T one).set
  phase : i < W.length
  word : W.rotate i = P++Q
  power : FracPower a P
  start : 10*a.length ≤ P.length
  stop : P.length < 11*a.length
  right : ∀ x R, Q = x::R → ¬FracPower a (P++[x])
  left : ∀ R x, Q = R++[x] → ¬FracPower a (x::P)

private def hit (W a : Wd m) (d : ℕ) : Prop :=
  ∃ i P Q, W.rotate i = P++Q ∧ FracPower a P ∧ P.length = d

theorem Soft.mark (none : Soft T one W) (hw : NewFree T W)
    (old : Z ∈ T.Can k) (sub : ten W <:+: Z) :
    ∃ a P Q i, CyclicMark T one W a P Q i := by
  classical
  obtain ⟨a,ha,⟨z,L,R,e⟩,fit⟩ := hw.hidden_root one old sub
  have root : a ∈ (nextRoots T one).set := ha
  let d := Nat.findGreatest (hit W a) W.length
  have lo : 10*a.length ≤ d := by
    by_contra! bad
    apply Nat.findGreatest_is_greatest bad fit
    refine ⟨z+L.length,ten a,R++L,?_,⟨10,List.infix_refl _⟩,length_flatten_replicate ..⟩
    rw [←List.rotate_rotate,←e,List.append_assoc,List.rotate_append_length_eq,List.append_assoc]
  have nz := ha.prim.length_pos
  obtain ⟨j,P,Q,h,pw,hp⟩ := show hit W a d from Nat.findGreatest_of_ne_zero rfl (by omega)
  have len := congrArg List.length h
  rw [List.length_rotate,List.length_append] at len
  have taut : FracPower W P := S44b.frac_of_rotate j
    ⟨1,by rw [S41.pow_one,h];exact (List.prefix_append _ _).isInfix⟩
  have small := (nextRoots T one).short_of_no_rigid hw.1 none root taut pw (by omega)
  refine ⟨a,P,Q,j%W.length,root,Nat.mod_lt _ hw.1.length_pos,
    by rw [List.rotate_mod,h],pw,by omega,small,?_,?_⟩
  · intro x R eq fr
    rw [eq,List.length_cons] at len
    apply Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega : d+1 ≤ W.length)
    exact ⟨j,P++[x],R,by rw [h,eq,List.append_assoc];rfl,fr,by simp [hp]⟩
  · intro R x eq fr
    rw [eq,List.length_append,List.length_singleton] at len
    apply Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega : d+1 ≤ W.length)
    refine ⟨j+(P++R).length,x::P,R,?_,fr,by simp [hp]⟩
    rw [←List.rotate_rotate,h,eq,←List.append_assoc,List.rotate_append_length_eq]
    rfl

end Burnside253.Paths.Hub

