-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeep
import Burnside253.CornerOverlap

/-! At width 31 periods, choose the guard immediately after the last
active overlap if its length exceeds ten periods. The joint two-end
bound rules out any spill across the far end of this run. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open FreeGroup (invRev)
variable {m n k a b B c d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {Z : Wd m} {F : Roots (Fin m × Bool)}

theorem reverse_read {x : Line (Fin m × Bool)}
    (cx : (nextRoots T one).family.current x) (rd : Reads Z x a b) :
    ∃ y, (nextRoots T one).family.current y ∧ y.p=x.p ∧
      Reads (invRev Z) y (Z.length-b) (Z.length-a) := by
  obtain ⟨v,root,u,rfl⟩ := cx
  let L := Z.take a
  let M := (Z.drop a).take (b-a)
  let R := (Z.drop a).drop (b-a)
  have eq : Z = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have le := rd.order
  have ge := rd.bound
  have ll : L.length = a := by unfold L;rw [List.length_take];omega
  have lm : M.length = b-a := by unfold M;rw [List.length_take,List.length_drop];omega
  have lr : R.length = Z.length-b := by unfold R;rw [List.length_drop,List.length_drop];omega
  have fr : FracPower v M := by
    apply (frac_iff root.prim L M R).mpr
    rw [←eq,ll,lm,Nat.add_sub_of_le le]
    exact ⟨u,rd⟩
  have rev := root.inverse le_rfl
  obtain ⟨t,read⟩ := (frac_iff rev.prim (invRev R) (invRev M) (invRev L)).mp
    (fracPower_invRev fr)
  have word : invRev Z = invRev R++invRev M++invRev L := by
    rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  rw [←word,FreeGroup.invRev_length,FreeGroup.invRev_length,lr,lm,
    show Z.length-b+(b-a)=Z.length-a by omega] at read
  exact ⟨_,⟨_,rev,t,rfl⟩,FreeGroup.invRev_length,read⟩

def NoSpill (F : Roots (Fin m × Bool)) (Z : Wd m) (a B c : ℕ) : Prop :=
  ∀ x, F.family.current x → Reads Z x (a+c) (a+B+1) → False

theorem noSpill_eighteen (fst : Bar F Z d ⟨a,B⟩) (wide : 22*d < B) :
    NoSpill F Z a B (11*d) := by
  obtain ⟨_,x,cx,px,rx⟩ := fst
  change Run Z x a (a+B) at rx
  intro z cz rz
  have ne : x ≠ z := fun e => by
    subst z
    exact rx.right (rz.at_pos _ (by omega) (by omega))
  have ov := rx.toReads.common rz (l:=a+11*d) (r:=a+B)
    (by omega) le_rfl le_rfl (by omega)
  have := (overlap cx cz ne ov).1
  omega

theorem noSpill_short (fst : Marked F Z d ⟨a,B⟩ 30)
    (small : c ≤ 20*d) : NoSpill F Z a B c := by
  obtain ⟨x,cx,rfl,rx,t,l,r,cl⟩ := fst
  change Run Z x a (a+B) at rx
  change a ≤ t at l
  change t+30*x.p ≤ a+B at r
  intro z cz rz
  have ne : x ≠ z := fun e => by
    subst z
    exact rx.right (rz.at_pos _ (by omega) (by omega))
  have ov := rx.toReads.common rz (l:=a+c) (r:=a+B)
    (by omega) le_rfl le_rfl (by omega)
  exact ov.no_clean_left cx cz ne (r:=t+20*x.p) (by omega) (by omega)
    ((x.clean_mul t 20).mpr cl)

theorem trim_left (fst : Bar F Z d ⟨a,B⟩) (mark : Marked F Z d ⟨a,B⟩ 30)
    (S : Finset ℕ) (R : ℕ → Span)
    (previous : ∀ i ∈ S, ∃ p, Bar F Z p (R i) ∧ (R i).start < a) :
    ∃ c, 20*d ≤ c ∧ c ≤ 21*d ∧ NoSpill F Z a B c ∧
      ∀ i ∈ S, (R i).stop+10*d ≤ a+c := by
  obtain ⟨x,cx,rfl,rx,t,l,r,cl⟩ := mark
  change Run Z x a (a+B) at rx
  change a ≤ t at l
  change t+30*x.p ≤ a+B at r
  let c := min (t+20*x.p-a) (21*x.p)
  have le : 20*x.p ≤ c := by unfold c;omega
  have hi : c ≤ 21*x.p := by unfold c;omega
  have bd : a+c ≤ t+20*x.p := by unfold c;omega
  refine ⟨c,le,hi,?_,?_⟩
  · intro z cz rz
    have ne : x ≠ z := fun e => by
      subst z
      exact rx.right (rz.at_pos _ (by omega) (by omega))
    have ov := rx.toReads.common rz (l:=a+c) (r:=a+B)
      (by omega) le_rfl le_rfl (by omega)
    exact ov.no_clean_left cx cz ne (r:=t+20*x.p) (by omega) (by omega)
      ((x.clean_mul t 20).mpr cl)
  intro i hi
  obtain ⟨_,bar,low⟩ := previous i hi
  have stop : (R i).stop < a+B := bar.order fst low
  obtain ⟨_,y,cy,_,ry⟩ := bar
  have small := (ry.ordered_overlap rx cy cx low stop).2.1
  by_cases sep : (R i).stop ≤ a
  · omega
  have ne : x ≠ y := fun e => by
    subst y
    have := rx.contains ry.toReads (by omega) (by omega)
    omega
  have ov := rx.toReads.common ry.toReads (l:=a) (r:=(R i).stop)
    le_rfl low.le stop.le le_rfl
  have := ov.clean_left cx cy ne l cl
  unfold c
  omega

end Burnside253.Paths.Track
