-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearGate
import Burnside253.CornerOverlap
import Burnside253.SpliceFit
import Burnside253.GlueHidden

/-! A periodic line filling the short initial overlap has period larger
than the central one. Otherwise its own shift fills the part missing
from the small shift inherited from the long contact. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l i w : ℕ}

theorem near_trace (cx : S.current x) (cy : S.current y)
    (xy : x.p < y.p) (yw : Match x y l w)
    (late : 115*x.p < l+w) (early : l < i+103*x.p) (short : i < 2*x.p)
    (nz : x ≠ z) (zi : Match x z 0 i) :
    x.p < z.p := by
  have q := (overlap cx cy (fun e => xy.ne (congrArg Line.p e)) yw)
  have space : y.p < 10*x.p := by
    by_contra! bad
    exact S.exclude cx cy bad l l (fun j hj => yw _ (by omega) (by omega))
  have cap := q.1
  have more := q.2.1
  have low : x.p+z.p > i := lt_of_not_ge (fun h => nz (eq_of_sum zi h))
  by_contra! bad
  have less : z.p < x.p := lt_of_le_of_ne bad (fun e => nz (eq_of_one zi e.symm (by omega)))
  let d := 10*x.p-y.p
  let e := x.p-z.p
  have hd : y.p+d=10*x.p := by unfold d;omega
  have he : z.p+e=x.p := by unfold e;omega
  have part := yw.short_shift 0 hd
  rw [zero_mul,Nat.add_zero] at part
  have pre : ∀ j, 114*x.p ≤ j → j < 113*x.p+i → x.letter (j+e) = x.letter j := by
    intro j lo hi
    let z₀ := j-114*x.p
    have eq : j=z₀+114*x.p := by unfold z₀;omega
    rw [eq,Nat.add_right_comm,periodic_add_mul x.periodic,periodic_add_mul x.periodic]
    rw [←x.periodic z₀,←he,←Nat.add_assoc,Nat.add_right_comm,zi (z₀+e+z.p) (by omega) (by omega),z.periodic]
    exact zi (z₀+e) (by omega) (by omega)
  have imp := x.two_shifts (by omega : 0<d) (by omega : 0<e) part pre (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {T' : TowerFull m n 10 0 ((k+1 : ℕ) : ℕ∞)}
  {a b C W I Z c : Wd m}

set_option maxHeartbeats 1000000 in
theorem old_long (lb : 195 ≤ n) (ha : Selection.Root T' (k+1) a)
    (hb : Selection.Root T' (k+1) b) (lt : a.length < b.length)
    (sub : C++W <+: (List.replicate n a).flatten)
    (late : 115*a.length < C.length+W.length) (fr : FracPower b W)
    (ip : I <+: (List.replicate n a).flatten)
    (short : I.length < 2*a.length) (early : C.length < I.length+103*a.length)
    (na : NewFree T a) (old : Z ∈ T.Can k) (hit : ten a <:+: Z)
    (hc : c ∈ roots (withRoots T) n) (fi : FracPower c I) :
    a.length < c.length := by
  let O := (List.replicate n a).flatten
  have one : 1 ≤ n := by omega
  have rc : Selection.Root T k c := (Selection.root_iff one).mp hc
  have le := sub.length_le
  have ip0 := ip.length_le
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] O []).mp (show FracPower a O from ⟨n,List.infix_refl _⟩)
  obtain ⟨L,hL⟩ := sub
  obtain ⟨s,y⟩ := (frac_iff hb.prim C W L).mp fr
  obtain ⟨R,hR⟩ := ip
  obtain ⟨t,z⟩ := (frac_iff rc.prim [] I R).mp fi
  have cx : (nextRoots T' one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T' one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have nz : lineOf a ha.prim r ≠ lineOf c rc.prim t := by
    intro eq
    rw [eq] at x
    have fi' := (frac_iff rc.prim [] O []).mpr ⟨t,x⟩
    have size := splice_overlap one (D:=withRoots T) rfl na.1 na.2.2 old hit hc
      (show FracPower a O from ⟨n,List.infix_refl _⟩) fi'
    unfold O at size
    rw [length_flatten_replicate] at size
    have := Nat.mul_le_mul_right a.length lb
    omega
  simp only [List.nil_append,List.length_nil,Nat.zero_add,List.append_nil] at x z
  rw [hL] at y
  rw [hR] at z
  rw [List.length_append] at le
  have xy : Match (lineOf a ha.prim r) (lineOf b hb.prim s) C.length W.length := by
    rw [←Nat.add_sub_cancel_left C.length W.length]
    exact x.common y (by omega) le_rfl le le_rfl
  have xz : Match (lineOf a ha.prim r) (lineOf c rc.prim t) 0 I.length := by
    rw [←Nat.sub_zero I.length]
    exact x.common z le_rfl le_rfl ip0 le_rfl
  exact near_trace cx cy lt xy late early short nz xz

#print axioms old_long
end Burnside253.Paths.WindowTurn
