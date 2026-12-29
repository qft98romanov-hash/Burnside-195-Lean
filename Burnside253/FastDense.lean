-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastMirror
import Burnside253.SoftOpposite

/-! A current stream containing more than ten periods of a shorter
current stream has a dense set of separators. Every three periods
contain one of these separators in its entirety. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a b U W X : Wd m}

def Dense (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) : Prop :=
  ∃ b U, Selection.Root T k b ∧ 9*b.length < a.length ∧ 10*b.length < U.length ∧
    FracPower a U ∧ FracPower b U

theorem Dense.flip (dense : Dense T a) : Dense T (invRev a) := by
  obtain ⟨v,P,hv,small,wide,fp,fv⟩ := dense
  exact ⟨invRev v,invRev P,hv.inverse le_rfl,
    by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length],
    by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length],
    fracPower_invRev fp,fracPower_invRev fv⟩

theorem Dense.extract (dense : Dense T a) (ha : Selection.Root T k a)
    (fr : FracPower a W) (large : 5*a.length ≤ 2*W.length) :
    ∃ v P, Selection.Root T k v ∧ 9*v.length < a.length ∧
      10*v.length < P.length ∧ P <:+: W ∧ FracPower v P := by
  obtain ⟨v,U,hv,small,wide,fp,fv⟩ := dense
  let d := 10*v.length+1
  obtain ⟨P,f,g,len⟩ := seam_factor (d:=d) ha.prim fp fr (by unfold d;omega)
    (by unfold d;omega) (by unfold d;omega)
  exact ⟨_,_,hv,small,by unfold d at len;omega,g,Sec72.fracPower_infix fv f⟩

theorem Dense.short (dense : Dense T a) (hn : 1 ≤ n)
    (ha : Selection.Root T k a) (fr : FracPower a W)
    (fit : Fits (nextRoots T hn).set 20 W) : 2*W.length ≤ 5*a.length := by
  by_contra! bad
  obtain ⟨v,P,hv,_,wide,sub,fv⟩ := dense.extract ha fr (by omega)
  have := fit v hv P sub fv
  omega

theorem Dense.other (dense : Dense T a) (hn : 1 ≤ n)
    (ha : Selection.Root T k a) (fr : FracPower a W)
    (hb : Selection.Root T k b) (fb : FracPower b W)
    (ne : b.length ≠ a.length) : W.length ≤ 3*a.length := by
  by_contra! bad
  have large : 2*a.length < b.length := by
    by_contra! le
    obtain ⟨L,occ⟩ := fb
    obtain ⟨j,r,eq⟩ := S72.fw_power ha.prim (List.length_pos_iff.mp hb.prim.length_pos)
      fr occ (by omega)
    have := hb.prim _ _ eq
    rw [this,S41.pow_one] at eq
    apply ne
    rw [eq,List.length_rotate]
  obtain ⟨v,P,hv,small,wide,sub,fv⟩ := dense.extract ha fr (by omega)
  obtain ⟨d,sp⟩ := S44.rot_pow_prefix (k:=10) hv.prim.length_pos fv wide.le
  have sb := Sec72.fracPower_infix fb (sp.isInfix.trans sub)
  obtain ⟨e,cyc⟩ := S41.fracPower_cycle sb
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  exact (hv.rotate hn le_rfl d).excludes hb ⟨e,cyc.isInfix⟩

theorem Dense.thin (dense : Dense T a) (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (j : ℕ) (l r : ℕ) (rd : Reads X (lineOf a ha.prim j) l r)
    (side : Geometry.Side (nextRoots T hn).family X l r) : r ≤ l+4*a.length := by
  let H := X.take l
  let W := (X.drop l).take (r-l)
  let K := (X.drop l).drop (r-l)
  have word : H++W++K = X := by
    unfold H W K
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have len := rd.order
  have endp := rd.bound
  have hh : H.length=l := by unfold H;rw [List.length_take];omega
  have ww : W.length=r-l := by unfold W;rw [List.length_take,List.length_drop];omega
  have fr : FracPower a W := by
    apply (frac_iff ha.prim H W K).mpr
    rw [word,hh,ww,Nat.add_sub_of_le len]
    exact ⟨j,rd⟩
  by_contra! bad
  obtain ⟨v,P,hv,_,wide,⟨L,R,e⟩,fv⟩ := dense.extract ha fr (by omega)
  have w : H++L++P++(R++K) = X := by
    rw [←word,←e];simp only [List.append_assoc]
  have size := congrArg List.length e
  simp only [List.length_append] at size
  obtain ⟨t,see⟩ := (frac_iff hv.prim (H++L) P (R++K)).mp fv
  rw [w,List.length_append] at see
  have cy : (nextRoots T hn).family.current (lineOf v hv.prim t) := ⟨v,hv,t,rfl⟩
  have cost := side.bound cy see (by omega) (by omega)
  change _ < _ + 10*v.length at cost
  omega

end Burnside253.Paths.WindowTurn
