import Burnside253.SideCapacity
-- SPDX-License-Identifier: GPL-3.0-only

/-! Transport the literal end of a single turn into the fixed word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem kept_exact (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b)
    (before : (O.s i).stop ≤ P.length) (span : O.s i = O'.s i)
    (phase : O.phase p i = O'.phase p' i) (pr : cv (O.pre i) = cv (O'.pre i))
    (s : Bool) (op : (g.v (patch i false s false)).w = V++ten b++U) :
    (g.v (patch i false s false)).s i = (f.v (patch i false s false)).s i ∧
      (f.v (patch i false s false)).w = V++ten b++U' := by
  refine ⟨(g.kept_single f hi hi' e e' hb before span phase pr s ⟨_,op⟩).1,?_⟩
  let x := patch i false s false
  have a := g.single_jump hi s
  have b' := f.single_jump hi' s
  change cv (g.v x).w = _ at a
  change cv (f.v x).w = _ at b'
  change (g.v x).w = _ at op
  rw [op,e,phase,pr] at a
  rw [e'] at b'
  rw [Tower.cls_append,T.toTower.cls_append k (P++ten b),← mul_assoc] at a
  rw [T.toTower.cls_append k (P++ten b),←mul_assoc] at b'
  have z := mul_right_cancel a
  have can := (g.valid x).can
  rw [op] at can
  have old := (f.valid zero).can
  rw [f.start,e'] at old
  have gate : Pair.Gate (T.Can k) (ten b) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl hb.prim hb.red hb.fresh
  have eqCls : cv (f.v x).w = cv (V++ten b++U') := by
    rw [b',T.toTower.cls_append k (V++ten b),z]
  have oq := (T.toTower.cls_eq_iff le_rfl).mp eqCls
  rw [T.ih6 k le_rfl _ (f.valid x).can,T.ih6 k le_rfl _ (gate _ _ _ _ can old)] at oq
  exact oq

theorem handover (hi : On N i) (hi' : On N' i)
    (e : O.w = P++ten b++U) (e' : O'.w = P++ten b++U')
    (hb : Selection.Root T k b) (span : O.s i = O'.s i) (per : p i = p' i)
    (before : π ≤ P.length)
    (face : SingleFace T hn O (g.v (patch i false true false)) i π) :
    SingleFace T hn O' (f.v (patch i false true false)) i π := by
  have face' := face
  obtain ⟨q,l,r,old,_,cut,bound,in₀,stop,short,drop,side,ext⟩ := face
  let x := patch i false true false
  let L := (g.v x).w.take r
  have len : L.length = r := by unfold L;rw [List.length_take,min_eq_left bound]
  have large := (g.pin_start.bar _ hi).1
  have left : (O.s i).start+p i ≤ P.length := by unfold Span.stop at old;omega
  have phase : O.phase p i = O'.phase p' i := by
    simp only [Config.phase,e,e',←span,←per,List.take_drop,List.append_assoc,
      List.take_append_of_le_length left]
  have pr : cv (O.pre i) = cv (O'.pre i) := by
    have low : (O.s i).start ≤ P.length := by omega
    simp only [Config.pre,e,e',←span,List.append_assoc,List.take_append_of_le_length low]
  have kept : (g.v x).w = (L++P.drop π)++ten b++U := by
    have eq : (g.v x).w = L++O.w.drop π := by rw [←drop];exact (List.take_append_drop _ _).symm
    rw [eq,e,List.drop_append_of_le_length (by rw [List.length_append];omega),
      List.drop_append_of_le_length before]
    simp only [List.append_assoc]
  obtain ⟨same,word⟩ :=
    g.kept_exact f hi hi' e e' hb (old.trans before) span phase pr true kept
  obtain ⟨Y',wy,le⟩ := g.single_barrier hi e hb (old.trans before) true
  rw [List.append_cancel_right (wy.symm.trans kept)] at le
  have lim : r ≤ (L++P.drop π++ten b).length := by simp only [List.length_append];omega
  have letters (a : ℕ) (lt : a < (L++P.drop π++ten b).length) :
      (g.v x).w[a]? = (f.v x).w[a]? := by
    rw [kept,word,List.getElem?_append_left lt,List.getElem?_append_left lt]
  refine ⟨q,l,r,by rw [←span];exact old,by rw [e',List.length_append,List.length_append];omega,
    cut,by rw [word,List.length_append];omega,by rw [←same];exact in₀,by rw [←same];exact stop,
    by rw [←same];exact short,?_,?_,?_⟩
  · rw [word,e']
    simp only [List.append_assoc]
    rw [←len,List.drop_left,List.drop_append_of_le_length before]
  · exact face_side side (by omega) (fun j hj => letters _ (by omega))
  rw [←same]
  exact face_side ext (by omega) (fun j hj => letters _ (by omega))

end Cube
end Burnside253.Paths.Track

