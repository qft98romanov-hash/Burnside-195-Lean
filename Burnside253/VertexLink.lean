-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PadInterval
import Burnside253.VertexCorrection

/-! A transported cut in each of three neighbouring marks identifies
the width in the middle, even for configurations from different words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State)
open Square (Span Bar)
variable {m n k N N' i i' j j' b b' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' A B : Config m} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

def Linked (T : TowerFull m n 10 0 (k : ℕ∞)) (A B : Config m) (i j d : ℕ)
    (z : FreeGroup (Fin m) ⧸ T.toTower.N k) : Prop :=
  ∃ a P Q, Selection.Root T k a ∧ a.length = d ∧
    Pair.Cut A.w a P ∧ Pair.Cut B.w a Q ∧ T.toTower.cls k Q = z*T.toTower.cls k P ∧
    (A.s i).start ≤ P.length ∧ P.length+d ≤ (A.s i).stop ∧
    (B.s j).start ≤ Q.length ∧ Q.length+d ≤ (B.s j).stop

theorem eq_middle (u : Ordered (nextRoots T hn) N p A) (v : Ordered (nextRoots T hn) N' p' B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On N i) (lj : On N j) (lb : On N b) (il : i < j) (ir : j < b)
    (li' : On N' i') (lj' : On N' j') (lb' : On N' b') (il' : i' < j') (ir' : j' < b')
    (pi : p i = p' i') (pj : p j = p' j') (pb : p b = p' b')
    {z : G}
    (lc : Linked T A B i i' (p i) z) (mc : Linked T A B j j' (p j) z)
    (rc : Linked T A B b b' (p b) z) :
    (A.s j).width = (B.s j').width := by
  have vl := v.bar i' li'
  have vs := v.bar j' lj'
  have vr := v.bar b' lb'
  rw [← pi] at vl
  rw [← pj] at vs
  rw [← pb] at vr
  obtain ⟨L,P,P',a,ha,pu,pv,pl,sp,ep,sp',ep'⟩ := lc
  obtain ⟨M,Q,Q',d,hd,qu,qv,ql,sq,eq,sq',eq'⟩ := mc
  obtain ⟨R,H,H',c,hc,ru,rv,rl,sh,eh,sh',eh'⟩ := rc
  have first := (Bridge.one_align can can' a d pu pv qu qv pl ql (u.bar _ li) vl (u.bar _ lj) vs
    (u.lt _ _ li lj il) (v.lt _ _ li' lj' il')
    sp (by omega) sp' (by omega) sq (by omega) sq' (by omega) (by omega) (by omega)).2
  have last := (Bridge.one_align can can' d c qu qv ru rv ql rl (u.bar _ lj) vs (u.bar _ lb) vr
    (u.lt _ _ lj lb ir) (v.lt _ _ lj' lb' ir')
    sq (by omega) sq' (by omega) sh (by omega) sh' (by omega) (by omega) (by omega)).1
  unfold Span.stop at eq eq' last
  omega

theorem gate11 {a : Wd m} (root : Selection.Root T k a) :
    Pair.Gate (T.Can k) (eleven a) := by
  have h : Pair.Gate (T.Can k) (ten a) :=
    Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl root.prim root.red root.fresh
  obtain ⟨W,hw⟩ := S41.pow_prefix_pow a (by decide : 10 ≤ 11)
  unfold eleven
  rw [← hw]
  simpa only [ten,List.nil_append] using h.extend [] W

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem link (hi : On N i) (hi' : On N' i')
    (eq : O.phase p i = O'.phase p' i') (bit : x i = y i')
    {z : G} (e : cv (O'.pre i') = z*cv (O.pre i)) :
    Linked T (g.v x) (f.v y) i i' (p i) (f.corr y i'*z*(g.corr x i)⁻¹) := by
  obtain ⟨P,cu,lu,ru,pu⟩ := g.retained11 x hi
  obtain ⟨Q,cv',lv,rv,pv⟩ := f.retained11 y hi'
  have per := g.phase_length hi
  have pe : p' i' = p i := by rw [← f.phase_length hi',← eq,per]
  rw [pe] at rv
  rw [← eq,← bit] at cv' pv
  refine ⟨_,P,Q,g.signed_root hi (x i),?_,cu,cv',?_,lu,ru,lv,rv⟩
  · unfold signedRoot
    split <;> simp only [FreeGroup.invRev_length,per]
  · rw [pv,pu,e]
    group

/-- The multiplier of the cut is the same one site later, provided
that the unedited prefixes transform together and the local bits agree. -/
theorem link_step (hi : On N i) (hi' : On N' i')
    (eq : O.phase p i = O'.phase p' i') (bit : x i = y i')
    {z : G} (e : cv (O'.pre i') = z*cv (O.pre i)) :
    f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ = f.corr y i'*z*(g.corr x i)⁻¹ := by
  have tr : ((f.corr y i')⁻¹*f.corr y (i'+1))*z =
      z*((g.corr x i)⁻¹*g.corr x (i+1)) := by
    rw [f.corr_next y hi',g.corr_next x hi,e,← eq,← bit]
    exact jump_translate .. 
  calc
    _ = f.corr y i' * (((f.corr y i')⁻¹*f.corr y (i'+1))*z) *
          (g.corr x (i+1))⁻¹ := by group
    _ = _ := by rw [tr];group

end Cube
end Burnside253.Paths.Track
