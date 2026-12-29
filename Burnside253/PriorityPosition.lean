-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityDepth
import Burnside253.PriorityLaws

/-! The unturned retained cut has coordinate 21p. The other retained
cut has coordinate -31p. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Descending (State SetB)
variable {m n k N N' i j i' j' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' : Config m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

noncomputable def depth (x : State) (i : ℕ) :=
  if hi : On N i then (g.retained11 x hi).choose.length - ((g.v x).s i).start else 0

noncomputable def coord (x : State) (i : ℕ) : ℤ :=
  if x i then (g.depth x i : ℤ) - 31*(p i:ℤ) else 21*(p i:ℤ) - (g.depth x i:ℤ)

theorem two_depth (l : On N i) (r : On N j) (l' : On N' i') (r' : On N' j')
    (lt : i < j) (lt' : i' < j')
    (h : O.phase p j = O'.phase p' j') (bit : x j = y j')
    {z : G} (e : cv (O'.pre j') = z*cv (O.pre j))
    (prev : Linked T (g.v x) (f.v y) i i' (p i) (f.corr y j'*z*(g.corr x j)⁻¹))
    (pp : p i = p' i') : g.depth x j = f.depth y j' := by
  unfold depth
  rw [dite_eq_left r,dite_eq_left r']
  have va := g.valid x
  have vb := f.valid y
  have prior := vb.bar _ l'
  rw [← pp] at prior
  obtain ⟨A,P,P',a,ln,pu,pv,pl,sp,ep,sp',ep'⟩ := prev
  obtain ⟨qu,cu,du,eu⟩ := (g.retained11 x r).choose_spec
  obtain ⟨qv,cv',dv,ev⟩ := (f.retained11 y r').choose_spec
  generalize (f.retained11 y r').choose = Q' at qv cv' dv ev ⊢
  generalize (g.retained11 x r).choose = Q at qu cu du eu ⊢
  have per := g.phase_length r
  have pe : p' j' = p j := by rw [← f.phase_length r',← h,per]
  have b := vb.bar j' r'
  rw [pe] at b dv
  rw [← h,← bit] at qv ev
  refine (Bridge.one_align va.can vb.can a (g.signed_root r (x j)) pu pv qu qv pl ?_
    (va.bar _ l) prior (va.bar _ r) b (va.lt _ _ l r lt) (vb.lt _ _ l' r' lt')
    sp (by omega) sp' (by omega) cu (by omega) cv' (by omega) (by omega) ?_).2
  · rw [eu,ev,e]
    group
  · rw [signedRoot]
    split <;> simp only [FreeGroup.invRev_length,per]

theorem consecutive (l : On N i) (r : On N (i+1)) (l' : On N' i') (r' : On N' (i'+1))
    (hl : O.phase p i = O'.phase p' i') (hr : O.phase p (i+1) = O'.phase p' (i'+1))
    (bl : x i = y i') (br : x (i+1) = y (i'+1))
    {z : G} (el : cv (O'.pre i') = z*cv (O.pre i))
    (er : cv (O'.pre (i'+1)) = z*cv (O.pre (i+1))) :
    g.coord x (i+1) = f.coord y (i'+1) := by
  have prev := g.link f l l' hl bl el
  rw [← g.link_step f l l' hl bl el] at prev
  have dl := g.two_depth f l r l' r' (by omega) (by omega) hr br er prev
    (by rw [← g.phase_length l,← f.phase_length l',hl])
  have eq : p (i+1) = p' (i'+1) := by rw [← g.phase_length r,← f.phase_length r',hr]
  rw [coord,coord,dl,eq,br]
end Cube
end Burnside253.Paths.Track
