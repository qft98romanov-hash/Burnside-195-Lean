-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportChangeOne
import Burnside253.AxisPower

/-! # The prefix at an arbitrary vertex in the old quotient

A cut in the interior of the marked span has two descriptions: following
the current periodic line from its actual left endpoint, or following
the old signed line to the retained cut after the turns on the left. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

namespace Config

theorem bar_length (bar : Square.Bar F Y.w (p i) (Y.s i)) :
    (Y.phase p i).length = p i := by
  have b := bar.bound
  have h := bar.1
  unfold Square.Span.stop at b
  rw [phase,List.length_take,List.length_drop]
  omega

theorem bar_letter (bar : Square.Bar F Y.w (p i) (Y.s i))
    {j : ℕ} (hj : j < (Y.s i).width) :
    Y.w[(Y.s i).start+j]? = pw (Y.phase p i) j := by
  have len := bar_length bar
  obtain ⟨big,y,_,py,run⟩ := bar
  have pos := y.pos
  have lt := Nat.mod_lt j (show 0 < p i by omega)
  rw [pw,len,phase,List.getElem?_take,ite_eq_left lt,List.getElem?_drop,
    run.at_pos _ (by omega) (by unfold Square.Span.stop;omega),
    run.at_pos _ (by omega) (by unfold Square.Span.stop;omega)]
  have z := periodic_add_mul y.periodic ((Y.s i).start+j%p i) (j/p i)
  rw [py, Nat.add_assoc,Nat.mod_add_div'] at z
  exact congrArg some z

theorem bar_walk (bar : Square.Bar F Y.w (p i) (Y.s i))
    {P : Wd m} (hp : P <+: Y.w) (lo : (Y.s i).start ≤ P.length)
    (up : P.length ≤ (Y.s i).stop) :
    cv P = cv (Y.pre i) *
      Priority.walk T (Y.phase p i) ((P.length - (Y.s i).start : ℕ) : ℤ) := by
  let M := P.drop (Y.s i).start
  have len : M.length = P.length - (Y.s i).start := List.length_drop
  have cut : P = Y.pre i ++ M := by
    have e := congrArg (List.take (Y.s i).start) (List.prefix_iff_eq_take.mp hp)
    rw [List.take_take,Nat.min_eq_left lo] at e
    rw [Config.pre,← e]
    exact (List.take_append_drop ..).symm
  have positive : 0 < (Y.phase p i).length := by rw [bar_length bar]; exact bar.pos
  have pref : M <+: (List.replicate M.length (Y.phase p i)).flatten := by
    apply prefix_pow_of_letters positive
    intro j hj
    have le : (Y.s i).start + j < P.length := by omega
    unfold Square.Span.stop at up
    unfold M
    rw [List.getElem?_drop,List.prefix_iff_eq_take.mp hp,List.getElem?_take,ite_eq_left le]
    exact bar_letter bar (by omega)
  rw [← len,Priority.walk_prefix T _ M.length _ (Nat.le_mul_of_pos_right _ positive),
    ← List.prefix_iff_eq_take.mp pref,← Tower.cls_append,← cut]

end Config
namespace Cube
variable (g : Cube T D hn N p O)

theorem vertex_rotate (hi : On N i) (x : State) :
    ((g.v x).phase p i).rotate (g.depth x i) = signedRoot (O.phase p i) (x i) := by
  have bar := (g.valid x).bar _ hi
  have len := Config.bar_length bar
  let a := signedRoot (O.phase p i) (x i)
  have al : a.length = p i := by
    unfold a signedRoot
    split <;> simp only [FreeGroup.invRev_length,g.phase_length hi]
  obtain ⟨⟨U,cut⟩,lo,up,_⟩ := (g.retained11 x hi).choose_spec
  unfold depth
  rw [dite_eq_left hi]
  generalize (g.retained11 x hi).choose = Q at cut lo up ⊢
  have e : (g.v x).w = Q ++ a ++ U := cut
  change _ = a
  apply List.ext_getElem (by rw [List.length_rotate,len,al])
  intro j h₁ h₂
  apply Option.some.inj
  have e' := at_middle Q a U h₂
  rw [← e] at e'
  rw [← List.getElem?_eq_getElem h₁,← List.getElem?_eq_getElem h₂,
    List.getElem?_rotate (by omega),← e']
  unfold Square.Span.stop at up
  have h := Config.bar_letter bar (j:=j+(Q.length-((g.v x).s i).start)) (by omega)
  rw [show ((g.v x).s i).start + (j+(Q.length-((g.v x).s i).start)) =
    Q.length+j by omega] at h
  exact h.symm

theorem vertex_phase (hi : On N i) (x : State) :
    (g.v x).phase p i = signedRoot (Priority.phase (O.phase p i) (g.coord x i)) (x i) := by
  have e := g.vertex_rotate hi x
  rw [← Priority.phase_nat] at e
  have h := congrArg (fun a => Priority.phase a (-(g.depth x i : ℤ))) e
  simp only [Priority.phase_add,add_neg_cancel] at h
  rw [show Priority.phase ((g.v x).phase p i) 0 = (g.v x).phase p i by simp [Priority.phase]] at h
  rw [h,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte]
  · apply Priority.phase_mod
    rw [g.phase_length hi,sub_eq_neg_add,Int.add_mul_emod_self_right]
  rw [Priority.phase_neg,neg_neg]
  apply congrArg FreeGroup.invRev
  apply Priority.phase_mod
  rw [g.phase_length hi,Int.sub_mul_emod_self_right]

theorem offset_walk (hi : On N i) (x : State) :
    cv (offset (O.phase p i) (x i)) = Priority.walk T (O.phase p i) (g.coord x i) *
      Priority.walk T ((g.v x).phase p i) (g.depth x i) := by
  rw [g.vertex_phase hi x,offset,← Priority.walk_pow,coord]
  cases bit : x i <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte,
    FreeGroup.invRev_length,g.phase_length hi,Nat.cast_ofNat]
  · rw [← Priority.walk_add,sub_add_cancel]
  · rw [Priority.walk_inv,Priority.walk_inv,← Priority.walk_add]
    congr 1
    omega

/-- The signed displacement of the beginning of a mark is measured
from its original prefix, after multiplying by all corrections on the left. -/
theorem pre_walk (hi : On N i) (x : State) :
    cv ((g.v x).pre i) =
      g.corr x i * cv (O.pre i) * Priority.walk T (O.phase p i) (g.coord x i) := by
  obtain ⟨cut,lo,up,val⟩ := (g.retained11 x hi).choose_spec
  have eq := Config.bar_walk (T:=T) ((g.valid x).bar _ hi) cut.prefix lo
    (le_trans (Nat.le_add_right _ _) up)
  have depth_eq : g.depth x i =
      (g.retained11 x hi).choose.length - ((g.v x).s i).start := by
    exact g.depth_eq hi cut.prefix val
  rw [← depth_eq] at eq
  have last := eq.symm.trans val
  rw [g.offset_walk hi x,← mul_assoc] at last
  exact mul_right_cancel last

end Cube
end Burnside253.Paths.Track


