-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AxisFront
import Burnside253.AxisPrefix
import Burnside253.AxisPower

/-! With all labels present, the rule computed independently in a
second chart is the transport of the first rule on every tie. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Priority
open Descending (Chain State live entry swap)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {R S : Chain}
    {code : Wd m → ℕ}
namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

theorem coord_actual (hi : On N i) (x : State) :
    g.coord x i = g.leftAt i (x i) (x (i-1)) := by
  rcases lt_or_eq_of_le (show 1 ≤ i from hi.1) with pos|e
  · exact g.actual_left hi pos x
  subst i
  let y := patch 1 (x 0) (x 1) false
  have eq : (g.v x).pre 1 = (g.v y).pre 1 := by
    rw [g.pre_first hi x]
    have same : g.v (patch 1 false (x 1) false) = g.v y := by
      apply g.agree
      intro j h
      have ne : j ≠ 0 := by have := h.1;omega
      simp [patch,y,ne]
    rw [same]
  have val := congrArg (T.toTower.cls k) eq
  rw [g.pre_walk hi,g.pre_walk hi,g.corr_first,g.corr_first] at val
  exact walk_injective T (g.phase_root hi) (mul_left_cancel val)

/-- The shift is an equality in integers, including its winding number. -/
theorem coord_rebase (base : g.v x = Y) (hi : On N i) (y : State)
    (pre : ∀ j, j < i → y j = false) :
    f.coord y i = axis (x i) (g.coord x i) (g.coord (renameBits x y) i) := by
  have corr : g.corr (renameBits x y) i = g.corr x i := by
    apply g.corr_before hi
    intro j _ lt
    rw [renameBits,pre j lt]
    cases x j <;> rfl
  have e := f.pre_walk hi y
  rw [g.rebase f base,g.pre_walk hi,corr,f.corr_initial hi (fun j _ => pre j),
    one_mul,g.rebase_phase f base hi] at e
  have v := g.pre_walk hi x
  rw [base] at v
  rw [v,mul_assoc (g.corr x i * T.toTower.cls k (O.pre i))] at e
  have t := mul_left_cancel e
  unfold axis
  cases b : x i
  · simp only [b,signedRoot,Bool.false_eq_true,↓reduceIte,← walk_add] at t
    have a := walk_injective T (g.phase_root hi) t
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  · simp only [b,signedRoot,↓reduceIte,walk_inv,← walk_add] at t
    have a := walk_injective T (g.phase_root hi) t
    simp only [↓reduceIte]
    omega


theorem change (hf : Records f S) (base : g.v x = Y) (hi : live S i) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  apply g.change_of_two f hf base hi
  intro b
  have on := hf.isOn.mp hi
  have pos := on.1
  have h := g.coord_rebase f base on (patch i false b false)
    (fun j lt => by simp [patch,ne_of_lt lt])
  rw [g.coord_actual on (renameBits x (patch i false b false))] at h
  simpa only [renameBits,patch,ite_true,show i-1 ≠ i by omega,↓reduceIte,leftAt] using h

end Cube
namespace Records
variable {g : Cube T D hn N p O} {f : Cube T D hn N p' Y}

theorem independent_priority (h : Records g R) (h' : Records f S) (base : g.v x = Y)
    (good : Incoming.Valid R n) (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live R i → (entry R i).tie = g.priority code i)
    (tf : ∀ i, live S i → (entry S i).tie = f.priority code i) :
    f.v (Incoming.solve S n) = g.v (Incoming.solve R n) :=
  h.solve_priority h' base good inj odd hs hk tg tf
    (fun _ hi _ _ _ => g.change f h' base hi)

end Records
end Burnside253.Paths.Track
