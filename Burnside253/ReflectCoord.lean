-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ReflectChoice
import Burnside253.ReflectCubePhase
import Burnside253.AxisFront
import Burnside253.LyndonCarry

/-! Reflection sends a marked left endpoint to the corresponding right
endpoint in the inverse word. A turned site introduces one full period
of the relator in the old group. Injectivity of the walk recovers the
signed displacement, including its winding number. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open FreeGroup (invRev)
open Descending (Chain live entry)
open Priority (walk walk_inv walk_add walk_pow walk_injective)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
local notation "cv" => T.toTower.cls k

theorem Reflected.end_walk (base : Reflected N p q O Y) (hi : On N i)
    (ord : Ordered F N p O) :
    cv O.w * cv (Y.pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) (O.s i).width := by
  rw [base.pre_walk T ord hi,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]

private theorem jump_walk (u : FreeGroup (Fin m) ⧸ T.toTower.N k) (a : Wd m)
    (b : Bool) (z : ℤ) :
    jump u (cv a ^ n) b * (u * walk T a z) =
      u * walk T a (z - (if b then (n:ℤ)*a.length else 0)) := by
  cases b
  · simp [jump]
  have per : Priority.phase a ((n:ℤ)*a.length) = a := by
    simp [Priority.phase]
  have e := walk_add T a ((n:ℤ)*a.length) (z - (n:ℤ)*a.length)
  rw [add_sub_cancel,per,walk_pow,Tower.cls_pow] at e
  simp only [jump,↓reduceIte]
  rw [e]
  group

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn N q Y)

theorem single_jump (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w =
      jump (cv (O.pre i)) (cv (O.phase p i)^n) b * cv O.w := by
  have e : patch i false b false = Function.update zero i b := by
    funext j
    by_cases h : j = i
    · simp [patch,h]
    · simp [patch,zero,h]
  rw [e]
  cases b
  · rw [show Function.update zero i false = zero from Function.update_eq_self i zero,
      g.start]
    simp [jump]
  have u := (g.next (x:=zero) hi rfl).jump_eq
  rwa [g.start] at u

theorem single_pre (hi : On N i) (b : Bool) :
    cv ((g.v (patch i false b false)).pre i) =
      cv (O.pre i) * walk T (O.phase p i) (g.leftAt i b false) := by
  rw [g.pre_walk hi,g.corr_initial hi (fun j _ lt => by simp [patch,ne_of_lt lt]),one_mul]
  rfl

/-- Read the right endpoint in the initial orientation. The reversed
prefix removes the suffix of the word, and the exponent is negative
exactly when the site was turned. -/
theorem single_end (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w *
        cv ((f.v (patch (N+1-i) false b false)).pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) (g.leftAt i b false +
        (if b then -(g.w (patch i false b false) i : ℤ)
          else (g.w (patch i false b false) i : ℤ))) := by
  have e := g.reflect_patch f base hi false b false
  rw [e.end_walk hi (g.valid _).toOrdered,g.single_pre hi,g.vertex_phase hi]
  have bit : patch i false b false i = b := by simp [patch]
  rw [bit,mul_assoc]
  unfold leftAt w
  cases b <;> simp only [signedRoot,Bool.false_eq_true,↓reduceIte,walk_inv,walk_add]

/-- Read the same endpoint from the reflected initial configuration.
The single jump accounts for the full relator in the first word. -/
theorem single_reverse (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    cv (g.v (patch i false b false)).w *
        cv ((f.v (patch (N+1-i) false b false)).pre (N+1-i)) =
      cv (O.pre i) * walk T (O.phase p i) ((g.w zero i : ℤ)
        + -f.leftAt (N+1-i) b false - (if b then (n:ℤ)*p i else 0)) := by
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have ini := base.end_walk (T:=T) hi ord
  have wd : (O.s i).width = g.w zero i := by rw [w,g.start]
  rw [wd] at ini
  rw [g.single_jump hi,f.single_pre hi.reverse,g.reflect_phase f base hi,
    Priority.flipAt,walk_inv,mul_assoc _ (cv O.w),← mul_assoc (cv O.w),
    ini,mul_assoc (cv (O.pre i)),← walk_add,jump_walk,g.phase_length hi]

theorem reflect_single (base : Reflected N p q O Y) (hi : On N i) (b : Bool) :
    f.leftAt (N+1-i) b false =
      (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0) - g.leftAt i b false
        - (if b then -(g.w (patch i false b false) i : ℤ)
          else (g.w (patch i false b false) i : ℤ)) := by
  have eq := (g.single_end f base hi b).symm.trans (g.single_reverse f base hi b)
  have u := walk_injective T (g.phase_root hi) (mul_left_cancel eq)
  omega

theorem reflect_coord (base : Reflected N p q O Y) (hi : On N i) (l b r : Bool) :
    f.leftAt (N+1-i) b r =
      (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0) - g.leftAt i b l
        - (if b then -(g.w (patch i l b r) i : ℤ) else (g.w (patch i l b r) i : ℤ)) := by
  have one := g.reflect_single f base hi b
  have x := g.leftAt_diff hi b l false
  have y := f.leftAt_diff hi.reverse b r false
  rw [← g.reflect_width f base hi false b r,← g.reflect_width f base hi false b false] at y
  have add := g.additive hi b
  cases l <;> cases r <;> cases b <;>
    simp only [Bool.false_eq_true,↓reduceIte] at one x y ⊢ <;> omega

theorem reflected_at (base : Reflected N p q O Y) (hi : On N i) :
    ReflectedAt g f i (N+1-i) :=
  by
    refine ⟨base.period i hi,g.reflect_phase f base hi,g.reflect_width f base hi,?_,g.reflect_coord f base hi⟩
    intro l b r
    have e := g.reflect_patch f base hi l b r
    have a := (g.valid (patch i l b r)).bar _ hi
    have c := (f.valid (patch (N+1-i) r b l)).bar _ hi.reverse
    unfold Cube.mark
    rw [e.span i hi,e.word,e.period i hi] at c ⊢
    exact ⟨fun h => h.mirror (by decide) c,fun h => Marked.unmirror a (by decide) h⟩

end Cube
namespace Records
variable {A B : Chain} {code : Wd m → ℕ} {g : Cube T D hn N p O}
    {f : Cube T D hn N q Y}

theorem reflect_output (h : Records g A) (hf : Records f B)
    (base : Reflected N p q O Y)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Reflected N p q (g.v (Incoming.solve A n)) (f.v (Incoming.solve B n)) :=
  g.reflect_from f base (h.reflect_solve hf (fun _ hi => g.reflected_at f base hi) tg tf)

end Records
end Burnside253.Paths.Track

