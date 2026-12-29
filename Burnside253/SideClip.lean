-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGridGuard
import Burnside253.SideCapacity
import Burnside253.SideFaceStrong
import Burnside253.ClearArmRun

/-! Capacity at a face whose copied interval starts before the power. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T (withRoots T) hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}
variable {s : ℕ}

theorem GridSlice.crop (sl : GridSlice U V c₀ π d) (lo : c₀ ≤ a) (hi : a ≤ d) :
    GridSlice U V a (π+(a-c₀)) d := by
  have old := sl.oldBound
  refine ⟨hi,sl.bound,by omega,?_⟩
  intro t lt
  have e := sl.copy (a-c₀+t) (by omega)
  rwa [show c₀+(a-c₀+t)=a+t by omega,←Nat.add_assoc] at e

theorem GridSlice.flip (sl : GridSlice U V c₀ π d) :
    GridSlice V U π c₀ (π+(d-c₀)) := by
  have := sl.order
  have := sl.bound
  exact ⟨by omega,sl.oldBound,by omega,fun t lt => (sl.copy t (by omega)).symm⟩

theorem GridSlice.pin (sl : GridSlice U V c₀ π d) (cells : Cells V R H)
    (rigid : Rigid (nextRoots T hn) R) (hj : j < H.size)
    (lo : c₀ ≤ H.lo j) (hi : H.hi j ≤ d) :
    ∃ y a, (nextRoots T hn).family.current y ∧ π+(H.lo j-c₀) ≤ a ∧
      a+10*y.p ≤ π+(H.hi j-c₀) ∧ Reads U y a (a+10*y.p) := by
  obtain ⟨x,t,cx,lt,rt,rd⟩ := cells.pin rigid hj (hi.trans sl.bound)
  obtain ⟨y,cy,py,ry⟩ := sl.flip.transfer cx rd (by omega) (by omega)
  rw [show π+(t+10*x.p-c₀)=π+(t-c₀)+10*y.p by omega] at ry
  exact ⟨y,_,cy,by omega,by omega,ry⟩

theorem GridSlice.three_guard (sl : GridSlice O.w Y.w c₀ π d)
    (pre : U <+: X) (src : U <+: O.w) (guard : GridGuard T hn X U)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c₀) (hi : d ≤ F.length+10*W.length)
    (full : U.length ≤ π+(d-c₀))
    (pair : PairClear (nextRoots T hn) O.w π U.length (eitherMark (nextRoots T hn) O.w X))
    (cells : Cells Y.w V H) (rigid : Rigid (nextRoots T hn) V)
    (first : H.lo 0 = c₀) (last : H.hi 3 ≤ d) (size : 3 < H.size)
    (fit : π+(H.hi 2-c₀) ≤ U.length) : False := by
  have n₁ : H.hi 0 ≤ H.lo 1 := next_cell H 0
  have n₂ : H.hi 1 ≤ H.lo 2 := next_cell H 1
  have n₃ : H.hi 2 ≤ H.lo 3 := next_cell H 2
  have w₀ : H.lo 0 ≤ H.hi 0 := Nat.le_add_right .. 
  have w₁ : H.lo 1 ≤ H.hi 1 := Nat.le_add_right ..
  have w₂ : H.lo 2 ≤ H.hi 2 := Nat.le_add_right ..
  have w₃ : H.lo 3 ≤ H.hi 3 := Nat.le_add_right ..
  obtain ⟨x,a,cx,la,ha,ra⟩ := sl.pin cells rigid (j:=1) (by omega) (by omega) (by omega)
  obtain ⟨y,b,cy,lb,hb,rb⟩ := sl.pin cells rigid (j:=2) (by omega) (by omega) (by omega)
  obtain ⟨u,v,mark,early,late⟩ := pair x y a b cx cy (by omega) (by omega) (by omega) ra rb
  rcases mark with mk|mk
  · obtain ⟨z,hit,rfl,rfl⟩ := mk
    have good := Marks.mem_iff.mp hit
    have rd := good.run.toReads
    by_cases pre₀ : z.start ≤ π
    · exact sl.blocked cells rigid (j:=0) (by omega) (by omega) (by omega)
        good.current rd (by omega) (by omega)
    by_cases full₃ : π+(d-c₀) ≤ z.stop
    · exact sl.blocked cells rigid (j:=3) size (by omega) last
        good.current rd (by omega) (by omega)
    have small := sl.short stream eq lo hi good.current rd (by omega) (by omega)
    have big : 47*z.line.p ≤ z.width := good.bounds.2.2
    have : z.start+z.width = z.stop := Nat.add_sub_of_le good.run.order
    have pos := z.line.pos
    omega
  by_cases lt : π < u
  · exact guard.avoid sl src stream eq lo hi full le_rfl u v mk lt (by omega)
  obtain ⟨z,hit,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp hit
  have cut := sl.of_prefix (X:=⟨X,fun _ => ⟨0,0⟩⟩) (e:=H.hi 2) pre src
    (by omega) (by omega) fit
  exact cut.blocked cells rigid (j:=0) (by omega) (by omega) (by omega)
    good.current good.run.toReads (by omega) (by omega)

end Burnside253.Paths.Track

