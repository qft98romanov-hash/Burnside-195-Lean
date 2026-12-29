-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideClip

/-! Quantitative estimates at the last turned mark on the left. -/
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

theorem Records.face_bound [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O) [fw : Directed ix]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (bit : i ∈ active N (Incoming.solve A n))
    (face : LeftFace T hn O Y i σ c₀ π d)
    (single : SingleFace T hn O (g.v (patch i false true false)) i π)
    (stream : Stream32 T hn W) (eq : Y.w = F++ten W++G)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (left : c₀ ≤ F.length+r+2*W.length)
    (right : F.length+r+7*W.length ≤ d) (hi : d ≤ F.length+10*W.length)
    (offset : π+(F.length+r+2*W.length) = s+c₀) :
    U.length < s+2*W.length ∧ (GridGuard T hn X U → U.length < s+W.length) := by
  let idx := shifts F W r pos
  have cells : Cells Y.w (W.rotate r) idx := by rw [eq];exact nine_shifts F G W pos phase
  by_cases lo : F.length ≤ c₀
  · have start : idx.starts c₀ ≤ 2 := by
      by_contra! bad
      have lt : F.length+r+2*W.length < c₀ := (idx.starts_spec.mp bad).2
      omega
    have finish : 6 < idx.ends d := idx.ends_spec.mpr
      ⟨show 6 < 9 by decide,show F.length+r+6*W.length+W.length ≤ d by omega⟩
    have num : 3 ≤ idx.whole c₀ d := by unfold Grid.whole;omega
    have cap := h.full_two ix tg fixed pre src bit face stream eq lo hi cells rigid num
    have end₁ : π+(idx.hi (idx.starts c₀)-c₀) ≤ s+W.length := by
      change π+(F.length+r+idx.starts c₀*W.length+W.length-c₀) ≤ _
      have := Nat.mul_le_mul_right W.length start
      omega
    have end₂ : π+(idx.hi (idx.starts c₀+1)-c₀) ≤ s+2*W.length := by
      change π+(F.length+r+(idx.starts c₀+1)*W.length+W.length-c₀) ≤ _
      have := Nat.mul_le_mul_right W.length (show idx.starts c₀+1 ≤ 3 by omega)
      omega
    refine ⟨by omega,?_⟩
    intro guard
    by_contra! long
    have avoid := guard.avoid face.slice src stream eq lo hi (by omega) (end₁.trans long)
    have cap' := h.full_one ix tg fixed pre src bit face stream eq lo hi cells rigid num single avoid
    omega
  let l := F.length+r
  let t := π+(l-c₀)
  have off : t+2*W.length=s := by unfold t l;omega
  have early : (O.s i).start ≤ t := by
    have := face.old
    unfold Square.Span.stop at this
    unfold t
    omega
  have sl : GridSlice O.w Y.w l t d := face.slice.crop (by unfold l;omega) (by unfold l;omega)
  have bound : l+4*W.length ≤ d := by unfold l;omega
  have low : F.length ≤ l := by unfold l;omega
  have cap : U.length < s+2*W.length := by
    by_contra! long
    obtain ⟨arm,pair⟩ := h.copy_left (l:=l) (r:=l+4*W.length) ix tg fixed pre src bit
      early (by omega) (bound.trans face.bound) (fun u hu => (sl.copy u (by omega)).symm)
      (Stream32.to53 stream) eq low (bound.trans hi)
    have weak := cells.four rigid (bound.trans face.bound) arm pair
    have first : idx.starts l ≤ 0 := by
      by_contra! bad
      have lt : F.length+r+0*W.length < l := (idx.starts_spec.mp bad).2
      unfold l at lt
      omega
    have finish : 3 < idx.ends (l+4*W.length) := idx.ends_spec.mpr
      ⟨show 3 < 9 by decide,show l+3*W.length+W.length ≤ l+4*W.length by omega⟩
    unfold Grid.whole at weak
    omega
  refine ⟨cap,?_⟩
  intro guard
  by_contra! fit
  exact sl.three_guard pre src guard stream eq low hi (by omega)
    (h.clear_left ix tg fixed pre src bit early) cells rigid
    (show l+0*W.length = l by omega)
    (show l+3*W.length+W.length ≤ d by omega) (show 3 < 9 by decide)
    (show t+(l+2*W.length+W.length-l) ≤ U.length by omega)

end Burnside253.Paths.Track

