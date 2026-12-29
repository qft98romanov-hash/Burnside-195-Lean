-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceClipBound

/-! Equality in the clipped capacity estimates. A nonempty inner clip
realizes its maximum on an actual mark. With no inner clip, equality
leaves the last complete mark untouched in both lists. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k c d s b e i j N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m} {D : Roots (Fin m × Bool)}
    {P Q a F G W X U Z : Wd m} {H : Grid}

structure ClipCount (D : Roots (Fin m × Bool)) (O X : Wd m)
    (c s d b e : ℕ) (H : Grid) : Prop where
  outer : H.whole c b ≤ 1
  inner : H.whole e d ≤ 1
  middle : H.whole b e ≤ 1
  four : H.whole c d ≤ H.whole c b + 4
  two : e = d → H.whole c d ≤ H.whole c b + 2
  tightFour : H.whole c d = H.whole c b + 4 →
    H.lo (H.ends d-2) < e ∧ e < H.hi (H.ends d-2) ∧ e ≤ H.lo (H.ends d-1) ∧
    ∃ i j, eitherMark D O X i j ∧ i ≤ s+(e-c) ∧ s+(d-c) ≤ j
  tightTwo : e = d → H.whole c d = H.whole c b + 2 →
    ∀ i j, eitherMark D O X i j →
      j ≤ s+(H.lo (H.ends d-1)-c) ∨ s+(H.hi (H.ends d-1)-c) ≤ i

theorem ArmClips.count (clips : ArmClips D O.w X c s d b e)
    (outer : H.whole c b ≤ 1)
    (inner : H.whole e d ≤ 1)
    (middle : H.whole b e ≤ 1) : ClipCount D O.w X c s d b e H := by
  have front := H.one_cut c b d
  have back := H.one_cut b e d
  have cb := clips.out.1
  have bd := clips.out.2
  have ce := clips.inn.1
  have ed := clips.inn.2
  refine ⟨outer,inner,middle,by omega,?_,?_,?_⟩
  · intro empty
    rw [empty] at middle
    omega
  · intro tight
    have one : H.whole e d = 1 := by omega
    have ed' : e < d := by
      rcases ed.eq_or_lt with eq|lt
      · rw [eq,Grid.empty] at one;omega
      exact lt
    have split : H.Split b e d := by
      have be : b ≤ e := by
        by_contra! bad
        have := H.starts_mono bad.le
        unfold Grid.whole at *
        omega
      exact (H.cut_eq be ed).mp (by omega)
    have through := H.split_iff.mp split
    have idx : H.ends e = H.ends d-2 := by
      unfold Grid.whole at one
      have := H.starts_le_ends_add_one e
      omega
    have lt : H.ends d-2 < H.starts e := by omega
    obtain ⟨ok,left⟩ := H.starts_spec.mp lt
    have right : e < H.hi (H.ends d-2) := by
      by_contra! bad
      have := H.ends_spec.mpr ⟨ok,bad⟩
      omega
    have last : e ≤ H.lo (H.ends d-1) :=
      ((H.contains_iff (a:=e) (b:=d) (i:=H.ends d-1)).mpr
        (by unfold Grid.whole at one;constructor <;> omega)).2.1
    exact ⟨left,right,last,clips.right ed'⟩
  · intro empty tight i j mk
    have place : H.starts b ≤ H.ends d-1 := by
      have := H.starts_le_ends_add_one b
      unfold Grid.whole at tight
      omega
    have interval := (H.contains_iff (a:=b) (b:=d) (i:=H.ends d-1)).mpr
      ⟨place,by unfold Grid.whole at tight;omega⟩
    have separate : b < e := by
      have := H.pos
      unfold Grid.hi at interval
      omega
    rcases clips.cover separate _ _ mk with start|stop
    · exact .inl (start.trans (Nat.add_le_add_left (Nat.sub_le_sub_right interval.2.1 c) _))
    exact .inr (le_trans (Nat.add_le_add_left (Nat.sub_le_sub_right
      (interval.2.2.trans empty.ge) c) s) stop)

/-- The hypotheses are local to this arm. The mark relation is the union
of the two actual lists. -/
theorem GridSlice.clipped (sl : GridSlice O.w Y.w c s d)
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (pair : PairClear (nextRoots T one) O.w s (s+(d-c))
      (eitherMark (nextRoots T one) O.w X)) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e ∧
      ClipCount (nextRoots T one) O.w X c s d b e (mark.sheet F.length) := by
  obtain ⟨b,e,clips⟩ := sl.arm_clips pre src fit stream eq lo hi
  obtain ⟨out,inn⟩ := clips.edges sl mark eq hi pre src fit hw
  exact ⟨b,e,clips,clips.count out inn (clips.middle sl mark eq hi pair)⟩

theorem Records.clipped [Burnside253.Paths.Hub.Stable T] {p : ℕ → ℕ} {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ t, live A t → (entry A t).tie = g.priority listCode t)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : j ∈ active N (Incoming.solve A n)) (early : (O.s j).start ≤ s)
    (sl : GridSlice O.w Y.w c s d) (fit : s+(d-c) ≤ U.length)
    (stream : Stream32 T one W) (eq : Y.w = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W) :
    ∃ b e, ArmClips (nextRoots T one) O.w X c s d b e ∧
      ClipCount (nextRoots T one) O.w X c s d b e (mark.sheet F.length) := by
  have clear := h.clear_left ix tg fixed pre src on early
  exact sl.clipped pre src fit stream eq lo hi mark hw
    (fun y z a b cy cz l m r => clear y z a b cy cz l m (r.trans fit))

end Burnside253.Paths.Track
