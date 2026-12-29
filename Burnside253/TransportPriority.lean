-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityRule
import Burnside253.TransportRebase

/-! The affine change of endpoints needed to rebase the tie rule. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain SetB swap entry live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}

namespace Cube

def axis (b : Bool) (o z : ℤ) : ℤ := if b then o-z else z-o

theorem selectEnd_axis {L : SetB} (ok : ∃ l, L l = true)
    (s b t : Bool) (o : ℤ) (c : Bool → ℤ) :
    selectEnd s L (fun l => axis b o (c (swap t l))) =
    axis b o (selectEnd (swap b s) (fun l => L (swap t l)) c) := by
  cases l : L false <;> cases r : L true
  · obtain ⟨v,h⟩ := ok
    cases v <;> simp_all
  all_goals
    cases t <;> cases b <;> cases s <;>
      simp [selectEnd,axis,swap,l,r] <;> omega

variable (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

/-- A single signed affine transformation, independent of both bits. -/
def changeAt (i : ℕ) (b t : Bool) (o : ℤ) : Prop :=
  ∀ s l, f.leftAt i s l = axis b o (g.leftAt i (swap b s) (swap t l))

theorem center_axis {b t : Bool} {o : ℤ} {L : SetB}
    (h : g.changeAt f i b t o) (ok : ∃ l, L l = true) :
    f.center i L = axis b (2*o) (g.center i (fun l => L (swap t l))) := by
  have e (s : Bool) : f.leftAt i s = fun l => axis b o (g.leftAt i (swap b s) (swap t l)) :=
    funext (h s)
  unfold center
  rw [e false,e true,selectEnd_axis ok,selectEnd_axis ok]
  cases b <;> simp only [axis,swap,Bool.false_eq_true,↓reduceIte,Bool.not_false,
    Bool.not_true] <;> omega

variable {code : Wd m → ℕ}

theorem priority_axis (base : g.v x = Y) (hi : On N i)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (size : x i = true → 2 ≤ p i)
    {t : Bool} {o : ℤ}
    (phase : Y.phase p' i = signedRoot (Priority.phase (O.phase p i) o) (x i))
    (ch : g.changeAt f i (x i) t o)
    {L R S : SetB} (ok : ∃ l, L l = true) :
    f.priority code i L R = swap (x i) (g.priority code i (fun l => L (swap t l)) S) := by
  have per := g.rebase_period f base hi
  have rt := g.phase_root hi
  unfold priority
  rw [phase,← per,g.center_axis f ch ok]
  cases b : x i
  · exact Priority.winner_shift code _ _ _ _
  · exact Priority.winner_flip code inj rt.prim rt.red
      (by rw [g.phase_length hi]; exact size b) odd
      (by rw [g.phase_length hi]) _ _

end Cube
end Burnside253.Paths.Track
