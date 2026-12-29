-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceClipReader

/-! Terminal contributions of the two arms can be computed in their
own orientations without changing either grid or the chosen phase. -/
namespace Burnside253.Windows.Terminal
variable {q q' h v w ρ b e : ℕ}

theorem first_only (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (side : endOK h v w ρ (b-q))
    (yes : 0 < (grid q h v w pos fit).whole q b) :
    h+w < v+2*ρ ∧ (grid q h v w pos fit).whole q b ≤ 1 := by
  let H := grid q h v w pos fit
  change 0 < H.whole q b at yes
  have first := (H.ends_spec.mp (show 0 < H.ends b by unfold Grid.whole at yes;omega)).2
  change q+h+0*v+w ≤ b at first
  obtain ⟨edge,len⟩ := side (by omega)
  refine ⟨edge,?_⟩
  change H.whole q b ≤ 1
  by_contra! bad
  have second := (H.ends_spec.mp (show 1 < H.ends b by unfold Grid.whole at bad;omega)).2
  change q+h+1*v+w ≤ b at second
  omega

theorem opposite_ends (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q)) (right : endOK (back h v w) v w ρ (e-q')) :
    (grid q h v w pos fit).whole q b +
      (grid q' (back h v w) v w pos fit).whole q' e ≤ 1 + delta h v w := by
  by_cases lo : 0 < (grid q h v w pos fit).whole q b
  · obtain ⟨hl,cl⟩ := first_only pos fit big left lo
    by_cases ro : 0 < (grid q' (back h v w) v w pos fit).whole q' e
    · obtain ⟨hr,cr⟩ := first_only pos fit big right ro
      by_cases nine : delta h v w = 0
      · have := partial_sum phase pos fit nine
        omega
      omega
    omega
  by_cases ro : 0 < (grid q' (back h v w) v w pos fit).whole q' e
  · have := first_only pos fit big right ro
    omega
  omega
end Burnside253.Windows.Terminal

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Windows.Terminal (endOK)
open FreeGroup (invRev)
variable {m n k b e r t i u v s s' d d' : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O O' Y Y' : Config m} {P Q a F G W X U X' V : Wd m}

/-- Both sides may be active flanks, exterior clips, or empty. -/
theorem Hub.CyclicMark.end_sum (mark : CyclicMark T one W a P Q i)
    (left : endOK i W.length P.length a.length (b-r))
    (right : endOK (Terminal.back i W.length P.length) (invRev W).length
      (invRev P).length (invRev a).length (e-t)) :
    (mark.sheet r).whole r b + (mark.rev.sheet t).whole t e ≤
      1 + Terminal.delta i W.length P.length := by
  simp only [FreeGroup.invRev_length] at right
  have both := Terminal.opposite_ends mark.phase mark.mark_pos mark.mark_fit mark.start left right
  simpa only [CyclicMark.sheet,Terminal.grid,FreeGroup.invRev_length] using both

theorem Track.ArmClips.end_sum
    (left : ArmClips (nextRoots T one) O.w X F.length s d b u)
    (right : ArmClips (nextRoots T one) O'.w X' (invRev G).length s' d' e v)
    (sl : GridSlice O.w Y.w F.length s d)
    (sr : GridSlice O'.w Y'.w (invRev G).length s' d')
    (pre : U <+: X) (src : U <+: O.w) (fit : s+(d-F.length) ≤ U.length)
    (pre' : V <+: X') (src' : V <+: O'.w) (fit' : s'+(d'-(invRev G).length) ≤ V.length)
    (mark : CyclicMark T one W a P Q i) (hw : Primitive W)
    (eq : Y.w = F++ten W++G) (rev : Y'.w = invRev Y.w)
    (hi : d ≤ F.length+10*W.length) (hi' : d' ≤ G.length+10*W.length) :
    (mark.sheet F.length).whole F.length b +
      (mark.rev.sheet (invRev G).length).whole (invRev G).length e ≤
      1 + Terminal.delta i W.length P.length := by
  have word : Y'.w = invRev G++ten (invRev W)++invRev F := by
    simp only [rev,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  exact mark.end_sum (left.terminal sl pre src fit mark hw eq hi)
    (right.terminal sr pre' src' fit' mark.rev (S41.primitive_invRev hw) word
      (by rwa [FreeGroup.invRev_length,FreeGroup.invRev_length]))

end Burnside253.Paths
