import Burnside253.SoftProtectResidual
-- SPDX-License-Identifier: GPL-3.0-only

/-! The returning image cannot run past the last free cancellation of
a type-three product. The letter immediately preceding K' would have
to cancel with the next letter of the reduced product. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y K J : Wd m} {e : ℕ}

namespace Protect

theorem first_start (h : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B C')
    (lead : D++K++J <+: A++B) (long : 11*b.length ≤ J.length)
    (fp : FracPower (invRev b) (invRev E++(K++J)))
    (red : FreeGroup.reduce ((D++E)++V) = (D++E)++V) (ne : E ≠ []) :
    D.length ≤ A.length := by
  by_contra! bad
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) h.pos rfl)
    g.1 ((at_root (D:=withRoots T) rfl h.pos).mpr (h.root.inverse le_rfl)) (h.cost rfl g).2.2.2
  obtain ⟨N,eq⟩ := lead
  rw [←eq,List.append_assoc D, List.append_assoc (D++_)] at run
  have rr := run.toReads
  rw [FreeGroup.invRev_length] at pz
  have len := congrArg List.length eq
  simp only [List.length_append] at len
  have hb := short_reversed (h.root.inverse le_rfl) fp red ne cz rr bad (by omega)
  rw [List.length_append] at hb
  omega

theorem take_base (src : P <+: X) (out : P <+: A++B) (lo : e ≤ P.length) (hi : e ≤ A.length) :
    X.take e = A.take e := by
  obtain ⟨J,j⟩ := src
  obtain ⟨S,s⟩ := out
  rw [←List.take_append_of_le_length (l₂:=B) hi,←s,←j,List.take_append_of_le_length lo,
    List.take_append_of_le_length lo]

end Protect
end Burnside253.Paths.Track
