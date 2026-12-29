import Burnside253.SoftOneCost
import Burnside253.SideRight
import Burnside253.SideShape
import Burnside253.SideAllowed
-- SPDX-License-Identifier: GPL-3.0-only

/-! Refine the last preparation turn by applying literal erasure
whenever the excess contains a tenfold separator, in any phase.
Every remaining absorbed tail is then genuinely ten-free. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}

def ThreeFree (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (M : Wd m) : Prop :=
  ∃ D J K, M=D++J++K ∧ Sec72.Free (nextRoots T one).set 10 D ∧
    Sec72.Free (nextRoots T one).set 10 J ∧ Sec72.Free (nextRoots T one).set 10 K

def SeamCuts (T : TowerFull m n 10 0 (k : ℕ∞)) (P u Q a L M R : Wd m) : Prop :=
  ∃ d₁ d₂ d₃ J e₁ e₂ e₃,
    u++invRev (d₂++J++e₁) = (List.replicate n a).flatten ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (d₂++J++e₁)
      L d₁ d₂ d₃ J e₁ e₂ e₃ R ∧ M=d₃++J++e₃

def ExactShape (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (X Z U M V : Wd m) : Prop :=
  SoftFraction T M ∨ ThreeFree T one M ∨
  ∃ P x E y Q a i, P++x <+: X ∧ y++Q <:+ Z ∧ Fits (roots (withRoots T) n) 62 E ∧
    Selection.Root T k a ∧ x++E++y <+: (List.replicate i a).flatten ∧
    P++(x++E++y)++Q ∈ T.Can k ∧
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    SeamCuts T P (x++E++y) Q a U M V

end Burnside253.Paths.Track
