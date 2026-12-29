-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LowerTrail

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}


theorem mix_ten (hn : 1 ≤ n) (rt : Selection.Root T k a)
    (fr : FracPower a W) (size : 10*a.length ≤ W.length)
    (can : P++W++X ∈ T.Can k) (can' : Q++W++Y ∈ T.Can k)
    : P++W++Y ∈ T.Can k := by
  obtain ⟨r,N,pre⟩ := S44b.frac_prefix_rot rt.prim.length_pos fr
  have rr := rt.rotate hn le_rfl r
  obtain ⟨Z,hz⟩ := S44b.prefix_pow_comparable (List.prefix_refl
    (List.replicate 10 (a.rotate r)).flatten) pre
    (by rw [length_flatten_replicate,List.length_rotate];omega)
  rw [← hz] at can can' ⊢
  simp only [← List.append_assoc] at can can' ⊢
  simpa only [List.append_assoc] using
    (T.ih11 k le_rfl _ P (Z++X) Q (Z++Y) rr.prim rr.red rr.fresh
      (by simpa only [List.append_assoc] using can)
      (by simpa only [List.append_assoc] using can') 10 le_rfl)


end Burnside253.Paths.WindowTurn
