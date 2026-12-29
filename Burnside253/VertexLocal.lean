-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexLink
import Burnside253.VertexFive

/-! All eight entries of the middle table are determined by the
three original phases and the relative old prefix classes. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
open Cube (patch)
variable {m n k N N' i i' j j' r q K u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
    {O O' : Config m} {L a U : Wd m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem three_width {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t)) ∧ x (i+t) = y (i'+t)) :
    g.w x (i+1) = f.w y (i'+1) := by
  obtain ⟨u,u',a,pa,ba⟩ := data 0 (by decide)
  obtain ⟨v,v',b,pb,bb⟩ := data 1 (by decide)
  obtain ⟨w,w',c,pc,bc⟩ := data 2 le_rfl
  have left := g.link f u u' a ba pa
  have mid := g.link f v v' b bb pb
  have right := g.link f w w' c bc pc
  have l := g.link_step f u u' a ba pa
  have h := g.link_step f v v' b bb pb
  change f.corr y (i'+2)*z*(g.corr x (i+2))⁻¹ = f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ at h
  change f.corr y (i'+1)*z*(g.corr x (i+1))⁻¹ = f.corr y i'*z*(g.corr x i)⁻¹ at l
  simp only [Nat.add_zero] at u u' a left
  rw [h,l] at right
  rw [l] at mid
  exact eq_middle (g.valid x).toOrdered (f.valid y).toOrdered (g.valid x).can (f.valid y).can
    u v w (by omega) (by omega) u' v' w' (by omega) (by omega)
    (by rw [← g.phase_length u,← f.phase_length u',a])
    (by rw [← g.phase_length v,← f.phase_length v',b])
    (by rw [← g.phase_length w,← f.phase_length w',c]) left mid right

theorem three_table {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t))) (l b d : Bool) :
    g.w (patch (i+1) l b d) (i+1) = f.w (patch (i'+1) l b d) (i'+1) := by
  apply g.three_width f (z:=z)
  intro t ht
  obtain ⟨u,v,a,c⟩ := data t ht
  refine ⟨u,v,a,c,?_⟩
  simp only [patch,Nat.add_sub_cancel,Nat.add_left_cancel_iff,Nat.add_eq_left,
    show i+t = i+1+1 ↔ t=2 by omega, show i'+t = i'+1+1 ↔ t=2 by omega]

end Cube

namespace LongList
variable (h : LongList N O p i r L a q K u)
include h

theorem tables (g : Cube T D hn N p O)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j < i+u*r) (l b d : Bool) :
    g.w (patch j l b d) j = g.w (patch (j+r) l b d) (j+r) := by
  have pos := h.first
  have top : (u+1)*r = u*r+r := Nat.succ_mul u r
  have key := g.three_table g (i:=j-1) (i':=j-1+r) (z:=cv (L++a++invRev L))
  rw [show j-1+1=j by omega,show j-1+r+1=j+r by omega] at key
  refine key ?_ l b d
  intro t ht
  rw [show j-1+r+t = j-1+t+r by omega]
  obtain ⟨s,sl,sr,le⟩ := h.block (j-1+t) (by omega) (by omega)
  exact ⟨h.valid (by omega) (by omega),h.valid (by omega) (by omega),
    O.vertex_period T e sl sr (h.periods _ (by omega) (by omega)) le⟩

theorem compares (g : Cube T D hn N p O)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (lo : i < j) (hi : j < i+u*r) : FiveAt g j (j+r) :=
  ⟨h.tables g e lo hi ..,fun _ => h.tables g e lo hi ..,fun _ => h.tables g e lo hi ..⟩

end LongList
end Burnside253.Paths.Track
