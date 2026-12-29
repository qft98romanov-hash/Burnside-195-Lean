-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedAxis
import Burnside253.PhasePrice
import Burnside253.ChooseForceCube

namespace Burnside253.Incoming
open Descending
open Paths.Track.Cube (patch)
variable {A B : Chain} {R : ℕ → ℕ → Prop} {i j : ℕ}

theorem Paired.pair_patch (h : Paired A B R) (e : R i j) (l s r : Bool)
    (hl : ¬R (i-1) (j-1) → l = false) (hr : ¬R (i+1) (j+1) → r = false) :
    Together R (patch i l s r) (patch j l s r) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro a b ab
    have eq := h.unique _ _ _ _ ab e
    by_cases left : R (i-1) (j-1) <;> by_cases right : R (i+1) (j+1)
    · simp only [patch,eq,h.unique _ _ _ _ ab left,h.unique _ _ _ _ ab right]
    · simp only [patch,eq,h.unique _ _ _ _ ab left,hr right,ite_self]
    · have pos := (h.places _ _ e).1.1
      have pos' := (h.places _ _ e).2.1
      have ne : a=i-1 → a≠i+1 := by omega
      have ne' : b=j-1 → b≠j+1 := by omega
      have ext := h.unique _ _ _ _ ab right
      simp only [patch,hl left]
      split_ifs <;> first | rfl | omega
    · simp only [patch,eq,hl left,hr right,ite_self]
  · intro a ha
    simp only [patch] at ha
    split_ifs at ha with h₁ h₂ h₃
    · exact ⟨j,h₁.symm ▸ e⟩
    · exact ⟨j-1,h₂.symm ▸ of_not_not (fun h => by rw [hl h] at ha;cases ha)⟩
    · exact ⟨j+1,h₃.symm ▸ of_not_not (fun h => by rw [hr h] at ha;cases ha)⟩
  · intro a ha
    simp only [patch] at ha
    split_ifs at ha with h₁ h₂ h₃
    · exact ⟨i,h₁.symm ▸ e⟩
    · exact ⟨i-1,h₂.symm ▸ of_not_not (fun h => by rw [hl h] at ha;cases ha)⟩
    · exact ⟨i+1,h₃.symm ▸ of_not_not (fun h => by rw [hr h] at ha;cases ha)⟩

end Burnside253.Incoming

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap orientedTag)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Joint paySite pay_as proposed)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

theorem Contact.tag (c : Contact g f x) (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (l s r : Bool)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → l = false)
    (hr : ¬Joint (MatchSites N M (g.v x) Y) i j true → r = false) :
    (entry (relabel A x) i).tag l s r = (entry B j).tag l s r := by
  have pa := c.paired h hf
  have ab := pa.pair_patch e l s r hl hr
  obtain ⟨w,t⟩ := g.relate_zero f c.word (a:=patch i l s r) (b:=patch j l s r)
    ⟨ab.1,fun i _ => ab.2.1 i,fun j _ => ab.2.2 j⟩
  obtain ⟨eq,per⟩ := (t _ _ e).span_period (g.valid _).toOrdered (f.valid _).toOrdered w
  have pos := e.1.1
  apply Bool.eq_iff_iff.mpr
  rw [relabel_entry ((pa.places _ _ e).1),hf.tags _ ((pa.places _ _ e).2)]
  have sym := h.tag_at e.1 (renameBits x (patch i l s r))
  have left : renameBits x (patch i l s r) (i-1) = swap (x (i-1)) l := by
    simp [renameBits,patch,show i-1 ≠ i by omega]
  have center : renameBits x (patch i l s r) i = swap (x i) s := by simp [renameBits,patch]
  have right : renameBits x (patch i l s r) (i+1) = swap (x (i+1)) r := by
    simp [renameBits,patch,show i+1 ≠ i-1 by omega]
  rw [left,center,right] at sym
  refine sym.trans ?_
  unfold Cube.mark
  rw [w,eq,per]

theorem Contact.paid (c : Contact g f x) (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (l s r : Bool)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → l = false)
    (hr : ¬Joint (MatchSites N M (g.v x) Y) i j true → r = false) :
    (paySite (relabel A x) i true).F l s r = (paySite B j true).F l s r := by
  have pa := c.paired h hf
  have same : (entry (relabel A x) i).bonus = (entry B j).bonus := by
    rw [(Incoming.relabel_mirror A x).boost _ (pa.places _ _ e).1]
    exact (h.boost _ (h.isOn.mpr e.1)).trans (hf.boost _ (pa.places _ _ e).2).symm
  have ok := ((Incoming.relabel_mirror A x).eligible_iff (pa.places _ _ e).1).mpr
    (h.eligible h.force_valid (h.isOn.mpr e.1))
  rw [pay_as ok,pay_as (hf.eligible hf.force_valid (pa.places _ _ e).2)]
  simp only [proposed,site,orientedTag,↓reduceIte,same,pa.period _ _ e,
    pa.table e l s r hl hr,pa.table e l (!s) r hl hr,c.tag h hf e l s r hl hr,c.tag h hf e l (!s) r hl hr]

end Burnside253.Paths.Track
