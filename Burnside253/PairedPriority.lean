-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedAxis

/-! Only the left endpoint columns allowed at a fixed boundary can
enter the priority rule. On these columns the shift is affine. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}
open Incoming (Together Paired duo switch Pinned Joint)
open Priority
variable {code : Wd m → ℕ}

theorem Cube.selectEnd_eq {L : SetB} (s : Bool) {u v : Bool → ℤ}
    (h : ∀ b, L b = true → u b = v b) :
    Cube.selectEnd s L u = Cube.selectEnd s L v := by
  cases l : L false <;> cases r : L true <;> simp [Cube.selectEnd,l,r] <;>
    first | rw [h false l,h true r] | exact h false l | exact h true r

namespace Contact
variable (c : Contact g f x)
include c

theorem allowed (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j) (b l : Bool)
    (hl : ¬MatchSites N M (g.v x) Y (i-1) (j-1) → l = false) :
    f.leftAt j b l = Cube.axis (x i) (g.coord x i)
      (g.leftAt i (swap (x i) b) (swap (Descending.Mirror.mask A x i false) l)) := by
  have t := h.shifted_delta e.1 x b l
  dsimp only at t
  have pa := c.paired h hf
  rw [pa.table e l b false hl (fun _ => rfl),pa.at_zero e b,← hf.delta e.2.1 b l false] at t
  have base := c.anchor h hf e b
  rw [← h.flat_change e.1] at base
  unfold Cube.axis at t base ⊢
  cases bit : x i <;>
    simp only [bit,Bool.false_eq_true,↓reduceIte] at t base ⊢ <;> omega

theorem center (h : Records g A) (hf : Records f B)
    (e : MatchSites N M (g.v x) Y i j)
    {L : SetB} (ok : ∃ l, L l = true)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → L true = false) :
    f.center j L = Cube.axis (x i) (2*g.coord x i)
      (g.center i (fun l => L (swap (Descending.Mirror.mask A x i false) l))) := by
  have sel (s : Bool) :
      Cube.selectEnd s L (f.leftAt j s) =
        Cube.axis (x i) (g.coord x i) (Cube.selectEnd (swap (x i) s)
          (fun l => L (swap (Descending.Mirror.mask A x i false) l))
          (g.leftAt i (swap (x i) s))) := by
    rw [← Cube.selectEnd_axis ok]
    apply Cube.selectEnd_eq
    intro l yes
    apply c.allowed h hf e
    intro gap
    cases l
    · rfl
    · rw [hl gap] at yes;contradiction
  unfold Cube.center
  rw [sel false,sel true]
  cases bit : x i <;> simp only [Cube.axis,swap,Bool.false_eq_true,↓reduceIte,
    Bool.not_false,Bool.not_true] <;> omega

theorem tie (h : Records g A) (hf : Records f B)
    (inj : Function.Injective code) (odd : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i)
    (e : MatchSites N M (g.v x) Y i j)
    (L U : SetB) (ok : ∃ l, L l = true)
    (hl : ¬Joint (MatchSites N M (g.v x) Y) i j false → L true = false) :
    (entry (relabel A x) i).tie L U = (entry B j).tie L U := by
  rw [relabel_entry ((h.renamed x).mpr e.1)]
  dsimp only [relabelEntry]
  rw [tg _ (h.isOn.mpr e.1),tf _ (hf.isOn.mpr e.2.1)]
  have rt := g.phase_root e.1
  unfold Cube.priority
  rw [← (c.before e).2,g.vertex_phase e.1,← e.period (g.valid x).toOrdered f.pin_start c.word,
    c.center h hf e ok hl]
  symm
  cases bit : x i
  · exact Priority.winner_shift code _ _ _ _
  · exact Priority.winner_flip code inj rt.prim rt.red (rt.length_ge_two hs hk) odd
      (by rw [g.phase_length e.1]) _ _

end Contact
end Burnside253.Paths.Track
