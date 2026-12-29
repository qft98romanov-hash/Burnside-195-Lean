-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PriorityRule
import Burnside253.PriorityLaws
import Burnside253.IncomingMirror
import Burnside253.ChooseForceCube

/-! Reversing a tied table exchanges the two rows of allowed neighbours.
The column minima determine both extremes of the left endpoint. This
gives the exact transformation of the centre used by the priority rule. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (Chain State live entry swap SetB site optimal)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {A B : Chain}
    {code : Wd m → ℕ} {L R : SetB}

/-- Local data at corresponding labels of a word and its inverse. -/
structure ReflectedAt (g : Cube T D hn N p O) (f : Cube T D hn N q Y)
    (i j : ℕ) : Prop where
  period : q j = p i
  phase : Y.phase q j = Priority.flipAt (O.phase p i) (g.w zero i)
  widths : ∀ l b r, g.w (patch i l b r) i = f.w (patch j r b l) j
  tags : ∀ l b r, g.mark (patch i l b r) i 87 ↔ f.mark (patch j r b l) j 87
  coord : ∀ l b r, f.leftAt j b r = (g.w zero i : ℤ) - (if b then (n:ℤ)*p i else 0)
    - g.leftAt i b l
    - (if b then -(g.w (patch i l b r) i : ℤ) else (g.w (patch i l b r) i : ℤ))

variable {g : Cube T D hn N p O} {f : Cube T D hn N q Y}

theorem Cube.selectEnd_extreme {b l : Bool} {c : Bool → ℤ} (hl : L l = true)
    (best : ∀ t, L t = true → if b then c l ≤ c t else c t ≤ c l) :
    selectEnd b L c = c l := by
  have h₁ := best false
  have h₂ := best true
  cases l <;> cases b <;> cases u : L false <;> cases v : L true <;>
    simp [selectEnd,u,v] at hl h₁ h₂ ⊢ <;> omega

namespace ReflectedAt
variable (h : ReflectedAt g f i j)
include h

/-- A minimum of a row forces both selected endpoints simultaneously. -/
theorem extremes (rec : Records g A) (hi : On N i) {l b r : Bool}
    (hl : L l = true) (hr : R r = true)
    (best : ∀ x, L x = true → ∀ y, R y = true →
      (entry A i).F l b r ≤ (entry A i).F x b y) :
    Cube.selectEnd b L (g.leftAt i b) = g.leftAt i b l ∧
    Cube.selectEnd b R (f.leftAt j b) = f.leftAt j b r := by
  have opt := h.coord l b r
  have rd := rec.reading i (rec.isOn.mpr hi)
  constructor
  · apply Cube.selectEnd_extreme hl
    intro t ht
    have u := best t ht r hr
    rw [rd,rd] at u
    have w := h.coord t b r
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at opt w ⊢ <;> omega
  · apply Cube.selectEnd_extreme hr
    intro t ht
    have u := best l hl t ht
    rw [rd,rd] at u
    have w := h.coord l b t
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at opt w ⊢ <;> omega

theorem center (rec : Records g A) (hi : On N i)
    (opt : ∀ b, optimal (site A i true) L R b) :
    f.center j R = 2*(g.w zero i : ℤ) - (n:ℤ)*p i - g.center i L := by
  obtain ⟨l,r,hl,hr,u⟩ := opt false
  obtain ⟨s,t,hs,ht,v⟩ := opt true
  obtain ⟨ul,ur⟩ := h.extremes rec hi (b:=false) hl hr (fun a ha b hb => u a ha b hb false)
  obtain ⟨vl,vr⟩ := h.extremes rec hi (b:=true) hs ht (fun a ha b hb => v a ha b hb true)
  have eq : (entry A i).F l false r = (entry A i).F s true t :=
    le_antisymm (u s hs t ht true) (v l hl r hr false)
  have rd := rec.reading i (rec.isOn.mpr hi)
  rw [rd,rd] at eq
  unfold Cube.center
  rw [ul,ur,vl,vr,h.coord l false r,h.coord s true t]
  simp only [Bool.false_eq_true,↓reduceIte]
  omega

theorem priority (rec : Records g A) (hi : On N i) (code : Wd m → ℕ)
    (opt : ∀ b, optimal (site A i true) L R b) :
    f.priority code j R L = g.priority code i L R := by
  unfold Cube.priority
  rw [h.period,h.phase,h.center rec hi opt]
  exact Priority.winner_inverse code (n:=n) (by rw [g.phase_length hi]) _ _

end ReflectedAt


namespace Records
variable (h : Records g A) (hf : Records f B)
    (geo : ∀ i, On N i → ReflectedAt g f i (N+1-i))
include h hf geo

theorem reflect_mirror :
    Descending.Mirror B A (fun i => N+1-i) zero true := by
  have places (i : ℕ) : live A i ↔ live B (N+1-i) := by
    rw [h.isOn,hf.isOn]
    unfold On
    omega
  refine ⟨places,?_,?_,?_,?_,?_⟩
  · intro i hi d
    have on := h.isOn.mp hi
    unfold On at on
    cases d <;> simp [Descending.next,swap] <;> omega
  · intro i
    by_cases hi : live A i
    · rw [h.period i hi,hf.period _ ((places i).mp hi),(geo i (h.isOn.mp hi)).period]
    · have no := mt (places i).mpr hi
      simp [entry,hi,no]
  · intro i hi d l s b
    have eq (u v : Bool) : (entry A i).F u s v = (entry B (N+1-i)).F v s u := by
      rw [h.reading _ hi,hf.reading _ ((places i).mp hi),(geo i (h.isOn.mp hi)).widths]
    cases d
    · exact eq b l
    · exact eq l b

  · intro i hi d l s b
    have eq (u v : Bool) : (entry A i).tag u s v = (entry B (N+1-i)).tag v s u := by
      apply Bool.eq_iff_iff.mpr
      rw [h.tags _ hi,hf.tags _ ((places i).mp hi)]
      exact (geo i (h.isOn.mp hi)).tags u s v
    cases d
    · exact eq b l
    · exact eq l b
  · intro i hi
    rw [h.boost _ hi,hf.boost _ ((places i).mp hi)]

theorem reflect_tie
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    Descending.Tie B A (fun i => N+1-i) zero true := by
  intro i hi L R opt
  have on := h.isOn.mp hi
  have hj := ((h.reflect_mirror hf geo).places i).mp hi
  dsimp only
  rw [tg _ hi,tf _ hj]
  simpa [Descending.Mirror.mask,zero,swap] using ((geo i on).priority h on code opt).symm

/-- The two independently computed selectors agree under reflection.
There is no restriction on the code, the rank or the parity of n. -/
theorem reflect_solve
    (tg : ∀ i, live A i → (entry A i).tie = g.priority code i)
    (tf : ∀ i, live B i → (entry B i).tie = f.priority code i) :
    ∀ i, On N i → Incoming.solve B n (N+1-i) = Incoming.solve A n i := by
  intro i hi
  exact (Incoming.mirror_local_transport (h.reflect_mirror hf geo) hf.force_valid h.force_valid
    (h.reflect_tie hf geo tg tf) i (h.isOn.mpr hi)).symm

end Records
end Burnside253.Paths.Track

