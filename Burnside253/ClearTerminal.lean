-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowBridge

/-! Whole cyclic marks at the ends of a tenfold window. The hypothesis
at either end forbids reading a full mark and two more periods of the
preceding or following one, in the orientation from that end. -/
namespace Burnside253.Windows.Terminal
variable {q h v w ρ b c d e : Nat}

def delta (h v w : Nat) : Nat := if h+w ≤ v then 1 else 0
def back (h v w : Nat) : Nat := (2-delta h v w)*v-(h+w)
def grid (q h v w : Nat) (pos : 0 < w) (fit : w ≤ v) : Grid :=
  ⟨q+h,v,w,9+delta h v w,pos,fit⟩

def endOK (h v w ρ len : Nat) : Prop :=
  h+w ≤ len → h+w < v+2*ρ ∧ len < h+v+2*ρ

theorem back_spec (phase : h < v) (pos : 0 < w) (fit : w ≤ v) :
    back h v w < v ∧ h+(8+delta h v w)*v+w+back h v w = 10*v ∧
      delta (back h v w) v w = delta h v w ∧ back (back h v w) v w = h := by
  by_cases hit : h+w ≤ v
  · have rev : v-(h+w)+w ≤ v := by omega
    have d : delta h v w = 1 := ite_eq_left hit
    have b : back h v w=v-(h+w) := by rw [back,d];omega
    have e : delta (back h v w) v w = 1 := by rw [b];exact ite_eq_left rev
    rw [show back (back h v w) v w = (2-delta (back h v w) v w)*v-(back h v w+w) by rfl,e,d,b]
    omega
  have rev : ¬2*v-(h+w)+w ≤ v := by omega
  have d : delta h v w = 0 := ite_eq_right hit
  have b : back h v w=2*v-(h+w) := by rw [back,d]
  have e : delta (back h v w) v w = 0 := by rw [b];exact ite_eq_right rev
  rw [show back (back h v w) v w = (2-delta (back h v w) v w)*v-(back h v w+w) by rfl,e,d,b]
  omega

theorem partial_sum (phase : h < v) (pos : 0 < w) (fit : w ≤ v)
    (nine : delta h v w = 0) :
    (h+w-v)+(back h v w+w-v) = w := by
  have spec := (back_spec phase pos fit).2.1
  rw [nine] at spec
  unfold delta at nine
  split at nine <;> omega

theorem total (phase : h < v) (pos : 0 < w) (fit : w ≤ v) :
    (grid q h v w pos fit).whole q (q+10*v) = 9+delta h v w := by
  let G := grid q h v w pos fit
  have h0 : G.starts q = 0 := by
    by_contra! bad
    have := (G.starts_spec.mp (Nat.pos_of_ne_zero bad)).2
    change q+h+0*v < q at this
    omega
  have hl : 8+delta h v w < G.ends (q+10*v) := by
    apply G.ends_spec.mpr
    have := (back_spec phase pos fit).2.1
    exact ⟨show 8+delta h v w<9+delta h v w by omega,show q+h+(8+delta h v w)*v+w ≤ q+10*v by omega⟩
  have hr : G.ends (q+10*v) ≤ 9+delta h v w := by
    by_contra! bad
    exact Nat.lt_irrefl _ (G.ends_spec.mp bad).1
  change G.ends (q+10*v)-G.starts q = _
  omega


theorem bound (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e)) :
    (grid q h v w pos fit).whole q b + (grid q h v w pos fit).whole e (q+10*v) ≤
      1+delta h v w := by
  let G := grid q h v w pos fit
  have last := (back_spec phase pos fit).2.1
  have l (on : 0 < G.whole q b) : h+w < v+2*ρ ∧ G.whole q b ≤ 1 := by
    have first := (G.ends_spec.mp (show 0 < G.ends b by unfold Grid.whole at on;omega)).2
    change q+h+0*v+w ≤ b at first
    obtain ⟨edge,len⟩ := left (by omega)
    refine ⟨edge,?_⟩
    by_contra! bad
    have two := (G.ends_spec.mp (show 1 < G.ends b by unfold Grid.whole at bad;omega)).2
    change q+h+1*v+w ≤ b at two
    omega
  have r (on : 0 < G.whole e (q+10*v)) :
      back h v w+w < v+2*ρ ∧ G.whole e (q+10*v) ≤ 1 := by
    have mx : G.ends (q+10*v) ≤ 9+delta h v w := by
      by_contra! bad
      exact Nat.lt_irrefl _ (G.ends_spec.mp bad).1
    have first : e ≤ q+h+(8+delta h v w)*v := by
      by_contra! bad
      have := G.starts_spec.mpr ⟨show 8+delta h v w < G.size by
        change _ < 9+delta h v w;omega, show G.lo (8+delta h v w) < e from bad⟩
      unfold Grid.whole at on
      omega
    obtain ⟨edge,len⟩ := right (by omega)
    refine ⟨edge,?_⟩
    have two : q+h+(7+delta h v w)*v < e := by
      rw [Nat.add_mul] at last ⊢
      omega
    have := G.starts_spec.mpr ⟨show 7+delta h v w < G.size by
      change _ < 9+delta h v w;omega,show G.lo (7+delta h v w)<e from two⟩
    unfold Grid.whole
    omega
  change G.whole q b + G.whole e (q+10*v) ≤ _
  by_cases lo : 0 < G.whole q b
  · obtain ⟨le,lw⟩ := l lo
    by_cases ro : 0 < G.whole e (q+10*v)
    · obtain ⟨re,rw⟩ := r ro
      by_cases nine : delta h v w = 0
      · have := partial_sum phase pos fit nine
        omega
      omega
    omega
  by_cases ro : 0 < G.whole e (q+10*v)
  · have := r ro
    omega
  omega

theorem four (phase : h < v) (pos : 0 < w) (fit : w ≤ v) (big : 10*ρ ≤ w)
    (left : endOK h v w ρ (b-q))
    (right : endOK (back h v w) v w ρ (q+10*v-e))
    (sideL : (grid q h v w pos fit).whole b c = 0)
    (sideR : (grid q h v w pos fit).whole d e = 0) :
    4 ≤ (grid q h v w pos fit).whole c d := by
  have := (grid q h v w pos fit).copy (total phase pos fit).ge
    (bound phase pos fit big left right) sideL sideR
  omega

end Burnside253.Windows.Terminal



