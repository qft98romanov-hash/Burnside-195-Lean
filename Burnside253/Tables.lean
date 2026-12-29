-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.IncomingSmall
import Burnside253.Remaining

/-! A bridge from finite decisions to words, exposing the realization
hypotheses explicitly. Neither a small-word axiom nor an output cutoff
is required in the presence of those hypotheses. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Descending (Chain live site)
open Incoming
variable {m n k w : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {f : Wd m → D.Can} {A B : Wd m}

/-- At each head, the initial length is read literally from the input.
Every long reading of the output fits inside one selected head with
the same period. A zero choice makes no edits. -/
def Models (S : Set (Wd m)) (n : ℕ) (A B : Wd m) : Prop :=
  ∃ C : Chain, Valid C n ∧
    (∀ i, live C i → ∃ a ∈ S, ∃ U, U <:+: A ∧ FracPower a U ∧
        (site C i true).p = a.length ∧ (site C i true).F false false false = (U.length : ℤ)) ∧
    (∀ a ∈ S, ∀ U, U <:+: B → FracPower a U → 95*a.length < U.length →
      ∃ i, live C i ∧ (site C i true).p = a.length ∧
        let z := solve C n
        (U.length : ℤ) ≤ (site C i true).F (z (i-1)) (z i) (z (i+1))) ∧
    ((∀ i, solve C n i = false) → B = A)

def Tables (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (f : Wd m → D.Can) :=
  ∀ A, Strip T D 83 A → Models (roots D n) n A (f A).val

theorem Models.small {S : Set (Wd m)} (hn : 44 ≤ n) (mod : Models S n A B)
    (fit : Fits S (n-44) A) : B = A := by
  obtain ⟨C,good,initial,_,no⟩ := mod
  apply no
  apply good.zero
  intro i hi
  obtain ⟨a,ha,U,inc,frac,per,e⟩ := initial _ hi
  have bound := fit _ ha _ inc frac
  dsimp only [Adaptive.Site.H]
  rw [e,per]
  have eq : ((n:ℤ) - 44) * (a.length:ℤ) = (((n-44)*a.length:ℕ):ℤ) := by
    rw [Nat.cast_mul,Nat.cast_sub hn]; norm_num
  rw [← sub_mul,eq]
  exact_mod_cast bound

theorem Models.output {S : Set (Wd m)} (hn : 146 ≤ n) (mod : Models S n A B) :
    Fits S (n+44) B := by
  obtain ⟨C,good,_,cover,_⟩ := mod
  intro a ha U inc frac
  by_cases large : 95*a.length < U.length
  · obtain ⟨i,hi,per,e⟩ := cover _ ha _ inc frac large
    have best := (good.output hi).1
    dsimp only [Adaptive.Site.H] at best
    rw [per] at best
    have aux : (2:ℤ)*U.length ≤ (n:ℤ)*a.length + 44*a.length := by omega
    rw [Nat.add_mul]
    exact_mod_cast aux
  · have := Nat.mul_le_mul_right a.length (show 190 ≤ n+44 by omega)
    omega

theorem old_membership {r : ℕ} (path : Connected T D r A B) :
    A ∈ T.Can k ↔ B ∈ T.Can k := by
  induction path with
  | rel a b h => exact iff_of_true h.1.1 h.2.1.1
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

theorem Tables.data (hn : 146 ≤ n) (h : Laws T D f) (tables : Tables T D f) :
    Data T D f := by
  refine ⟨h,?_,?_⟩
  · intro q
    obtain ⟨A,ha,rfl,_⟩ := h.right_rep q
    have hA := widen (p:=41) (q:=83) ha (by decide)
    exact ⟨(old_membership (h.trajectory _ hA)).mp ha.1,(tables A hA).output hn⟩
  · intro A ha fit
    exact (tables A ⟨ha,fit.mono (by omega)⟩).small (by omega) (fit.mono (by omega))

/-- For the new decision rule, the only families left in the period
argument have a rotation beginning with at least floor((n-44)/2)-1
copies. This is conditional on realization of the tables on words. -/
theorem Setup.reduce_tables (hn : 208 ≤ n) (hs : Selection.UpTo T k) (h : Setup T D f)
    (tables : Tables T D f)
    (rest : Inside.Remaining (setData T D).toTower k w ((n-44)/2)) : WordStep T D f w := by
  refine h.complete hn hs (by omega) ?_ rest
  intro X hx hb
  have fit : Fits (roots D n) (n-44) X := by
    intro a ha u hu fu
    rw [← rt_eq T D] at ha
    have b := hb a u ha fu hu
    have t := Nat.mul_le_mul_right a.length (show 2*((n-44)/2) ≤ n-44 by omega)
    rw [Nat.mul_assoc] at t
    omega
  have eq := (tables X ⟨hx,fit.mono (by omega)⟩).small (by omega) fit
  exact eq ▸ (f X).property


/-- The geometric tasks still required at every rank. No assumed
quotient test, no preassigned global normalizer and no IH13. -/
def Geometric (n w : ℕ) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Laws T D f ∧ Tables T D f ∧ Repairs T D ∧
      Inside.Remaining (setData T D).toTower (j+1) w ((n-44)/2)

theorem geometric (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Geometric n ((n+83)/2)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,laws,tables,repairs,rest⟩ := h j T hs
  have step : Setup T D f := ⟨tables.data (by omega) laws,repairs⟩
  exact ⟨D,f,step.reduce_tables hn hs tables rest⟩

theorem geometric253 (h : Geometric 253 168) :
    Infinite (FreeGroup (Fin 2) ⧸ Subgroup.normalClosure
      {g : FreeGroup (Fin 2) | ∃ x, g = x ^ 253}) :=
  geometric (by decide) (by decide) h

theorem geometric235 (h : Geometric 235 159) : Infinite (Burnside 2 235) :=
  geometric (by decide) (by decide) h

theorem geometric233 (h : Geometric 233 158) : Infinite (Burnside 2 233) :=
  geometric (by decide) (by decide) h

theorem geometric231 (h : Geometric 231 157) : Infinite (Burnside 2 231) :=
  geometric (by decide) (by decide) h

end Burnside253.Paths
