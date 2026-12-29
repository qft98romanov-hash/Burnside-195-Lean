-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairRoute
import Burnside253.PairMarks
import Burnside253.Tables

/-! # Geometric single-output test at the actual table threshold -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 BurnsideOdd.S72c
open LocalGeometry Paths
variable {m n i w : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)}
    {D : RankData m} {f : Wd m → D.Can}

/-- The exponent may be chosen separately for each input period. Only
one value of f is tested. An unchanged output is automatic. -/
def Window (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (f : Wd m → D.Can) (w : ℕ) (hn : 1 ≤ n) : Prop :=
  let V := (setData T D).toTower
  let K := (n-44)/2
  ∀ a, Sample V i w K a → ∃ N, 13 ≤ N ∧ ∀ L U,
    let A := L ++ (List.replicate N a).flatten ++ U
    T.can i (List.replicate (N+20) a).flatten = A →
    Strip T D 83 A → Bounded V (i+1) w A →
    Band (nextRoots T hn) A L.length a.length K N →
    (f A).val ≠ A → Marked V i a (f A).val

theorem Window.complete (hn : 208 ≤ n) (hw : 32 ≤ w) (hi : 2*w ≤ n+83)
    (hs : Selection.UpTo T i) (h : Setup T D f) (tables : Tables T D f)
    (test : Window T D f w (by omega)) : WordStep T D f w := by
  let E := install h.toData (le_trans (by decide) hn)
  have through : Step.Through12 T E := h.through hn hs
  let V := Step.partialTower (le_trans (by decide) hn) T E through
  have h5 : RootOverlap V.toTower i :=
    RootOverlap.ofSelection V.toTower (by omega) (Step.new_rel T E through)
  let K := (n-44)/2
  have fix : ∀ X, X ∈ V.Can i → Bounded V.toTower (i+1) K X → X ∈ V.Can (i+1) := by
    intro X hx hb
    rw [show V.Can (i+1) = D.Can from setData_Can_succ T E]
    rw [show V.Can i = T.Can i from setData_Can_of_le T E le_rfl] at hx
    have fit : Fits (roots D n) (n-44) X := by
      intro a ha u hu fu
      rw [← rt_eq T D] at ha
      have b := hb a u ha fu hu
      have t := Nat.mul_le_mul_right a.length (show 2*K ≤ n-44 by unfold K;omega)
      rw [Nat.mul_assoc] at t
      omega
    have eq := (tables X ⟨hx,fit.mono (by omega)⟩).small (by omega) fit
    exact eq ▸ (f X).property
  have high : 52 ≤ K := by unfold K;omega
  have ok : Test V.toTower i w K := by
    intro a s
    obtain ⟨N,hN,q⟩ := test a ⟨s.prim,s.live,s.old,s.size,s.mark⟩
    obtain ⟨L,U,powers⟩ := s.family (by omega) V.h7 V.h11 V.h12 le_rfl h5
      ((setData T E).ih9 i le_rfl) hw (by omega)
    obtain ⟨eq,bd⟩ := powers N (by omega)
    let A := L ++ (List.replicate N a).flatten ++ U
    have eq' : T.can i (List.replicate (N+20) a).flatten = A :=
      (congrFun (setData_can_of_le T E le_rfl) _).symm.trans eq
    have old : A ∈ T.Can i := by rw [← eq'];exact T.toTower.can_mem i le_rfl _
    have strip : Strip T D 83 A := bounded_strip hi old bd
    have roots_eq : (nextRoots T (by omega)).set = Rt V.toTower (i+1) :=
      (nextRoots_eq T D (by omega) h.selected).trans (rt_eq T D).symm
    have band := frame_band roots_eq hN high (by unfold K;omega) s.prim s.mark bd
    refine .inl ⟨(f A).val,?_,?_⟩
    · rw [show V.Can (i+1) = D.Can from setData_Can_succ T E]
      exact (f A).property
    by_cases same : (f A).val = A
    · rw [same]
      exact unchanged s.mark (by omega) (by omega) L U
    exact q L U eq' strip bd band same
  have all := Test.occurs_at hn V.h7 V.h11 V.h12 le_rfl h5
    ((setData T E).ih9 i le_rfl) ((setData T E).ih13 i le_rfl) (by omega) fix ok
  have eo : V.can i = (setData T D).can i :=
    (setData_can_of_le T E le_rfl).trans (setData_can_of_le T D le_rfl).symm
  unfold Inside.Occurs at all
  rw [eo] at all
  exact ⟨h,all⟩

def Checks (n w : ℕ) (hn : 1 ≤ n) : Prop :=
  ∀ (j : ℕ) (T : TowerFull 2 n 10 0 ((j+1 : ℕ) : ℕ∞)), Selection.UpTo T (j+1) →
    ∃ (D : RankData 2) (f : Wd 2 → D.Can), Laws T D f ∧ Tables T D f ∧ Repairs T D ∧
      Window T D f w hn

theorem from_checks (hn : 208 ≤ n) (ho : n % 2 = 1)
    (h : Checks n ((n+83)/2) (by omega)) : Infinite (Burnside 2 n) := by
  apply from_words hn ho
  intro j T hs
  obtain ⟨D,f,laws,tables,repairs,check⟩ := h j T hs
  exact ⟨D,f,check.complete hn (by omega) (by omega) hs
    ⟨tables.data (by omega) laws,repairs⟩ tables⟩

theorem window235 (h : Checks 235 159 (by decide)) : Infinite (Burnside 2 235) :=
  from_checks (by decide) (by decide) h

theorem window233 (h : Checks 233 158 (by decide)) : Infinite (Burnside 2 233) :=
  from_checks (by decide) (by decide) h

theorem window231 (h : Checks 231 157 (by decide)) : Infinite (Burnside 2 231) :=
  from_checks (by decide) (by decide) h

end Burnside253.Pair
