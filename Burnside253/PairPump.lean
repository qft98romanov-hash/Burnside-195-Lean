-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Remaining

/-! # Three cuts on a single word

Splice only at the old rank. Two occurrences separated by one step
allow all repetitions in the old language, even if the occurrences
overlap. A single distant cut identifies the text in a NEW word.
Neither the nine intervening translates nor their order are needed. -/
namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Inside
variable {m n i t : ℕ} {R : ℕ∞} {T : Tower m n 10 0 R}
variable {B Y L U X P Q H A W : Wd m} {C : Set (Wd m)}

/-- A location where canonical contexts can be recombined. -/
def Gate (C : Set (Wd m)) (B : Wd m) : Prop :=
  ∀ L U P Q, L ++ B ++ U ∈ C → P ++ B ++ Q ∈ C → L ++ B ++ Q ∈ C

/-- The same block appears again after the text Y. Overlap is allowed. -/
def Loop (C : Set (Wd m)) (B Y : Wd m) : Prop :=
  ∃ H A W, H ++ B ++ A ∈ C ∧ H ++ B ++ A = H ++ Y ++ B ++ W

def Cut (X B L : Wd m) : Prop := ∃ U, X = L ++ B ++ U

theorem gate_of_fresh (h11 : T.H11) (hi : (i : ℕ∞) ≤ R)
    (hb : Primitive B) (red : CycRed B)
    (fresh : ∀ j, j ≤ i → (List.replicate n B).flatten ∉ T.Rel j) :
    Gate (T.Can i) (List.replicate 10 B).flatten :=
  fun L U P Q h g => h11 i hi B L U P Q hb red fresh h g 10 le_rfl

theorem Gate.iterate (gate : Gate C B) (loop : Loop C B Y)
    (left : L ++ B ++ U ∈ C) (right : P ++ B ++ Q ∈ C) (j : ℕ) :
    L ++ (List.replicate j Y).flatten ++ B ++ Q ∈ C := by
  obtain ⟨H,A,W,hA,e⟩ := loop
  have tail : B++A = Y++B++W := by
    simp only [List.append_assoc] at e
    rw [List.append_assoc]
    exact List.append_cancel_left e
  have step (M F : Wd m) (h : M ++ B ++ F ∈ C) :
      M ++ Y ++ B ++ W ∈ C := by
    have r := gate M F H A h hA
    rw [List.append_assoc,tail] at r
    simpa only [List.append_assoc] using r
  suffices all : ∀ k, ∃ V, L ++ (List.replicate k Y).flatten ++ B ++ V ∈ C by
    obtain ⟨V,v⟩ := all j
    exact gate _ _ _ _ v right
  intro k
  induction k with
  | zero => exact ⟨U,by simpa using left⟩
  | succ k ih =>
    obtain ⟨V,hv⟩ := ih
    refine ⟨W,?_⟩
    rw [Sec72.flatten_replicate_succ,← List.append_assoc]
    exact step _ _ hv

/-- Identify one output from three independent old input words.
Only a class comparison with that output is required. -/
theorem extract (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (loop : Loop (T.Can i) B Y) (left : L ++ B ++ U ∈ T.Can i)
    (right : P ++ B ++ Q ∈ T.Can i) (can : X ∈ T.Can i)
    (val : T.cls i X = T.cls i L * T.cls i Y ^ t * T.cls i B * T.cls i Q) :
    (List.replicate t Y).flatten <:+: X := by
  have e : T.cls i X = T.cls i (L ++ (List.replicate t Y).flatten ++ B ++ Q) := by
    simp only [T.cls_append,T.cls_pow,val]
  have id := (T.cls_eq_iff hi).mp e
  rw [T.ih6 i hi _ can,T.ih6 i hi _ (gate.iterate loop left right t)] at id
  exact ⟨L,B++Q,by rw [id,List.append_assoc (L++_)]⟩

theorem Cut.prefix (c : Cut X B L) : L <+: X := by
  obtain ⟨V,rfl⟩ := c
  exact ⟨B++V,by simp⟩

/-- One return that records a displacement, and a distant occurrence
whose class records its t-th power. -/
theorem forward (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (can : X ∈ T.Can i) (zero : Cut X B L) (step : Cut X B (L++Y))
    (far : Cut X B P)
    (val : T.cls i P = T.cls i L * T.cls i Y ^ t) :
    (List.replicate t Y).flatten <:+: X := by
  obtain ⟨U,z⟩ := zero
  obtain ⟨W,s⟩ := step
  obtain ⟨Q,f⟩ := far
  have left : L ++ B ++ U ∈ T.Can i := z ▸ can
  have right : P ++ B ++ Q ∈ T.Can i := f ▸ can
  exact extract hi gate ⟨L,U,W,left,z.symm.trans s⟩ left right can
    (by rw [f,T.cls_append,T.cls_append,val])


/-- Nothing is required about the order of the cuts.  A translation
that shortens the prefix gives the inverse period in the reverse word. -/
theorem recover (hi : (i : ℕ∞) ≤ R) (gate : Gate (T.Can i) B)
    (can : X ∈ T.Can i) (zero : Cut X B L) (step : Cut X B U)
    (far : Cut X B P) {g : FreeGroup (Fin m) ⧸ T.N i}
    (once : T.cls i U = T.cls i L * g) (many : T.cls i P = T.cls i L * g ^ t) :
    ∃ Y, T.cls i Y = g ∧
      ((List.replicate t Y).flatten <:+: X ∨
       (List.replicate t Y).flatten <:+: FreeGroup.invRev X) := by
  by_cases le : L.length ≤ U.length
  · obtain ⟨Y,y⟩ := List.prefix_of_prefix_length_le zero.prefix step.prefix le
    rw [← y] at once step
    rw [T.cls_append] at once
    have e := mul_left_cancel once
    exact ⟨Y,e,.inl (forward hi gate can zero step far (by rw [e,many]))⟩
  obtain ⟨Y,y⟩ := List.prefix_of_prefix_length_le step.prefix zero.prefix (by omega)
  rw [← y] at zero
  have eq : T.cls i L = T.cls i U * T.cls i Y := by rw [← y,T.cls_append]
  have gye : T.cls i Y = g⁻¹ := by
    rw [once,mul_assoc] at eq
    have e := mul_left_cancel ((mul_one (T.cls i L)).trans eq)
    exact (inv_eq_of_mul_eq_one_right e.symm).symm
  obtain ⟨Z,z⟩ := zero
  obtain ⟨W,s⟩ := step
  obtain ⟨Q,f⟩ := far
  have left : P ++ B ++ Q ∈ T.Can i := f ▸ can
  have right : U ++ B ++ W ∈ T.Can i := s ▸ can
  have last : U ++ Y ++ B ++ Z ∈ T.Can i := z ▸ can
  have val : T.cls i L = T.cls i P * T.cls i Y ^ t := by
    rw [many,gye,inv_pow,mul_assoc,mul_inv_cancel,mul_one]
  have ans : (List.replicate t Y).flatten <:+: X :=
    extract hi gate ⟨U,W,Z,right,s.symm.trans z⟩ left last can (by
      rw [z,T.cls_append,T.cls_append,y,val]
      )
  refine ⟨FreeGroup.invRev Y,by rw [T.cls_invRev,gye,inv_inv],.inr ?_⟩
  rw [← S41.invRev_pow]
  exact S41.infix_invRev ans

theorem old_eq (h : T.cls i L = T.cls i U) : T.cls (i+1) L = T.cls (i+1) U :=
  QuotientGroup.eq.mpr (T.N_mono (Nat.le_succ i) (QuotientGroup.eq.mp h))

theorem witness (h7 : T.H7) (hi : ((i+1 : ℕ) : ℕ∞) ≤ R)
    (gate : Gate (T.Can i) B) (can : X ∈ T.Can (i+1))
    (zero : Cut X B L) (step : Cut X B U) (far : Cut X B P)
    (once : T.cls i U = T.cls i L * T.cls i W)
    (many : T.cls i P = T.cls i L * T.cls i W ^ 10)
    (hc : Conj (relN T.Rel (i+1)) A W) : Witness T (i+1) A := by
  obtain ⟨Y,eq,occ⟩ := recover (rk_pred hi) gate (T.can_mono_mem (Nat.le_succ i) hi can)
    zero step far once many
  obtain ⟨g,hg⟩ := conj_quot hc
  have cy : Conj (relN T.Rel (i+1)) A Y := conj_of_quot g ((old_eq eq).trans hg)
  exact occ.elim (fun h => ⟨Y,X,cy,can,h⟩)
    (fun h => ⟨Y,_,cy,T.invRev_mem_can h7 hi can,h⟩)

end Burnside253.Pair
