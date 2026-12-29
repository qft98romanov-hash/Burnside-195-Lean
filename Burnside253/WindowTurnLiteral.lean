-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurn
import Burnside253.Trim

/-! Rigidity of the old tail in types 3 and 4. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q K Y V : Wd m}

/-- A nonfree suffix retained by the new representative forces the
turn to be literal. The suffix even fits inside the literal remainder. -/
theorem literal (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Y++Q) (tail : Y <:+ U)
    (bad : ¬ Sec72.Free (roots D n) 10 Y) :
    ∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Y = P++R ∧ Y <:+ R := by
  rw [← nextRoots_eq T D hn sel] at bad
  unfold Sec72.Free at bad
  push Not at bad
  obtain ⟨b,hb,C,E,e⟩ := bad
  change Selection.Root T k b at hb
  have bigpre : (List.replicate n a).flatten ++ U <+: (List.replicate (n+i) a).flatten := by
    obtain ⟨Z,ez⟩ := pre
    exact ⟨Z,by rw [flatten_replicate_add,List.append_assoc,ez]⟩
  obtain ⟨H,shift⟩ := S44b.prefix_pow_comparable pre bigpre (by simp)
  have canH : P++U++H++Q ∈ T.Can k := by
    obtain ⟨Z,ez⟩ := S44b.prefix_pow_comparable (List.prefix_refl (List.replicate 10 a).flatten)
      pre (by rw [length_flatten_replicate];omega)
    have old : P++(List.replicate 10 a).flatten++(Z++Q) ∈ T.Can k := by
      simpa only [← ez,List.append_assoc] using can
    have extra := T.ih11 k le_rfl a P (Z++Q) P (Z++Q) rt.prim rt.red rt.fresh old old
      (n+10) (by omega)
    rw [List.append_assoc P U,shift,← ez]
    simpa only [flatten_replicate_add,List.append_assoc] using extra
  have newH : K++Y++H++Q ∈ T.Can k := by
    obtain ⟨J,ej⟩ := tail
    have nc := T.toTower.can_mem k le_rfl (P++V++Q)
    rw [res,← e] at nc
    rw [← ej,← e] at canH
    have extra := T.ih11 k le_rfl b (K++C) (E++Q) (P++J++C) (E++H++Q)
      hb.prim hb.red hb.fresh (by simpa only [List.append_assoc] using nc)
      (by simpa only [List.append_assoc] using canH) 10 le_rfl
    rw [← e]
    simpa only [List.append_assoc] using extra
  have eq : K++Y++H = P++U := by
    rw [T.can_turn_eq le_rfl hv,← S41.invRev_pow] at res
    have cl := congrArg (T.toTower.cls k) res
    rw [T.toTower.cls_can le_rfl,Tower.cls_append,Tower.cls_append _ _ (K++Y) Q] at cl
    have part := mul_right_cancel cl
    have same : T.can k (K++Y++H++Q) = T.can k (P++U++Q) := by
      apply (T.toTower.cls_eq_iff le_rfl).mp
      rw [Tower.cls_append,Tower.cls_append _ _ (K++Y),← part,
        Tower.cls_append _ _ (_++invRev _) U, mul_assoc _ _ (T.toTower.cls k H),
        ← Tower.cls_append,shift]
      simp only [Tower.cls_append,Tower.cls_invRev]
      group
    rw [T.ih6 k le_rfl _ newH,T.ih6 k le_rfl _ can] at same
    exact List.append_cancel_right same
  have whole : Y++H <:+ U := by
    have y : Y++H <:+ U++H := by
      obtain ⟨J,ej⟩ := tail
      exact ⟨J,by rw [← List.append_assoc,ej]⟩
    have u : U <:+ U++H := ⟨_,shift.symm⟩
    rcases le_total (Y++H).length U.length with l|l
    · exact List.suffix_of_suffix_length_le y u l
    obtain ⟨J,ej⟩ := List.suffix_of_suffix_length_le u y l
    have f : FracPower a (J++U++[]) := by
      rw [List.append_nil,ej]
      exact ⟨n+i, y.isInfix.trans (shift ▸ bigpre.isInfix)⟩
    have lft : P = K++J := by
      rw [List.append_assoc,← ej,← List.append_assoc] at eq
      exact (List.append_cancel_right eq).symm
    have := (occ.2 J [] K Q lft (by simp) ⟨a,(at_root sel hn).mpr rt,f⟩).1
    rw [← ej,this,List.nil_append]
  obtain ⟨J,ej⟩ := whole
  rw [← List.append_assoc] at ej
  refine ⟨J++Y,?_,?_,List.suffix_append _ _⟩
  · rw [← ej] at shift
    rw [← List.append_assoc] at shift
    exact ej.symm.trans (List.append_cancel_right shift)
  · rw [← ej,← List.append_assoc P] at eq
    exact List.append_cancel_right eq


theorem tail_split {Z : Wd m} (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (large : 10*a.length ≤ U.length) (hv : TurnCompl n a U V)
    (res : T.can k (P++V++Q) = K++Z) (tail : TurnTail n 10 a U Q Z) :
    (∃ Y R, Z = Y++R ∧ R <:+ Q ∧ Fits (roots D n) 20 Y) ∨
    (∃ R, U = (List.replicate n a).flatten ++ R ∧ K++Z = P++R++Q) := by
  obtain ⟨s,hs,_,hz⟩ := tail
  rcases le_total Z.length Q.length with l|l
  · refine .inl ⟨[],Z,by simp,List.suffix_of_suffix_length_le hz (List.suffix_append _ _) l,?_⟩
    intro b hb M sub fr
    have := sub.length_le
    simp at this
    simp [this]
  obtain ⟨Y,rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append s Q) hz l
  have sy : Y <:+ U := by
    obtain ⟨J,ej⟩ := hz
    rw [← List.append_assoc] at ej
    exact (show Y <:+ s from ⟨J,List.append_cancel_right ej⟩).trans hs
  by_cases bad : Sec72.Free (roots D n) 10 Y
  · refine .inl ⟨Y,Q,rfl,List.suffix_refl _,?_⟩
    rw [← nextRoots_eq T D hn sel] at bad ⊢
    intro b hb M sub fr
    have := Sec72.Free.bnd (nextRoots T hn).rotate hb bad M sub fr
    omega
  rw [← List.append_assoc] at res ⊢
  obtain ⟨R,eq,he,_⟩ := literal hn sel rt can occ pre large hv res sy bad
  exact .inr ⟨R,eq,by rw [he]⟩

end Burnside253.Paths.WindowTurn
