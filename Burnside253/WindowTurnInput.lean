-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnUnique

/-! Product of two old canonical inputs in the 44 strip. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B X : Wd m}

theorem ih10_input (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ L E R, T.can k (A++B) = L++E++R ∧ L <+: A ∧ R <:+ B ∧
      Fits (roots D n) (n+44) L ∧ Fits (roots D n) 20 E ∧ Fits (roots D n) (n+44) R := by
  obtain ⟨P,I,J,K,Q,F,t,hA,hB,_,can⟩ := T.toTower.ih10_exists le_rfl ha.1 hb.1
  have l : P <+: A := ⟨I++F,by rw [hA,List.append_assoc]⟩
  have r : Q <:+ B := ⟨_,hB.symm⟩
  refine ⟨P,K,Q,can,l,r,ha.2.infix l.isInfix,?_,hb.2.infix r.isInfix⟩
  rw [← nextRoots_eq T D hn sel]
  have free : Sec72.Free (nextRoots T hn).set 10 K :=
    fun a h => t.2.2.1.2 a h.prim (fun j _ hj => h.fresh j hj)
  intro a h W sub fr
  have := Sec72.Free.bnd (nextRoots T hn).rotate h free W sub fr
  omega

/-- For n ≥ 232, after at most one turn every remaining violation of
the chart bound is concentrated in a unique actual list entry. -/
theorem ih10_step (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ X, X ∈ T.Can k ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (A++B) ∧
      (Strip T D (n-144) X ∨
        ∃ P Q, P <+: A ∧ Q <:+ B ∧ Renew D n P Q X ∧
          ∃! u, u ∈ Marks.all (nextRoots T (by omega)).family X ∧
            (n-72)*u.line.p < u.width) := by
  obtain ⟨L,E,R,e,l,r,fl,fe,fr⟩ := ih10_input (by omega) sel ha hb
  have old := T.toTower.can_mem k le_rfl (A++B)
  have cls : (setData T D).toTower.cls (k+1) (T.can k (A++B)) =
      (setData T D).toTower.cls (k+1) (A++B) :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  rw [e] at old cls
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,old,cls,.inl ⟨old,good⟩⟩
  obtain ⟨P,U,Q,a,V,X,_,pl,_,qr,_,_,_,_,_,_,can,c,h⟩ :=
    product_step hn sel old fl fe fr (by decide) (by omega) good
  refine ⟨X,can,c.trans cls,?_⟩
  by_cases fit : Fits (roots D n) (n+(n-144)) X
  · exact .inl ⟨can,fit⟩
  rcases h with done|⟨_,_,renew⟩
  · exact (fit (done.2.mono (by omega))).elim
  exact .inr ⟨P,Q,pl.trans l,qr.trans r,renew,renew.exception hn sel
    (fl.infix pl.isInfix) (fr.infix qr.isInfix) fit⟩

/-- Unconditional chart reduction of the product via two-sided
turns at the original odd threshold 253. -/
theorem ih10_chart (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (ha : Strip T D 44 A) (hb : Strip T D 44 B) :
    ∃ X, Strip T D (n-144) X ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (A++B) := by
  obtain ⟨L,E,R,e,_,_,fl,fe,fr⟩ := ih10_input (by omega) sel ha hb
  have old := T.toTower.can_mem k le_rfl (A++B)
  rw [e] at old
  obtain ⟨X,h,c⟩ := iterate hn sel old fl (fe.mono (by decide)) fr
  refine ⟨X,h,c.trans ?_⟩
  rw [← e]
  exact Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))

end Burnside253.Paths.WindowTurn
