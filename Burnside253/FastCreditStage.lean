-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastForms
import Burnside253.FlexInit

/-! If an inadmissible bar lay entirely in either arm, it would inherit
the correction promised by that arm. Hence such a bar crosses the middle.
Its two partial lengths keep a margin of 65 periods each. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A X L E R : Wd m} {p : ℕ} {I : Span}

theorem CreditFit.cross (h : CreditFit T A) (lb : 195 ≤ n) (gate : HasShortGate T)
    (sub : A <+: X) (bar : Bar (nextRoots T hn) X p I)
    (over : n*p < I.width+72*p)
    (bad : ¬Permit T hn X p I) :
    A.length < I.stop ∧ A.length-I.start+65*p ≤ n*p := by
  have num := Nat.mul_le_mul_right p lb
  rcases h sub bar with ordinary|⟨upper,small,credit⟩
  · unfold Span.stop at *
    omega
  have upper := upper 65 (by omega)
  by_cases yes : I.stop ≤ A.length
  · rw [min_eq_left yes,Span.stop,Nat.add_sub_cancel_left] at upper credit
    exact (bad ⟨by omega,gate,small,credit⟩).elim
  omega

theorem crossing_credit [Splice6 T] (lb : 195 ≤ n) (can : L++E++R ∈ T.Can k)
    (le : CreditFit T (L++E)) (er : CreditFit T (invRev (E++R)))
    (bad : ¬Flexible T hn (L++E++R)) :
    ∃ P U Q c, L++E++R = P++U++Q ∧ P <+: L ∧ P.length < L.length ∧
      Q <:+ R ∧ Q.length < R.length ∧ Selection.Root T k c ∧ FracPower c U ∧
      ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q ∧
      (n-72)*c.length < U.length ∧
      L.length-P.length+E.length+65*c.length ≤ n*c.length ∧
      E.length+(R.length-Q.length)+65*c.length ≤ n*c.length := by
  have fail : ∃ p I, Bar (nextRoots T hn) (L++E++R) p I ∧ 52*p ≤ I.width ∧
      ¬Qualified T hn (L++E++R) p I := by
    by_contra! none
    exact bad ⟨can,fun {p I} bar large => none p I bar large⟩
  obtain ⟨p,I,bar,wide,wrong⟩ := fail
  have gate : HasShortGate T := short_gate_of_six (T:=T) hn
  have over : n*p<I.width+72*p := lt_of_not_ge (fun h => wrong (.inl h))
  obtain ⟨late,lp⟩ := le.cross lb gate (List.prefix_append _ _) bar over
    (fun permit => wrong (.inr (.inl permit)))
  have suff : E++R <:+ L++E++R := ⟨L,(List.append_assoc ..).symm⟩
  obtain ⟨early,lq⟩ := er.cross lb gate (prefix_invRev_of_suffix suff)
    (bar.mirror (D:=withRoots T) rfl) over (fun permit => wrong (.inr (.inr permit)))
  rw [Span.end_refl bar.bound] at early
  simp only [FreeGroup.invRev_length,List.length_append,Span.reflect,Span.stop] at early late lp lq
  obtain ⟨u,hit,per,rfl⟩ := bar.hit wide
  simp only at early late lp lq over
  obtain ⟨P,U,Q,c,e,st,_,width,hc,size,fu,hm,_⟩ :=
    Marks.literal (nextRoots_ctx T (withRoots T) hn rfl) hit
  rw [per] at size
  have sz := congrArg List.length e
  simp only [List.length_append] at sz
  have pl : P <+: L := List.prefix_of_prefix_length_le
    (show P <+: L++E++R from ⟨U++Q,by rw [←List.append_assoc,e]⟩)
    (show L <+: L++E++R from ⟨E++R,by rw [List.append_assoc]⟩) (by omega)
  have qr : Q <:+ R := List.suffix_of_suffix_length_le
    (show Q <:+ L++E++R from ⟨P++U,e.symm⟩) (List.suffix_append _ _) (by omega)
  refine ⟨P,U,Q,c,e,pl,by omega,qr,by omega,(at_root rfl hn).mp hc,fu,hm,?_,?_,?_⟩
  · rw [Nat.sub_mul,size]
    omega
  all_goals rw [size];omega

end Burnside253.Paths.WindowTurn
