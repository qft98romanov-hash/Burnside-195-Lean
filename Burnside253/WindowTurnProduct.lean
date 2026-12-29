-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowTurnPrepare

/-! Applying the turn to an inherited product window. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L E R : Wd m}

/-- A reading which exceeds the budget on either shoulder together with
the middle must consume a nonempty part of both shoulders. -/
theorem crosses {S : Set (Wd m)} (fl : Fits S (n+44) L) (fe : Fits S t E)
    (fr : Fits S (n+44) R) (eq : L++E++R = P++U++Q)
    (root : a ∈ S) (f : FracPower a U)
    (large : (n+44+t)*a.length < 2*U.length) :
    P <+: L ∧ P.length < L.length ∧ Q <:+ R ∧ Q.length < R.length := by
  have size := congrArg List.length eq
  simp only [List.length_append] at size
  have p : P.length < L.length := by
    by_contra! late
    have sub : U++Q <:+ E++R :=
      List.suffix_of_suffix_length_le
        (show U++Q <:+ P++U++Q from ⟨P,by rw [List.append_assoc]⟩)
        (show E++R <:+ P++U++Q from ⟨L,by rw [← eq,List.append_assoc]⟩)
        (by simp only [List.length_append]; omega)
    have er : Fits S (n+44+t) (E++R) := (fe.append fr).mono (by omega)
    exact large.not_ge (er a root _ (List.infix_append_left.trans sub.isInfix) f)
  have q : Q.length < R.length := by
    by_contra! early
    have sub : P++U <+: L++E :=
      List.prefix_of_prefix_length_le (List.prefix_append _ Q)
        (show L++E <+: P++U++Q from ⟨R,eq⟩) (by simp only [List.length_append]; omega)
    exact large.not_ge ((fl.append fe) a root _ (List.infix_append_right.trans sub.isInfix) f)
  exact ⟨List.prefix_of_prefix_length_le
    (show P <+: P++U++Q from ⟨U++Q,by rw [List.append_assoc]⟩)
    (show L <+: P++U++Q from ⟨E++R,by rw [← eq,List.append_assoc]⟩) p.le,p,
    List.suffix_of_suffix_length_le (List.suffix_append _ _)
      (show R <:+ P++U++Q from ⟨L++E,eq⟩) q.le,q⟩

/-- Either the new representative is already in the chart or a fresh
window remains, with both inherited shoulders strictly shorter. -/
theorem product_step (hn : 232 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) t E) (fr : Fits (roots D n) (n+44) R)
    (ht : t ≤ 62) (room : 190+t ≤ n)
    (bad : ¬Fits (roots D n) (n+(n-144)) (L++E++R)) :
    ∃ P U Q a V X, L++E++R = P++U++Q ∧
      P <+: L ∧ P.length < L.length ∧ Q <:+ R ∧ Q.length < R.length ∧
      Selection.Root T k a ∧ ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q ∧
      (n-72)*a.length < U.length ∧ TurnCompl n a U V ∧ T.can k (P++V++Q) = X ∧
      X ∈ T.Can k ∧ (setData T D).toTower.cls (k+1) X =
        (setData T D).toTower.cls (k+1) (L++E++R) ∧
      (Strip T D 86 X ∨ (n*a.length+2 < U.length+31*a.length ∧
        U.length < n*a.length+11*a.length ∧ Renew D n P Q X)) := by
  have pos : 1 ≤ n := by omega
  rw [← nextRoots_eq T D pos sel] at bad
  unfold Fits at bad
  push Not at bad
  obtain ⟨b,hb,M,⟨H,K,eq⟩,fm,long⟩ := bad
  have len : 52*b.length ≤ M.length := by
    have := Nat.mul_le_mul_right b.length (show 106 ≤ n+(n-144) by omega)
    omega
  obtain ⟨u,hu,per,_,_,wide⟩ := Marks.cover hb fm eq.symm len
  obtain ⟨P,U,Q,c,e,_,_,width,hc,size,fu,hm,_⟩ := Marks.literal (nextRoots_ctx T D pos sel) hu
  have root := (at_root sel pos).mp hc
  have hc' : c ∈ roots D n := by rw [← rt_eq T D];exact hc
  have over : (n-72)*c.length < U.length := by
    rw [show n+(n-144) = 2*(n-72) by omega,Nat.mul_assoc] at long
    rw [size,per,width]
    omega
  have large : (n+44+t)*c.length < 2*U.length := by
    have h := Nat.mul_le_mul_right c.length (show n+44+t ≤ 2*(n-72) by omega)
    rw [Nat.mul_assoc] at h
    omega
  obtain ⟨pl,lp,qr,lq⟩ := crosses fl fe fr e hc' fu large
  have upper := ((fl.append fe).append fr) c hc' U ⟨P,Q,e.symm⟩ fu
  have bound : U.length ≤ n*c.length+75*c.length := by
    have b := Nat.mul_le_mul_right c.length (show n+44+t+(n+44) ≤ 2*n+150 by omega)
    rw [Nat.add_mul (2*n), Nat.mul_assoc] at b
    omega
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot root.prim.length_pos fu
  have rt := root.rotate pos le_rfl j
  have l : n*(c.rotate j).length ≤ U.length+72*(c.rotate j).length := by
    rw [List.length_rotate]
    rw [Nat.sub_mul] at over
    omega
  obtain ⟨V,X,hv,hx,old,cls,goal⟩ := prepare (by omega) sel rt (e ▸ can) hm pre l
    (by rw [List.length_rotate]; exact bound) (fl.infix pl.isInfix) (fr.infix qr.isInfix)
  exact ⟨P,U,Q,_,V,X,e,pl,lp,qr,lq,rt,hm,by rwa [List.length_rotate],
    hv,hx,old,by rw [e];exact cls,goal⟩

/-- At 252 and above the two-sided preparation iterates by induction
on the length of the left shoulder. No choice of canonical form of
the next rank, or finiteness of a window, is needed. -/
theorem iterate {L E R : Wd m} (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R) :
    ∃ Z, Strip T D (n-144) Z ∧ (setData T D).toTower.cls (k+1) Z =
      (setData T D).toTower.cls (k+1) (L++E++R) := by
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,⟨can,good⟩,rfl⟩
  obtain ⟨P,U,Q,a,V,X,_,pl,lp,qr,_,_,_,_,_,_,old,cls,result⟩ :=
    product_step (by omega) sel can fl fe fr le_rfl (by omega) good
  rcases result with done|⟨_,_,A,B,C,e,pa,sc,fit,_⟩
  · exact ⟨X,⟨old,done.2.mono (by omega)⟩,cls⟩
  rw [e] at old cls
  obtain ⟨Z,hz,c⟩ := iterate hn sel old (fl.infix (pa.trans pl).isInfix)
    fit (fr.infix (sc.trans qr).isInfix)
  exact ⟨Z,hz,c.trans cls⟩
termination_by L.length
decreasing_by exact lt_of_le_of_lt pa.length_le lp

end Burnside253.Paths.WindowTurn
