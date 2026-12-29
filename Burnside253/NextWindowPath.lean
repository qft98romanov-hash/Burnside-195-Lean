-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextWindow

/-! An iterated product preparation with the inherited shoulders and
the data of the actual last turn. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a P U Q V X Y L E R A B : Wd m}

/-- Recover the phase even on the branch that erases a complete
relator. The remaining tail need not be short. -/
theorem turn_phase (hn : 11 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (rt : Selection.Root T k a)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (hv : TurnCompl n a U V) :
    ∃ i, U <+: (List.replicate i a).flatten := by
  rcases hv with before|after
  · exact ⟨n,_,before⟩
  have pos : 1 ≤ n := by omega
  obtain ⟨b,hb,frac⟩ := occ.1
  have rb := (at_root sel pos).mp hb
  obtain ⟨j,i,pre⟩ := S44b.frac_prefix_rot rb.prim.length_pos frac
  have rc := rb.rotate pos le_rfl j
  have short := (show (List.replicate n a).flatten <+: U from ⟨V,after.symm⟩).trans pre
  have same : a = b.rotate j := by
    by_contra ne
    have big := Nat.mul_le_mul_right a.length hn
    rcases le_total a.length (b.rotate j).length with l|l
    · have h := (Selection.same_overlap rt rc ne l (List.prefix_refl _) short).1
      rw [length_flatten_replicate] at h
      omega
    · have h := (Selection.same_overlap rc rt (Ne.symm ne) l short (List.prefix_refl _)).1
      rw [length_flatten_replicate] at h
      omega
  exact ⟨i,by rw [same];exact pre⟩

/-- The input of the last turn is cut as P ++ x ++ E ++ y ++ Q.
The inherited prefixes and suffixes include the two nonempty pieces
x and y. Their widths and the old and new words are recorded literally. -/
def LastTurn (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (one : 1 ≤ n)
    (A B X : Wd m) : Prop :=
  ∃ P x E y Q a V, P++x <+: A ∧ y++Q <:+ B ∧ 0 < x.length ∧ 0 < y.length ∧
    Fits (roots D n) 62 E ∧ P++(x++E++y)++Q ∈ T.Can k ∧
    Selection.Root T k a ∧ ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P (x++E++y) Q ∧
    (n-72)*a.length < (x++E++y).length ∧ (x++E++y).length ≤ n*a.length+75*a.length ∧
    TurnCompl n a (x++E++y) V ∧ T.can k (P++V++Q) = X ∧
    (setData T D).toTower.cls (k+1) X = (setData T D).toTower.cls (k+1) (P++(x++E++y)++Q) ∧
    Spans (nextRoots T one) P Q X

theorem LastTurn.extend {one : 1 ≤ n} (h : LastTurn T D one A B X) (la : A <+: L) (rb : B <:+ R) :
    LastTurn T D one L R X := by
  obtain ⟨P,x,E,y,Q,a,V,p,q,rest⟩ := h
  exact ⟨P,x,E,y,Q,a,V,p.trans la,q.trans rb,rest⟩

theorem LastTurn.spans {one : 1 ≤ n} (h : LastTurn T D one A B X) : Spans (nextRoots T one) A B X := by
  obtain ⟨P,x,E,y,Q,a,V,p,q,_,_,_,_,_,_,_,_,_,_,_,s⟩ := h
  exact s.restrict_ends ((List.prefix_append _ _).trans p) ((List.suffix_append _ _).trans q)

/-- Refine a single step with the geometry of its actual output,
even when the step terminates in the 86 strip. -/
theorem lastTurn_of_step (hn : 150 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R)
    (e : L++E++R = P++U++Q)
    (pl : P <+: L) (lp : P.length < L.length) (qr : Q <:+ R) (lq : Q.length < R.length)
    (rt : Selection.Root T k a) (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (over : (n-72)*a.length < U.length) (hv : TurnCompl n a U V) (hx : T.can k (P++V++Q) = X) :
    LastTurn T D (by omega) L R X := by
  obtain ⟨i,pre⟩ := turn_phase (by omega) sel rt occ hv
  have root : a ∈ roots D n := by rw [← nextRoots_eq T D (by omega) sel];exact rt
  have bound := ((fl.append fe).append fr) a root U ⟨P,Q,e.symm⟩ ⟨i,pre.isInfix⟩
  have upper : U.length ≤ n*a.length+75*a.length := by
    simp only [Nat.add_mul] at bound
    omega
  have long : n*a.length ≤ U.length+72*a.length := by rw [Nat.sub_mul] at over;omega
  rw [e] at can
  have sp := turn_spans hn sel rt can occ pre long upper hv
  have cls := turn_class (P:=P) (Q:=Q) sel rt hv
  rw [hx] at sp cls
  obtain ⟨x,rfl⟩ := pl
  obtain ⟨y,rfl⟩ := qr
  rw [List.length_append] at lp lq
  have eq : x++E++y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  exact ⟨P,x,E,y,Q,a,V,List.prefix_refl _,List.suffix_refl _,by omega,by omega,
    fe,by rwa [eq],rt,by rwa [eq],by rwa [eq],by rwa [eq],by rwa [eq],hx,by rwa [eq],sp⟩

theorem iterate_spans {L E R : Wd m} (hn : 252 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (can : L++E++R ∈ T.Can k) (fl : Fits (roots D n) (n+44) L)
    (fe : Fits (roots D n) 62 E) (fr : Fits (roots D n) (n+44) R) :
    ∃ X, Strip T D (n-144) X ∧ (setData T D).toTower.cls (k+1) X =
      (setData T D).toTower.cls (k+1) (L++E++R) ∧
      (X = L++E++R ∨ LastTurn T D (by omega) L R X) := by
  by_cases good : Fits (roots D n) (n+(n-144)) (L++E++R)
  · exact ⟨_,⟨can,good⟩,rfl,.inl rfl⟩
  obtain ⟨P,U,Q,a,V,X,e,pl,lp,qr,lq,rt,occ,over,hv,hx,old,cls,result⟩ :=
    product_step (by omega) sel can fl fe fr le_rfl (by omega) good
  have final := lastTurn_of_step (by omega) sel can fl fe fr e pl lp qr lq rt occ over hv hx
  rcases result with done|⟨_,_,A,G,B,eq,pa,sc,fit,_⟩
  · exact ⟨X,⟨old,done.2.mono (by omega)⟩,cls,.inr final⟩
  rw [eq] at old cls final
  obtain ⟨Z,hz,c,hist⟩ := iterate_spans hn sel old (fl.infix (pa.trans pl).isInfix)
    fit (fr.infix (sc.trans qr).isInfix)
  refine ⟨Z,hz,c.trans cls,.inr ?_⟩
  rcases hist with rfl|turn
  · exact final
  · exact turn.extend (pa.trans pl) (sc.trans qr)
termination_by L.length
decreasing_by exact lt_of_le_of_lt pa.length_le lp

end Burnside253.Paths.WindowTurn
