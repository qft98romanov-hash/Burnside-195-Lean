-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatChoice

/-! One insertion in the old group and its exact amortized cost. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- One output costs the old remainder plus two short sides, two
cuts and the reverse block of measure at most d+10. -/
noncomputable def toll (S : Set (Wd m)) (Z : Wd m) (d : ℕ) :=
  score S Z + d + 40

namespace Frame
variable (w : Frame T D b H U Z k d)
include w

theorem cheap : toll (current T D) Z d < score (current T D) (H++U++Z) := by
  have lo : k-10 ≤ score (current T D) (H++U) := by
    rw [w.whole]
    exact Pack10.full w.rot w.member w.root.prim k
  have h := Pack10.add (current T D) (H++U) Z
  have := w.gap
  unfold toll
  omega

theorem tail_score (cap : score (current T D) P ≤ budget)
    (fr : FracPower b (invRev V)) (size : V.length < (d+10)*b.length)
    (left : Sec72.Free (current T D) 10 A) (right : Sec72.Free (current T D) 10 E)
    (hz : J <:+ Z) :
    score (current T D) (P++A++V++E++J) ≤ budget + toll (current T D) Z d := by
  have rev : FracPower (invRev b) V := by simpa only [FreeGroup.invRev_invRev] using fracPower_invRev fr
  have rv : score (current T D) V ≤ (d+10)-10 := by
    exact raw_strict (Vw T D) w.ih3 (root_independent w.one w.sel) (rt_inv _ w.ih3 _ w.member)
      rev (by rw [FreeGroup.invRev_length];exact size)
  have x := Pack10.right w.rot (X:=P) left
  have y := cut w.rot (P++A) V
  have z := Pack10.right w.rot (X:=P++A++V) right
  have t := cut w.rot (P++A++V++E) J
  have u := mono (current T D) hz.isInfix
  unfold toll
  omega

theorem protect (cap : score (current T D) P ≤ budget)
    (fr : FracPower b (invRev V)) (long : b.length ≤ V.length)
    (size : V.length < (d+10)*b.length)
    (left : Sec72.Free (current T D) 10 A) (right : Sec72.Free (current T D) 10 E)
    (hz : R <:+ Z++H) (pos : 0 < R.length) :
    Protected (current T D) b H U Z (P++A++V++E++R) (budget + toll (current T D) Z d) := by
  refine ⟨w.shield_after fr long right hz,?_⟩
  obtain ⟨B,h⟩ := hz
  rcases List.append_eq_append_iff.mp h with ⟨J,t,e⟩|⟨J,t,e⟩
  · exact ⟨_,H,by rw [e,← List.append_assoc],List.suffix_refl _,
      by rw [w.h_size];have := w.root.prim.length_pos;omega,
      w.tail_score cap fr size left right (show J <:+ Z from ⟨B,t.symm⟩)⟩
  have h0 : ([] : Wd m) <:+ Z := ⟨Z,List.append_nil _⟩
  exact ⟨P++A++V++E,R,rfl,⟨J,e.symm⟩,pos,by simpa only [List.append_nil] using w.tail_score cap fr size left right h0⟩

/-- Turn the unique occurrence containing the current U.  The
based insertion is made at the cut just before U.  It does not
depend on how many reserve letters survived the preceding turn. -/
theorem step (p : Protected (current T D) b H U Z P budget)
    (can : P++U++(Z++H++F) ∈ T.Can i) :
    ∃ P', P'++F ∈ T.Can i ∧
      T.toTower.cls i (P++invRev (prod b n)++U++(Z++H)) = T.toTower.cls i P' ∧
      Protected (current T D) b H U Z P' (budget + toll (current T D) Z d) := by
  obtain ⟨L,X,Y,Q,a,S,c,pl,e,h,eqb,r,sz,xpos⟩ := w.chosen p can
  obtain ⟨A,G,B,cor⟩ := h.exists_corresponding w.sel
  obtain ⟨maximal,L',d₁,d₂,d₃,V,e₁,e₂,e₃,Q',N,M,t,eqL,eqR,rfl⟩ := cor
  have left := w.free_side (X:=d₃) ⟨_,_,_,t.triD,.inr (.inr rfl)⟩
  have rem := w.free_side (X:=e₂) ⟨_,_,_,t.triE,.inr (.inl rfl)⟩
  have right := w.free_side (X:=e₃) ⟨_,_,_,t.triE,.inr (.inr rfl)⟩
  obtain ⟨R,rq,tail,pos⟩ := w.remaining
    (show Z++H++F=Y++e₂++Q' by rw [e,t.hR,List.append_assoc]) sz rem
  let P' := L'++d₃++V++e₃++R
  have can' : T.can i (P++invRev (prod b n)++U++(Z++H)++F)=P'++F := by
    have out := t.hres
    change (setData T D).can i _ = _ at out
    rw [setData_can_of_le T D le_rfl,rq] at out
    rw [List.append_assoc _ (Z++H) F,e,pl,←r,based_eq]
    exact out.trans (by unfold P';simp only [List.append_assoc])
  refine ⟨P',can' ▸ T.toTower.can_mem i le_rfl _,?_,?_⟩
  · apply mul_right_cancel (b:=T.toTower.cls i F)
    rw [←T.toTower.cls_append,←T.toTower.cls_append]
    apply (T.toTower.cls_eq_iff le_rfl).mpr
    exact can'.trans (T.toTower.ih6 i le_rfl _ (can' ▸ T.toTower.can_mem i le_rfl _)).symm
  · have t1 := t.hL
    have c' := (mono (current T D) (show L' <+: L from ⟨_,t1.symm⟩).isInfix).trans c
    have len : b.length ≤ V.length := by
      have := (h.margins w.sel t eqL eqR maximal).2.2.2.2.1
      rw [eqb] at this
      omega
    have iv : invRev V <:+: S := by
      have f := S41.infix_invRev (show V <:+: invRev S from ⟨d₂,e₁,t.hv.symm⟩)
      rwa [FreeGroup.invRev_invRev] at f
    have ivf : FracPower b (invRev V) :=
      ⟨n,iv.trans (show S <:+: prod b n from ⟨U++Y,X,r⟩)⟩
    have size : V.length < (d+10)*b.length := by
      have sz1 := iv.length_le
      rw [FreeGroup.invRev_length] at sz1
      have sz2 := congrArg List.length r
      simp only [List.length_append,length_flatten_replicate] at sz2
      have en : n*b.length=k*b.length+d*b.length := by rw [← Nat.add_mul,w.sum]
      have := w.u_size
      rw [Nat.add_mul]
      omega
    exact w.protect c' ivf len size left right tail pos

end Frame
end Burnside253.Repeat
