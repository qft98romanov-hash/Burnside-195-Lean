-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastArm

/-! Long complementary pieces. When the new reading ends in the
complement, it can use either a protected prefix or the fixed word's
right correction. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

private theorem long_numbers {Z : Prop} {N h g d P Q u B D s w e : ℕ}
    (pos : 0<e) (lb : 195*p ≤ N)
    (eq : h+g+u+d=N+P+Q) (yb : Q+B=u+D) (dich : B=0 ∨ D=0)
    (ox : P < d+2*p) (oy : Q < u+2*p) (_low : B ≤ 10*p)
    (reach : s ≤ h) (cap : w ≤ s+21*p)
    (ex : w+72*p=N+e)
    (price : (s ≤ g+13*p ∧ (s ≤ g+p ∨ Z)) ∨
      (h ≤ g+24*p ∧ (h ≤ g+12*p ∨ Z) ∧ (w ≤ s+17*p ∨ w < h+B+11*p))) :
    e ≤ 6*p ∧ Z ∧ d+e+2 ≤ P+10*p := by
  have bound := price.imp (fun h => h.1) (fun h => And.intro h.1 h.2.2)
  have fin : e ≤ 6*p ∧ d+e+2 ≤ P+10*p := by
    rcases bound with short|⟨long,far|near⟩ <;> rcases dich with v|v <;> omega
  refine ⟨fin.1,?_,fin.2⟩
  rcases price with ⟨_,h⟩|⟨_,h,far|near⟩ <;> rcases h with h|h
  all_goals first | exact h | rcases dich with v|v <;> omega

def LongPay (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n)
    (X : Wd m) (p i w : ℕ) : Prop :=
  w+66*p ≤ n*p ∧ PriorSmall (nextRoots T hn) X p i ∧
    FirstCredit T (withRoots T) X p i (w+72*p-n*p+2)

theorem long_credit_side (mix : Mix T) {I' : Span} {s e w : ℕ} (lb : 195 ≤ n)
    (h : Square.Side T (withRoots T) p A Y I I')
    (last : L.length ≤ I.stop) (small : 2*I.width ≤ (n+28)*p) (eqS : L.length = I.start+s)
    (cap : w ≤ s+21*p) (ex : w+72*p=n*p+e) (pos : 0<e)
    (cost : (s ≤ I'.width+13*p ∧ (s ≤ I'.width+p ∨ PriorSmall (nextRoots T hn) A p I.start)) ∨
      (I.width ≤ I'.width+24*p ∧ (I.width ≤ I'.width+12*p ∨ PriorSmall (nextRoots T hn) A p I.start) ∧
        (s+17*p<w → ¬RecoveredZero T A L I.start p (2*(w-s-11*p))))) :
    LongPay T hn A p I.start w := by
  obtain ⟨F,H,R,a,S,X,G,V,t,c,rfl,rfl,_,lf,_,hu,hg⟩ := h
  have corr := c
  obtain ⟨hm,L',d₁,d₂,d₃,W,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := c
  obtain ⟨sd,se,lp,lq,_,fr⟩ := t.margins rfl cut hp hq hm
  obtain ⟨ox,oy⟩ := t.margins8 mix (by omega) rfl cut hp hq hm
  have eq : H++invRev e₁++invRev W++invRev d₂ = (List.replicate n a).flatten := by
    rw [← t.eq,← FreeGroup.invRev_invRev (L₁:=S)]
    simp only [cut.hv,FreeGroup.invRev_append,List.append_assoc]
  have len := congrArg List.length eq
  unfold Span.stop at last
  rw [lf] at last eqS cost ⊢
  rw [hu] at last cost small
  rw [Nat.add_mul] at small
  rw [hg] at cost
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate]
    at len
  have ample := Nat.mul_le_mul_right a.length (show 195 ≤ n by omega)
  have base : d₂++W++(e₁++invRev H) = (List.replicate n (invRev a)).flatten := by
    rw [←S41.invRev_pow,← t.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have bigW := (t.margins rfl cut hp hq hm).2.2.2.2.1
  obtain ⟨b,hb,fb⟩ := hm.1
  obtain ⟨N,_,suff,_⟩ := align t.pos (t.root.inverse le_rfl) ((at_root rfl t.pos).mp hb)
    base (by rw [FreeGroup.invRev_length];omega) fb
  have se1 := (List.prefix_append e₁ (invRev H)).trans (List.prefix_append _
    (List.replicate N (invRev a)).flatten)
  obtain ⟨Y,B,D,hB,hD,short⟩ : ∃ Y B D : Wd m, Y++B=e₁ ∧ Y++D=Q ∧
      (B=[] ∨ D=[]) := by
    rcases le_total e₁.length Q.length with l|l
    · obtain ⟨D,hD⟩ := List.prefix_of_prefix_length_le se1 suff l
      exact ⟨e₁,[],D,List.append_nil _,hD,.inl rfl⟩
    · obtain ⟨B,hB⟩ := List.prefix_of_prefix_length_le suff se1 l
      exact ⟨Q,B,[],hB,List.append_nil _,.inr rfl⟩
  have sz := congrArg List.length hD
  have sz' := congrArg List.length hB
  rw [List.length_append] at sz sz'
  have dich : B.length = 0 ∨ D.length = 0 := by
    rcases short with rfl|rfl <;> simp

  have tight : ¬RecoveredZero T (F++H++R) L F.length a.length (2*(w-s-11*a.length)) →
      w < H.length+B.length+11*a.length := by
    intro fail
    by_contra! low
    apply fail
    refine ⟨F,H,R,invRev B,invRev (W++Y),L'++d₃,D++V,a,rfl,le_rfl,?_,?_,?_,t.root,rfl,?_,?_,?_,?_⟩
    · rwa [List.length_append]
    · rw [List.length_append,FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,List.length_append];omega
    · refine ⟨invRev d₂,?_⟩
      rw [← hB] at eq
      simpa only [FreeGroup.invRev_append,List.append_assoc] using eq
    · rw [FreeGroup.invRev_invRev]
      have hh := cut.hres
      change (setData T (withRoots T)).can k _ = _ at hh
      rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc _ e₃,hq,← hD] at hh
      have hh' := T.toTower.can_mem k le_rfl (F++invRev S++R)
      rw [hh] at hh'
      simpa only [List.append_assoc] using hh'
    · have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
      have j : oldClass T (invRev e₁) * oldClass T (e₃++R') = oldClass T R := by
        unfold oldClass
        rw [cut.hR,Tower.cls_invRev,Tower.cls_append,Tower.cls_append,← et]
        group
      rw [hq,← hD,List.append_assoc,← hB,FreeGroup.invRev_append] at j
      unfold oldClass at *
      rw [Tower.cls_append,Tower.cls_invRev _ _ Y,Tower.cls_append, mul_assoc,inv_mul_cancel_left] at j
      exact j
    · rw [FreeGroup.invRev_invRev]
      refine ⟨[],⟨_,List.nil_append _⟩,rfl,?_⟩
      rw [List.append_nil]
      apply Sec72.fracPower_infix fr
      exact ⟨P,D,by simp only [List.append_assoc,hD]⟩

  have bsmall : B.length ≤ 10*a.length := by omega
  obtain ⟨bound,high,credit⟩ := long_numbers (h:=H.length) (p:=a.length)
    (g:=(P++W++Q).length) (d:=d₂.length) (P:=P.length) (Q:=Q.length)
    (u:=e₁.length) (B:=B.length) (D:=D.length) (Z:=PriorSmall (nextRoots T hn) (F++H++R) a.length F.length)
    pos ample (by simp only [List.length_append];omega) (by omega) dich ox oy
    bsmall (by omega) cap ex (cost.imp id (fun h => ⟨h.1,h.2.1,
       or_iff_not_imp_left.mpr (fun bad => tight (h.2.2 (lt_of_not_ge bad)))⟩))
  refine ⟨by omega,high,?_⟩
  apply credit_of_first t rfl corr
  have first := first_size t rfl cut hp hq hm
  omega

end Burnside253.Paths.WindowTurn
