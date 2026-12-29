-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ShiftFork
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G : Wd m} {I : Span}

/-- Local obstruction left by the 195-period estimates. -/
def NearPay (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {F H R a S X Y U b B L' d₁ d₂ d₃ e₁ e₂ e₃ R' P V Q : Wd m},
    Ready T (withRoots T) F H R a S →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 F R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R' →
    L'++d₃=X++P → e₃++R'=Q++Y →
    ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc X (P++V++Q) Y →
    H++B++U <+: (List.replicate n a).flatten →
    113*a.length < H.length+B.length+U.length →
    Selection.Root T k b → a.length < b.length → FracPower b U →
    RecoverArm T (F++H++R) (F++(H++B)) U b → H.length ≤ 95*a.length →
    8*a.length < U.length → U.length < 11*a.length → B.length < 10*a.length →
    e₁=Q++invRev B →
    let g := (P++V++Q).length
    (H.length ≤ g ∧ (10*a.length < U.length ∨ d₂.length+a.length < P.length)) → False

def ReadAt (T : TowerFull m n 10 0 (k : ℕ∞)) (A : Wd m) (p i s w : ℕ) : Prop :=
  ∀ {F H R a S : Wd m}, Ready T (withRoots T) F H R a S → F++H++R=A →
    F.length=i → a.length=p → i+s ≤ F.length+H.length →
    ∃ (C W b : Wd m), C++W <+: (List.replicate n a).flatten ∧ 113*p < C.length+W.length ∧ w ≤ C.length+W.length+10*p ∧
      Selection.Root T k b ∧ p < b.length ∧ FracPower b W ∧ LongArm T (F++H++R) (F++C) W b ∧ C.length ≤ s+10*p

def Margin (n p w : ℕ) : Prop := ∀ k : ℕ, 2*k+65 ≤ n → w+k*p ≤ n*p

private theorem credit_bounds {h g d P Q u B D s w e : ℕ}
    (pos : 0<e) (lb : 195*p ≤ n*p) (lb201 : 195 ≤ n)
    (eq : h+g+u+d=n*p+P+Q) (yb : Q+B=u+D) (dich : B=0 ∨ D=0)
    (base : d < 10*p) (ox : P < d+2*p) (oy : Q < u+2*p) (tighten : s+28*p<w → h ≤ 95*p → 81*p < g → g < h)
    (reach : s ≤ h) (cap : w ≤ s+31*p)
    (ex : w+72*p=n*p+e)
    (price : (if p<q then h else s) ≤ g+12*p)
    (joint : s+22*p<w → ∀ j, j*p+11*p ≤ w →
      h+j*p < g+s+31*p ∨ (87*p < g ∧ h+j*p < s+119*p))
    (guard : s+22*p<w → p<q ∧ w < h+B+21*p) :
    Margin n p w ∧ g < (if p<q then h else s) ∧ d+e+2 ≤ P+11*p := by
  constructor
  · intro k hk
    have v := Nat.mul_le_mul_right p hk
    have eqk : (2*k+65)*p = 2*(k*p)+65*p := by ring
    rw [eqk] at v
    by_contra! low
    by_cases big : s+22*p<w
    · obtain ⟨lt,less⟩ := guard big
      rw [ite_eq_left lt] at price
      have c := joint big (n-k-11)
      rw [Nat.sub_mul,Nat.sub_mul] at c
      have jc := c (by omega)
      rcases dich with h|h <;> omega
    split at price <;> omega
  by_cases big : s+22*p<w
  · obtain ⟨lt,less⟩ := guard big
    rw [ite_eq_left lt] at price ⊢
    have low := joint big 112 (by omega)
    have jc : w < 124*p ∨ h+113*p < g+s+31*p ∨ (87*p < g ∧ h+113*p < s+119*p) := by
      by_cases wide : w < 124*p
      · exact .inl wide
      exact .inr (joint big 113 (by omega))
    by_cases gt : s+28*p<w
    · by_cases thin : h ≤ 95*p
      · have firm := tighten gt thin (by omega)
        rcases dich with h|h <;> omega
      rcases dich with h|h <;> omega
    rcases dich with h|h <;> omega
  by_cases lt : p < q
  · rw [ite_eq_left lt] at price ⊢;omega
  rw [ite_eq_right lt] at price ⊢;omega

set_option maxHeartbeats 1800000 in
theorem credit_side [Splice6 T] (mix : Mix T) {I' : Span} {s e w : ℕ} (lb : 195 ≤ n)
    (h : Square.Side T (withRoots T) p A Y I I')
    (last : L.length ≤ I.stop) (small : 2*I.width ≤ (n+28)*p)
    (eqS : L.length = I.start+s) (cap : w ≤ s+31*p)
    (ex : w+72*p=n*p+e) (pos : 0<e)
    (approx : (if p<q then I.width else s) ≤ I'.width+12*p ∧
      ((if p<q then I.width else s) ≤ I'.width ∨ PriorSmall (nextRoots T hn) A p I.start))
    (nearPay : NearPay T) (cover : s+28*p<w → ReadAt T A p I.start s w)
    (joint : s+22*p<w → ∀ j, j*p+11*p ≤ w → I.width+j*p < I'.width+s+31*p ∨
      (87*p < I'.width ∧ I.width+j*p < s+119*p))
    (guard : s+22*p<w → p<q ∧ ¬RecoveredZero T A L I.start p (2*(w-s-21*p))) :
    Margin n p w ∧ PriorSmall (nextRoots T hn) A p I.start ∧
      FirstCredit T (withRoots T) A p I.start (e+2) := by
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
  rw [lf] at last eqS guard cover ⊢
  rw [hu] at last small approx joint
  rw [hg] at joint
  rw [hg,lf] at approx
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate,Nat.add_mul]
    at small len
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

  have prefB : H++invRev B++invRev (W++Y) <+: (List.replicate n a).flatten := by
      refine ⟨invRev d₂,?_⟩
      rw [← hB] at eq
      simpa only [FreeGroup.invRev_append,List.append_assoc] using eq
  have canV : L'++d₃++invRev (invRev (W++Y))++(D++V) ∈ T.Can k := by
      rw [FreeGroup.invRev_invRev]
      have hh := cut.hres
      change (setData T (withRoots T)).can k _ = _ at hh
      rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc _ e₃,hq,← hD] at hh
      have hh' := T.toTower.can_mem k le_rfl (F++invRev S++R)
      rw [hh] at hh'
      simpa only [List.append_assoc] using hh'
  have eqB : oldClass T (invRev B) * oldClass T (D++V) = oldClass T R := by
      have et := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
      have j : oldClass T (invRev e₁) * oldClass T (e₃++R') = oldClass T R := by
        unfold oldClass
        rw [cut.hR,Tower.cls_invRev,Tower.cls_append,Tower.cls_append,← et]
        group
      rw [hq,← hD,List.append_assoc,← hB,FreeGroup.invRev_append] at j
      unfold oldClass at *
      rw [Tower.cls_append,Tower.cls_invRev _ _ Y,Tower.cls_append, mul_assoc,inv_mul_cancel_left] at j
      exact j
  have tight : s+22*a.length<w → a.length<q ∧ w < H.length+B.length+21*a.length := by
    intro big
    obtain ⟨lt,fail⟩ := guard big
    refine ⟨lt,?_⟩
    by_contra! low
    apply fail
    refine ⟨F,H,R,invRev B,invRev (W++Y),L'++d₃,D++V,a,rfl,le_rfl,?_,?_,?_,t.root,rfl,?_,?_,?_,?_⟩
    · rwa [List.length_append]
    · rw [List.length_append,FreeGroup.invRev_length];omega
    · rw [FreeGroup.invRev_length,List.length_append];omega
    · exact prefB
    · exact canV
    · exact eqB
    · rw [FreeGroup.invRev_invRev]
      refine ⟨[],⟨_,List.nil_append _⟩,rfl,?_⟩
      rw [List.append_nil]
      apply Sec72.fracPower_infix fr
      exact ⟨P,D,by simp only [List.append_assoc,hD]⟩

  have tighten : s+28*a.length<w → H.length ≤ 95*a.length → 81*a.length < (P++W++Q).length →
      (P++W++Q).length < H.length := by
    intro gt thin lower
    obtain ⟨C,W',b',sub,large,limit,rb',lt,fr',recover,bc⟩ := cover gt t rfl rfl rfl (by omega)
    have bsize : (invRev B).length < 10*a.length := by rw [FreeGroup.invRev_length]; omega
    obtain ⟨U,eu,lo,up,fu,re⟩ := recover.locate t.pos t.root rb' lt sub fr' large (by omega)
      thin bsize prefB (by rw [FreeGroup.invRev_length,List.length_append];omega) canV eqB
    have su := congrArg List.length eu
    simp only [List.length_append,FreeGroup.invRev_length] at su
    have found : H++invRev B++U <+: (List.replicate n a).flatten := eu.symm ▸ sub
    have de : D=[] := by
      have len := congrArg List.length hB
      rw [List.length_append] at len
      apply List.eq_nil_of_length_eq_zero
      rcases dich with h|h <;> omega
    have eb : e₁ = Q++invRev (invRev B) := by rw [FreeGroup.invRev_invRev,←hD,de,List.append_nil,hB]
    have no := nearPay t cut hp hq hm found (by rw [FreeGroup.invRev_length];omega)
      rb' lt fu re thin lo up bsize eb
    have ed : D.length=0 := by rw [de];rfl
    have elen := congrArg List.length eb
    simp only [List.length_append,FreeGroup.invRev_length] at elen no lower ⊢
    by_contra bad
    apply no
    omega
  obtain ⟨bound,high,credit⟩ := credit_bounds (h:=H.length) (p:=a.length)
    (g:=(P++W++Q).length) (d:=d₂.length) (P:=P.length) (Q:=Q.length)
    (u:=e₁.length) (B:=B.length) (D:=D.length) pos ample lb
    (by simp only [List.length_append];omega) (by omega) dich sd ox oy tighten
    (by omega) cap ex approx.1 joint tight
  refine ⟨bound,approx.2.resolve_left high.not_ge,?_⟩
  apply credit_of_first t rfl corr
  have first := first_size t rfl cut hp hq hm
  omega

end Burnside253.Paths.WindowTurn
