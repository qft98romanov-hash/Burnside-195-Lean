-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatShield

/-! Extending U on the prescribed phase and protecting the next cut. -/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

namespace Frame
variable (w : Frame T D b H U Z k d)
include w

theorem chosen (p : Protected (current T D) b H U Z P budget)
    (can : P++U++(Z++H++F) ∈ T.Can i) :
    ∃ L X Y Q a S,
      score (current T D) L ≤ budget ∧ P = L++X ∧ Z++H++F = Y++Q ∧
      Ready T D L (X++U++Y) Q a S ∧ a.length = b.length ∧
      U++Y++S++X = prod b n ∧ Y.length < Z.length ∧ 0 < X.length := by
  obtain ⟨sh,L,J,eq,jh,positive,sc⟩ := p
  have read : FracPower b (J++U) := by
    obtain ⟨B,e⟩ := jh
    exact ⟨k,B,[],by rw [List.append_nil,←List.append_assoc,e]; exact w.whole⟩
  let C := (Vw T D).ctxS (i+1) 10
  have base : C.IsFrac (J++U) := ⟨b,w.member,read⟩
  obtain ⟨L',X',Y,Q,e,g,occ⟩ := extend_occ C L (J++U) (Z++H++F) base
  let X := X'++J
  have lx : P=L'++X := by rw [eq,e,List.append_assoc]
  have u : score (current T D) L' ≤ budget :=
    (mono _ (show L' <+: L from ⟨X',e.symm⟩).isInfix).trans sc
  have hm : C.MaxOcc L' (X++U++Y) Q := by
    unfold X; rw [List.append_assoc X' J]; exact occ
  obtain ⟨c,hc,fr⟩ := hm.1
  have cr := (at_root w.sel w.one).mp hc
  have pu : U <+: prod b n := by
    have := w.sum
    rw [w.body]; exact S41.pow_prefix_pow b (by omega)
  obtain ⟨S0,pre⟩ := pu
  obtain ⟨_,_,_,read',_⟩ := align w.one w.root cr
    (show []++U++S0=prod b n by simpa using pre) w.u_long fr
  have room := w.room sh (show X <:+ P from ⟨L',lx.symm⟩) (show Y <+: Z++H++F from ⟨Q,g.symm⟩) read'
  obtain ⟨j,N,hj⟩ := S44b.frac_prefix_rot w.root.prim.length_pos read'
  let a := b.rotate j
  have aa := w.root.rotate w.one le_rfl j
  have eqb : a.length=b.length := List.length_rotate _ _
  obtain ⟨S,es⟩ : X++U++Y <+: prod a n := S44b.prefix_pow_comparable hj
    (List.prefix_refl _) (by rw [length_flatten_replicate,eqb];omega)
  have eqp : U++Y++S++X=prod (a.rotate X.length) n := by
    rw [prod,←L515.pow_rotate aa.prim.length_pos]; change _=(prod a n).rotate X.length; rw [←es]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have same : b = a.rotate X.length := coincident w.root (aa.rotate w.one le_rfl X.length)
    (show U <+: prod b n from ⟨S0,pre⟩) (by change U <+: prod (a.rotate X.length) n; rw [←eqp];exact ⟨Y++S++X,by simp only [List.append_assoc]⟩)
    w.u_long
  have yr := w.right_room (F:=F) (Y:=Y) (Sec72.fracPower_infix read'
    (show U++Y <:+ X++U++Y from ⟨X,by simp only [List.append_assoc]⟩).isInfix) ⟨Q,g.symm⟩
  refine ⟨L',X,Y,Q,a,S,u,lx,g,⟨?_,aa,hm,es,?_,?_⟩,eqb,?_,yr,by unfold X; rw [List.length_append];omega⟩
  · rw [lx,g] at can
    simpa only [List.append_assoc] using can
  · rw [eqb,List.length_append,List.length_append]
    have := w.u_long
    omega
  · rw [eqb];omega
  · conv => rhs; rw [same]
    exact eqp

theorem free_side (side : ((Vw T D).ctxS (i+1) 10).Side X) :
    Sec72.Free (current T D) 10 X := by
  intro a ha sub
  have r := (selected_axioms w.one w.sel).runs side ha
    (show FracPower a (prod a 10) from ⟨10,List.infix_rfl⟩) sub
  change (prod a 10).length < 10*a.length at r
  rw [length_flatten_replicate] at r
  omega

theorem remaining (eq : Z++H++F = Y++E++Q) (small : Y.length < Z.length)
    (free : Sec72.Free (current T D) 10 E) :
    ∃ R, Q=R++F ∧ R <:+ Z++H ∧ 0 < R.length := by
  have impossible (J : Wd m) (h : Y++E = Z++H++J) : False := by
    have p : (prod b 10) <:+ H := by
      rw [w.front]
      
    have s := p.trans (List.suffix_append Z H)
    have s' : (prod b 10)++J <:+ Y++E := by
      obtain ⟨A,e⟩ := s
      exact ⟨A,by rw [←List.append_assoc,e,h]⟩
    have sub : (prod b 10)++J <:+ E := by
      apply List.suffix_of_suffix_length_le s' (List.suffix_append ..)
      have l := congrArg List.length h
      rw [List.length_append,List.length_append,List.length_append,w.h_size] at l
      rw [List.length_append,length_flatten_replicate]
      omega
    exact (free _ w.member ((List.prefix_append _ _).isInfix.trans sub.isInfix)).elim
  rcases List.append_eq_append_iff.mp eq with ⟨J,h,f⟩|⟨R,h,f⟩
  · exact (impossible J h).elim
  refine ⟨R,f,⟨_,h.symm⟩,?_⟩
  by_contra! bad
  have : R=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst R
  exact impossible [] (by simpa using h.symm)

end Frame
end Burnside253.Repeat
