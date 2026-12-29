-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastTail
import Burnside253.FastHalf
import Burnside253.FastLong
import Burnside253.FastArm
import Burnside253.FastPrepare

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a U V : Wd m} {I : Span}

theorem retain31 {F : Roots (Fin m × Bool)} (bar : Bar F X q I) (st : I.start = P.length)
    (pre : P++Z <+: X) (keep : P++Z <+: A) (wide : 31*q ≤ Z.length)
    (last : P.length+Z.length ≤ I.stop) :
    ∃ J, Bar F A q J ∧ 31*q ≤ J.width ∧ J.start = P.length := by
  have same : SamePrefix X A (P++Z).length := by
    obtain ⟨D,e⟩ := pre
    obtain ⟨E,h⟩ := keep
    intro i hi
    rw [← e,← h,List.getElem?_append_left hi,List.getElem?_append_left hi]
  have can := keep.length_le
  obtain ⟨_,x,cx,px,r⟩ := bar
  rw [st] at r
  have rd := (r.restrict (a:=P.length) (b:=P.length+Z.length) le_rfl (by omega)
    last).copy same (by simp) can
  obtain ⟨e,le,z⟩ := extend_right rd (by
    intro t a
    rw [←same t (by rw [List.length_append];omega)]
    exact r.left t a)
  refine ⟨⟨P.length,e-P.length⟩,Bar.of_long ?_ cx px ?_,?_,rfl⟩
  · change 11*q ≤ e-P.length;omega
  · change Run A x P.length (P.length + (e-P.length))
    rw [Nat.add_sub_of_le (by omega)]
    exact z
  · change 31*q ≤ e-P.length;omega

theorem renew211_double [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (odd : n%2=1) {L₀ R₀ : Wd m} {C H S : Wd m} (lb : 195 ≤ n)
    (pl : P <+: L₀) (lp : P.length < L₀.length) (qr : Q <:+ R₀) (lq : Q.length < R₀.length)
    (ahead : Ahead209 T L₀ P U a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (le : P = L++Z) (re : Q = J++R)
    (fz : Fits (nextRoots T hn).set 20 Z) (fj : Fits (nextRoots T hn).set 20 J)
    (d : Fits (nextRoots T hn).set 20 D) (w : Fits (nextRoots T hn).set 22 W)
    (f : Fits (nextRoots T hn).set 20 E)
    (fc : C.length ≤ 10*a.length)
    (cl : oldClass T Z * oldClass T C = oldClass T D)
    (compl : U++invRev (C++W++H) = (List.replicate n a).flatten)
    (ex : L++D++W++H++invRev U++S ∈ T.Can k)
    (guard : OneGuard (nextRoots T hn) (L++D) W a.length ∧
      OneGuard (nextRoots T hn) (invRev R++invRev E) (invRev W) a.length)
    (word : ∃ b ∈ (nextRoots T hn).set, b.length = a.length ∧ FracPower b W)
    (eq : V = L++D++W++E++R) :
    Half211 T L₀ R₀ V := by
  obtain ⟨A,x,ha,same,xa,xu,bx⟩ := ahead
  obtain ⟨z,cz,pz,run⟩ := run_of_maxOcc (nextRoots_ctx T (withRoots T) hn rfl) occ
    ((at_root (D:=withRoots T) rfl hn).mpr rt) (show FracPower a U from ⟨i,pre.isInfix⟩)
  have bar : Bar (nextRoots T hn) (P++U++Q) a.length ⟨P.length,U.length⟩ :=
    Bar.of_long (by change 11*a.length ≤ U.length;have := xu.length_le;omega) cz pz run
  have bl (Y : Wd m) (eqA : P++x++Y=A) : BridgeWithPrefix T a.length L Z (x++Y) D W := by
    have old := (TailChart.fixed_strip (by omega) ha).1
    rw [← eqA,List.append_assoc] at old
    exact bridge_left213 hn rt old cl (List.prefix_append _ _) xu bx compl ex

  have front : P++x <+: P++U++Q := by
    obtain ⟨R,rfl⟩ := xu
    exact ⟨R++Q,by simp [List.append_assoc]⟩
  obtain ⟨I,held,wide,st⟩ := retain27 bar rfl front xa bx
    (by exact Nat.add_le_add_left xu.length_le _)
  obtain ⟨Y,hY⟩ := xa
  have full : Echo T A (L++(D++W)) P.length := by
    have len : W.length ≤ 11*a.length := by
      obtain ⟨b,hb,pb,fb⟩ := word
      have := w b hb W (List.infix_refl _) fb
      omega
    have ax := S44b.prefix_pow_comparable (S41.pow_prefix_pow a hn)
      (xu.trans pre) (by rw [S41.pow_one];omega)
    rw [S41.pow_one] at ax
    have pow : invRev (List.replicate n a).flatten = C++(W++H++invRev U) := by
      rw [←compl,FreeGroup.invRev_append,FreeGroup.invRev_invRev];simp only [List.append_assoc]
    rw [← List.append_assoc L]
    intro q F K K' side start
    exact echo_full_power (Y:=S) lb ha hY.symm le rt ax cl pow
      (by simpa only [List.append_assoc] using ex) fc held st
      ((List.prefix_append W H).trans (List.prefix_append _ _)) len side start
  have ec : Echo T A L P.length := by
    intro q F K K' side start
    exact (List.prefix_append _ _).trans (full side start)
  have real := bl Y hY
  rw [le,List.length_append] at st ec
  rw [le,List.append_assoc] at hY
  have left : CreditFit T (L++D++W++E) := left_credit ForkActive.get mix (by omega) ha hY.symm fz held wide st d w f (by decide)
    ⟨rfl,real⟩ ec guard.1 word
  have l : L <+: P := ⟨_,le.symm⟩
  have r : R <:+ Q := ⟨_,re.symm⟩
  refine ⟨L,D++W++E,R,by simp only [eq,List.append_assoc],l.trans pl,
    lt_of_le_of_lt l.length_le lp,r.trans qr,lt_of_le_of_lt r.length_le lq,?_,?_,?_,?_⟩
  · intro b F M H root dense he fm occ long
    rw [←List.append_assoc L,←List.append_assoc L] at he
    exact sparse hn root dense he fm occ long d f word w guard
  · apply front209 mix lb ha hY.symm fz held wide st same
    · rw [←nextRoots_eq T (withRoots T) hn rfl]
      exact d.append w
    · rw [←nextRoots_eq T (withRoots T) hn rfl]
      exact f
    rw [←List.length_append,←le] at st
    rw [st];exact full
  · rw [←nextRoots_eq T (withRoots T) hn rfl]
    exact (d.append w).append f
  · rw [←List.append_assoc L,←List.append_assoc L]
    exact left

theorem Ends211.anchors [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (lb : 195 ≤ n) (h : Ends211 T P U Q a) :
    Anchor T a P U Q ∧ Anchor T (invRev a) (invRev Q) (invRev U) (invRev P) := by
  obtain ⟨A,B,x,y,ha,hb,xa,yb,xu,yu,bx,by'⟩ := h
  have ht := fixed_rev227 (by omega) hb
  have p : invRev Q++invRev y <+: invRev B := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yb
  have q := prefix_invRev_of_suffix yu
  rw [←FreeGroup.invRev_length (L₁:=a),←FreeGroup.invRev_length (L₁:=y)] at by'
  exact ⟨.inl ⟨A,x,ha,xa,xu,by omega⟩,.inl ⟨_,_,ht,p,q,by omega⟩⟩
end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a P U Q V X Y L G R S : Wd m}





theorem forms_one [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] (mix : Mix T) (odd : n%2=1) {L₀ R₀ y : Wd m} (lb : 195 ≤ n)
    (ahead : Ahead209 T L₀ P U a) (pl0 : P <+: L₀) (lt0 : P.length < L₀.length)
    (ys : y++Q <:+ R₀) (yu : y <:+ U) (big : 24*a.length ≤ y.length) (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right₀ : Fits (roots (withRoots T) n) (n+27) R₀)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Flexible T (by omega) (T.can k (P++V++Q)) ∨ Half211 T L₀ R₀ (T.can k (P++V++Q)) := by
  have qr := (List.suffix_append y Q).trans ys
  have right := right₀.infix qr.isInfix
  have pos : 1 ≤ n := by omega
  have hn : 150 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have h3 := selected_ih3 T (withRoots T) pos sel
  have ha := (at_root sel pos).mpr rt
  have old : P++U++Q ∈ (setData T (withRoots T)).Can k := by
    rw [setData_Can_of_le T (withRoots T) le_rfl];exact can
  have large : 10*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length hn;omega
  have cuts := (setData T (withRoots T)).cuts_exposed209 (i:=k) (by simp) h3
    ((setData T (withRoots T)).toTower.sideFree_zero k h3) (by omega) ha old
    (fun L c h f => by
      have := (occ.2 [c] [] L Q h (by simp) ⟨a,ha,by simpa using f⟩).1
      contradiction)
    (fun R c h f => by
      have := (occ.2 [] [c] P R (by simp) h ⟨a,ha,by simpa using f⟩).2
      contradiction) pre large hv
  rcases cuts with ⟨L,D₁,D₂,D₃,W,E₁,E₂,E₃,R,compl,⟨F,exp⟩,h⟩|⟨L,D₁,H,E₃,Z,h,_,_,_,_,base,subH⟩|⟨L,E₃,Z,h⟩
  · have cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q V L D₁ D₂ D₃ W E₁ E₂ E₃ R :=
      ⟨h.hL,h.hR,h.hv,h.hres,h.hne,h.triD,h.triE⟩
    have sub : W <:+: V := ⟨D₂,E₁,h.hv.symm⟩
    have short : Fits (roots (withRoots T) n) 22 W ∨ Flexible T (by omega) (T.can k (P++V++Q)) := by
      rcases hv with eq|eq
      · let S := invRev V
        have e : V = invRev S := FreeGroup.invRev_invRev.symm
        rcases le_total (11*a.length) W.length with len|len
        · right
          rw [e] at cut ⊢
          obtain ⟨la,ra⟩ := ends.anchors lb
          exact strong_survive mix lb rt can occ long left right la ra eq cut len
        left
        have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        rw [← nextRoots_eq T (withRoots T) pos sel]
        apply fragment_fit (by decide) (show invRev a ∈ (nextRoots T pos).set from rt.inverse le_rfl)
          (show FracPower (invRev a) W from ⟨n,sub.trans pref.isInfix⟩)
        rw [FreeGroup.invRev_length];omega
      · exact .inl ((remainder pos sel rt pre small eq).infix sub)
    rcases short with short|done
    swap
    · exact .inl done
    have d := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res

    have front := side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩
    have back := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
    rw [← nextRoots_eq T (withRoots T) pos sel] at front back d e short
    have mid : ∃ b ∈ (nextRoots T pos).set, b.length = a.length ∧ FracPower b W := by
      rcases hv with hv|hv
      · have pref : V <+: (List.replicate n (invRev a)).flatten :=
          ⟨invRev U,by rw [← S41.invRev_pow,← hv,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
        exact ⟨invRev a,rt.inverse le_rfl,FreeGroup.invRev_length,n,sub.trans pref.isInfix⟩
      · have u : V <:+ U := ⟨_,hv.symm⟩
        exact ⟨a,rt,rfl,i,(sub.trans u.isInfix).trans pre.isInfix⟩
    right
    let S := invRev V
    have e' : V = invRev S := FreeGroup.invRev_invRev.symm
    have cut' := cut
    rw [e'] at cut'
    have guard := guard_one pos rt can occ compl large cut'
    have trL := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
    have side := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inl rfl)⟩
    have pref : V <+: (List.replicate n (invRev a)).flatten :=
      ⟨invRev U,by rw [← S41.invRev_pow,← compl,FreeGroup.invRev_append,FreeGroup.invRev_invRev]⟩
    have fd : FracPower (invRev a) D₂ :=
      ⟨n,((show D₂ <+: V from ⟨W++E₁,by rw [←List.append_assoc,←cut.hv]⟩).trans pref).isInfix⟩
    rw [←nextRoots_eq T (withRoots T) pos sel] at side
    have sm := side (invRev a) (rt.inverse le_rfl) _ (List.infix_refl _) fd
    rw [FreeGroup.invRev_length] at sm
    rw [cut.hv] at compl
    rw [setData_Can_of_le T (withRoots T) le_rfl] at exp
    have lt : Q.length < R₀.length := by
      have := ys.length_le
      rw [List.length_append] at this
      have := rt.prim.length_pos
      omega
    exact renew211_double mix odd lb pl0 lt0 qr lt ahead occ rt pre cut.hL cut.hR front back d short e
      (by omega) trL compl exp guard mid (by rw [res])
  · obtain ⟨D₂,D₃,t,td,eq⟩ := h.triD
    obtain ⟨E₁,E₂,te⟩ := h.triE
    have d := side_fit pos sel ⟨_,_,_,td,.inr (.inr rfl)⟩
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have s := d.infix (show H <:+: D₃ from ⟨[],t,by simp [eq]⟩)
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl,List.append_assoc L H E₃] at res
    obtain ⟨guard,u⟩ := tail_prefix209 mix lb ahead rt occ pre base left subH s e
    exact .inr (renew_tail209 lb pl0 lt0 ys yu big rt can occ pre large hv small res h.tail
      ⟨_,h.hL.symm⟩ ⟨H,E₃,rfl,s,e⟩ left guard u)
  · obtain ⟨E₁,E₂,te⟩ := h.triE
    have e := side_fit pos sel ⟨_,_,_,te,.inr (.inr rfl)⟩
    have res := h.hres
    change (setData T (withRoots T)).can k _ = _ at res
    rw [setData_can_of_le T (withRoots T) le_rfl] at res
    exact .inr (renew_tail209 lb pl0 lt0 ys yu big rt can occ pre large hv small res h.tail
      h.hL ⟨[],_,by simp,e.infix (List.nil_prefix.isInfix),e⟩ left (front_short209 e) (credit_of_fits (by omega) (((left.infix h.hL.isInfix).append e).mono (by omega))))

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a A B P U Q V X Y L E R : Wd m}

theorem ends229 (hn : 195 ≤ n)
    (ha : A ∈ Decided.fixedWords T) (hb : B ∈ Decided.fixedWords T)
    (la : L <+: A) (rb : R <:+ B)
    (fl : Fits (roots (withRoots T) n) (n+27) L)
    (fe : Fits (roots (withRoots T) n) 62 E)
    (fr : Fits (roots (withRoots T) n) (n+27) R)
    (e : L++E++R = P++U++Q) (pl : P <+: L) (qr : Q <:+ R)
    (rt : Selection.Root T k a) (pre : U <+: (List.replicate i a).flatten)
    (partL : L.length-P.length+E.length+65*a.length ≤ n*a.length)
    (partR : E.length+(R.length-Q.length)+65*a.length ≤ n*a.length)
    (room : n*a.length+2 < U.length+31*a.length) :
    Ends211 T P U Q a ∧ ∃ x y : Wd m, P++x <+: L ∧ x <+: U ∧ 24*a.length ≤ x.length ∧
      y++Q <:+ R ∧ y <:+ U ∧ 24*a.length ≤ y.length := by
  obtain ⟨x,rfl⟩ := pl
  obtain ⟨y,rfl⟩ := qr
  have eq : x++E++y = U := by
    apply List.append_cancel_right (bs:=Q)
    apply List.append_cancel_left (as:=P)
    simpa only [List.append_assoc] using e
  have fu : FracPower a (x++E++y) := eq.symm ▸ (show FracPower a U from ⟨i,pre.isInfix⟩)
  have root : a ∈ roots (withRoots T) n := by
    rw [← nextRoots_eq T (withRoots T) (by omega) rfl];exact rt
  have l := fl a root x List.infix_append_right
    (Sec72.fracPower_infix fu (List.infix_append_left.trans List.infix_append_left))
  have m := fe a root E (List.infix_refl _)
    (Sec72.fracPower_infix fu (List.infix_append_right.trans List.infix_append_left))
  have r := fr a root y List.infix_append_left (Sec72.fracPower_infix fu List.infix_append_right)
  rw [← eq,List.length_append,List.length_append] at room
  rw [List.length_append] at partL partR
  rw [Nat.add_mul] at l r
  have := Nat.mul_le_mul_right a.length hn
  refine ⟨⟨A,B,x,y,ha,hb,la,rb,?_,?_,by omega,by omega⟩,x,y,List.prefix_refl _,?_,by omega,List.suffix_refl _,?_,by omega⟩
  · rw [← eq];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [← eq];exact List.suffix_append _ _
  · rw [← eq];exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  · rw [← eq];exact List.suffix_append _ _

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

theorem forms_both [Burnside253.Paths.Hub.Stable T] [ForkActive T] [Splice6 T] {x y : Wd m} (mix : Mix T) (odd : n%2=1) (lb : 195 ≤ n)
    (fixedL : ∃ A, A ∈ Decided.fixedWords T ∧ L <+: A)
    (fixedR : ∃ B, B ∈ Decided.fixedWords T ∧ R <:+ B)
    (px : P++x <+: L) (xu : x <+: U) (bx : 24*a.length ≤ x.length)
    (ys : y++Q <:+ R) (yu : y <:+ U) (by' : 24*a.length ≤ y.length)
    (ends : Ends211 T P U Q a)
    (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) L) (right : Fits (roots (withRoots T) n) (n+27) R)
    (room : n*a.length+2 < U.length+31*a.length)
    (small : U.length ≤ n*a.length + 11*a.length)
    (hv : TurnCompl n a U V) :
    Flexible T (by omega) (T.can k (P++V++Q)) ∨ Renew211 T L R (T.can k (P++V++Q)) := by
  have hn : 1 ≤ n := by omega
  have pl : P <+: L := (List.prefix_append _ _).trans px
  have qr : Q <:+ R := (List.suffix_append _ _).trans ys
  have pos := rt.prim.length_pos
  have lp : P.length < L.length := by have t:=px.length_le;rw [List.length_append] at t;omega
  obtain ⟨A,ha,la⟩ := fixedL
  obtain ⟨B,hb,rb⟩ := fixedR
  have ahead : Ahead209 T L P U a := ⟨A,x,ha,la,px.trans la,xu,bx⟩
  rcases forms_one mix odd lb ahead pl lp ys yu by' ends rt can occ pre long (left.infix pl.isInfix) right small hv
    with h|half
  · exact .inl h
  obtain ⟨i',b,ends',rt',can',occ',pre',long',_,bs,eq',out⟩ := mirror209 lb ends rt can occ pre long room hv
  have flip {d : ℕ} {X : Wd m} (fit : Fits (roots (withRoots T) n) d X) :
      Fits (roots (withRoots T) n) d (invRev X) := by
    rw [←nextRoots_eq T (withRoots T) hn rfl] at fit ⊢
    exact next_inv_fit T hn fit
  have r : invRev Q <+: invRev R := prefix_invRev_of_suffix qr
  have lq : (invRev Q).length < (invRev R).length := by
    have t := ys.length_le;rw [List.length_append] at t
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  have z : (invRev x)++invRev P <:+ invRev L := by
    simpa only [FreeGroup.invRev_append] using S71d.invRev_suffix_of_prefix px
  have back : Ahead209 T (invRev R) (invRev Q) (invRev U) b := by
    refine ⟨_,_,fixed_rev227 (by omega) hb,prefix_invRev_of_suffix rb,?_,
      prefix_invRev_of_suffix yu,by rw [bs,FreeGroup.invRev_length];exact by'⟩
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix (ys.trans rb)
  have f := forms_one mix odd lb back r lq z (S71d.invRev_suffix_of_prefix xu)
    (by rw [FreeGroup.invRev_length,bs];exact bx) ends' rt' can' occ' pre' long'
    (flip (right.infix qr.isInfix)) (flip left) (by rw [FreeGroup.invRev_length,bs];exact small) (V:=invRev V) eq'
  rw [out] at f
  rcases f with done|other
  · left
    simpa only [FreeGroup.invRev_invRev] using done.inv
  exact .inr (half.combine lb other (right.mono (by omega)))

end Burnside253.Paths.WindowTurn
