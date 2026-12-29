-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastProtect
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem readyFast (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : P++x <+: X) (xu : x <+: U) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (pre : U <+: (List.replicate i a).flatten) (wide : 21*a.length ≤ x.length) :
    ∃ b R S, X=P++b++R ∧ x <+: b ∧ Ready T (withRoots T) P b R a S ∧
       2*b.length ≤ (n+44)*a.length := by
  have hn : 1 ≤ n := by omega
  have can := TailChart.fixed_strip (by omega) left
  have fit := can.2
  rw [←nextRoots_eq T (withRoots T) hn rfl] at fit
  have hx := (xu.trans pre)
  have fx : FracPower a x := ⟨_,hx.isInfix⟩
  have size := fit a rt x (List.infix_append_right.trans px.isInfix) fx
  have floor := Nat.mul_le_mul_right a.length lb
  have base : x <+: (List.replicate n a).flatten :=
    S44b.prefix_pow_comparable hx (List.prefix_refl _)
      (by rw [length_flatten_replicate];rw [Nat.add_mul] at size;omega)
  obtain ⟨tail,ht⟩ := base
  obtain ⟨R,hx⟩ := px
  have ha := (at_root (D:=withRoots T) rfl hn).mpr rt
  obtain ⟨H,L,K,B,eh,eb,mx⟩ :=
    extend_occ ((setData T (withRoots T)).toTower.ctxS (k+1) 10) P x R ⟨a,ha,fx⟩
  obtain ⟨c,hc,fr⟩ := mx.1
  obtain ⟨N,l,r,reach,_⟩ := Paths.align hn rt ((at_root (D:=withRoots T) rfl hn).mp hc)
    (L:=[]) (by simpa using ht : []++x++tail=(List.replicate n a).flatten)
    (by omega) fr
  rw [List.append_nil] at l
  obtain ⟨F,eq⟩ := l
  obtain ⟨G,pg⟩ := pre
  have fu : FracPower a (L++U++[]) := by
    refine ⟨N+i,F,G,?_⟩
    rw [flatten_replicate_add,←eq,←pg];simp only [List.append_assoc,List.append_nil]
  have nil := (occ.2 L [] H Q eh (by simp) ⟨a,ha,fu⟩).1
  subst L
  rw [List.append_nil] at eh
  subst H
  rw [List.nil_append] at reach mx
  have word : X=P++(x++K)++B := by rw [←hx,eb];simp only [List.append_assoc]
  have len := fit a rt _ (by rw [word];exact List.infix_append_right.trans List.infix_append_left) reach
  obtain ⟨D,hd⟩ := r
  have pw : x++K <+: (List.replicate (n+N) a).flatten :=
    ⟨D,by rw [flatten_replicate_add,←ht,List.append_assoc,List.append_assoc,hd]⟩
  have lim := len
  rw [Nat.add_mul] at lim
  obtain ⟨S,hs⟩ := S44b.prefix_pow_comparable pw
    (List.prefix_refl (List.replicate n a).flatten) (by rw [length_flatten_replicate];omega)
  exact ⟨_,_,_,word,List.prefix_append _ _,⟨by rw [←word];exact can.1,rt,mx,hs,
    by rw [List.length_append];omega,by omega⟩,len⟩


end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem first_productFast (h : Ready T (withRoots T) L U R b S)
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y)
    (lb : 195 ≤ n) :
    H++d₃++v₀++invRev L ∈ T.Can k := by
  have fp : FracPower (invRev b) v₀ := ⟨n,d₂,[],by rw [List.append_nil,p1.hv₀]⟩
  have rt := h.root.inverse le_rfl
  have len := p1.len
  have p := p1.hD₂
  have floor := Nat.mul_le_mul_right b.length lb
  have long : 10*(invRev b).length ≤ v₀.length := by rw [FreeGroup.invRev_length];omega
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=10) rt.prim.length_pos fp long
  have rb := rt.rotate h.pos le_rfl j
  have left := p1.hZ
  rw [setData_Can_of_le T (withRoots T) le_rfl] at left
  have right := h.back_can
  rw [S41.invRev_pow,←p1.hv₀] at right
  rw [←e] at left right ⊢
  simp only [List.append_assoc] at left right ⊢
  simpa only [List.append_assoc] using T.ih11 k le_rfl _ (H++d₃) (M++invRev Y)
    (invRev R++invRev U++d₂) (M++invRev L) rb.prim rb.red rb.fresh
    (by simpa only [List.append_assoc] using left)
    (by simpa only [List.append_assoc] using right) 10 le_rfl

theorem through_firstFast (h : Ready T (withRoots T) L U R b S)
    (g : Corresponds T (withRoots T) L R S A B C')
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y)
    (lb : 195 ≤ n) (high : 2*U.length ≤ (n+44)*b.length) :
    ∃ J, J <+: v₀ ∧ 22*b.length ≤ J.length ∧
      H++d₃++J <+: A++B ∧ A.length ≤ (H++d₃).length := by
  have pow : invRev (List.replicate n b).flatten = d₂++v₀ := by rw [S41.invRev_pow,p1.hv₀]
  have len := p1.len
  have p := p1.hD₂
  have floor := Nat.mul_le_mul_right b.length lb
  rw [Nat.add_mul] at high
  have cls : cv (H++d₃) = cv (L++(invRev (List.replicate n b).flatten).take d₂.length) := by
    rw [pow,List.take_left];exact type2_cls p1.tri p1.hL
  have can : H++d₃++(invRev (List.replicate n b).flatten).drop d₂.length++invRev L ∈ T.Can k := by
    rw [pow,List.drop_left];exact first_productFast h p1 lb
  obtain ⟨t,more,le,pre,early⟩ := h.extension_more rfl g (by omega) cls can
    (m₀:=d₂.length) (by simp [Transport.part]) le_rfl
  rw [pow,Transport.part,List.drop_left] at pre
  exact ⟨_,List.take_prefix _ _,by rw [List.length_take];omega,pre,by simpa using early⟩

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {b S C' H d₁ d₂ d₃ v₀ Y K J : Wd m} {e : ℕ}

namespace Protect

theorem type3Fast {e₁ e₂ Y' Y₀ : Wd m}
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length)
    (pw : U <+: (List.replicate i b).flatten)
    (p1 : (setData T (withRoots T)).TurnP1 k b L H d₁ d₂ d₃ v₀ Y₀)
    (cut : d₃=Q++e₁++K) (src : U=invRev v₀++invRev K++e₂++Y')
    (red : FreeGroup.reduce ((H++Q++e₁)++(e₂++(Y'++R)))=(H++Q++e₁)++(e₂++(Y'++R)))
    (ne : Y' ≠ []) (word : H++Q <+: Z) (bound : e ≤ (H++Q).length) :
    ReturnAt T L b X Z e := by
  obtain ⟨u,r,s,source,xp,h,high⟩ := readyFast lb left px xu rt occ pw wide
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  obtain ⟨J,fj,long,pre,early⟩ := through_firstFast h g p1 lb high
  have fp : FracPower (invRev b) (invRev (e₂++Y')++(K++J)) := by
    have fr := fracPower_invRev (show FracPower b U from ⟨_,pw.isInfix⟩)
    rw [src] at fr
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] at fr ⊢
    obtain ⟨D,ed⟩ := fj
    exact Sec72.fracPower_infix fr (show _ <+: _ from ⟨D,by simp only [List.append_assoc,ed]⟩).isInfix
  have pre' : H++Q++e₁++K++J <+: A++B := by simpa only [cut,List.append_assoc] using pre
  have old : FreeGroup.reduce (((H++Q++e₁)++(e₂++Y'))++R)=((H++Q++e₁)++(e₂++Y'))++R := by
    simpa only [List.append_assoc] using red
  have first := first_start h g pre' (by omega) fp old
    (by intro eq;exact ne (List.append_eq_nil_iff.mp eq).2)
  rw [List.length_append] at first
  have low : e ≤ A.length := by omega
  have firstPre : H++Q <+: A++B :=
    ((List.prefix_append _ _).trans ((List.prefix_append _ _).trans (List.prefix_append _ _))).trans pre'
  exact ⟨_,_,_,_,_,_,source,(le_trans (by omega) (wide.trans xp.length_le)),high,h,g,take_base word firstPre bound low,low⟩

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem Type3Info.return_atFast {H Y : Wd m} {e : ℕ}
    (info : Type3Info T P U Q a L H Y)
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (px : P++x <+: X)
    (xu : x <+: U) (rt : Selection.Root T k a)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (wide : 21*a.length ≤ x.length)
    (pw : U <+: (List.replicate i a).flatten)
    (ne : Y ≠ []) (word : L++H <+: Z) (bound : e ≤ (L++H).length) :
    ReturnAt T P a X Z e := by
  obtain ⟨_,_,_,_,_,_,_,_,p1,cut,src,red⟩ := info
  exact type3Fast lb left px xu rt occ wide pw p1 cut src red ne word bound

end Protect
end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
variable {c d π j t : ℕ} {Y : Config m} {b S H d₁ d₂ d₃ e₁ e₂ e₃ Q' K : Wd m}

namespace Protect
local notation "cv" => T.toTower.cls k

theorem type2_rightFast [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (right : X ∈ Decided.fixedWords T)
    (yq : y++R <:+ X) (yu : y <:+ U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ y.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2
       L R V E d₁ d₂ d₃ H e₁ e₂ e₃ Q')
    (word : Z=E++d₃++H++e₃++Q')
    (pre : K <:+ E++d₃) (reach : invRev K <+: invRev d₂++U)
    (short : H.length+K.length ≤ 22*b.length)
    (sl : GridSlice (invRev Z) Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : Q'.length+e₃.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ Q'.length+e₃.length+H.length+K.length) :
    ReturnAt T (invRev R) ((invRev b).rotate V.length) (invRev X) (invRev Z)
      (π+((mark.sheet F.length).hi j-c)) := by
  let b' := (invRev b).rotate V.length
  have hit : Selection.Root T k b' := (rt.inverse le_rfl).rotate one le_rfl _
  have per : b'.length=b.length := by simp [b']
  have rev : invRev U++V=(List.replicate n b').flatten := by
    rw [show b'=(invRev b).rotate V.length by rfl,
       ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←hv,
       FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.rotate_append_length_eq]
  have back : invRev (List.replicate n b').flatten=invRev e₁++invRev H++(invRev d₂++U) := by
    rw [←rev,cut.hv]
    simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  have old : invRev Z ∈ T.Can k := by
    apply T.invRev_mem_can le_rfl
    have t := cut.hres
    change (setData T (withRoots T)).can k _ = _ at t
    rw [setData_can_of_le T (withRoots T) le_rfl] at t
    rw [word,←t]
    exact T.toTower.can_mem _ le_rfl _
  have px : invRev R++invRev y <+: invRev X := by
    simpa only [FreeGroup.invRev_append] using prefix_invRev_of_suffix yq
  obtain ⟨u,r,s,src,xp,h,high⟩ := readyFast lb (fixed_rev227 (by omega) right) px
    (prefix_invRev_of_suffix yu) hit (reverse_occ one rfl occ) (i:=n) ⟨_,rev⟩
    (by rw [FreeGroup.invRev_length,per];exact wide)
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  have tri := (setData T (withRoots T)).toTower.tri_invRev (i:=k) (by simp) cut.triE
  have cls := type2_cls tri
    (show invRev R=invRev Q'++invRev e₂ by rw [cut.hR,FreeGroup.invRev_append])
  have pow : invRev e₁++(invRev H++invRev K) <+: invRev (List.replicate n b').flatten := by
    obtain ⟨R₀,pp⟩ := reach
    exact ⟨R₀,by rw [back,←pp];simp only [List.append_assoc]⟩
  have seen : (invRev Q'++invRev e₃)++(invRev H++invRev K) <+: invRev Z := by
    obtain ⟨A,eq⟩ := pre
    exact ⟨invRev A,by rw [word,←eq];simp only [FreeGroup.invRev_append,List.append_assoc]⟩
  have compl : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).IsCompl b U V :=
    ⟨invRev V,hv,by change V = winv TowerGlue.linv (invRev V);rw [TowerGlue.winv_linv,FreeGroup.invRev_invRev]⟩
  have len : e₁.length < 10*b.length :=
    ((selected_axioms one (D:=withRoots T) rfl).cost_sides ((at_root rfl one).mpr rt) compl cut).2.1
  have price := Nat.mul_le_mul_right b.length lb
  refine ⟨_,_,_,_,_,_,src,?_,high,h,g,
    residual (j:=j) h g old seen cls pow ?_ sl mark hw eq hi lo fin good ?_ ?_⟩
  · have := xp.length_le;rw [FreeGroup.invRev_length] at this; rw [per];omega
  · rw [Nat.add_mul,per] at high
    simp only [List.length_append,FreeGroup.invRev_length,per];omega
  · simpa only [List.length_append,FreeGroup.invRev_length] using start
  · simp only [List.length_append,FreeGroup.invRev_length];omega


theorem first_or_fillFast {v₀ Y₀ : Wd m} {e : ℕ}
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (p1 : (setData T (withRoots T)).TurnP1 k b L E d₁ d₂ d₃ v₀ Y₀)
    (base : E++d₃ <+: Z) (suf : K <:+ d₃) (le : e+K.length ≤ (E++d₃).length) :
    ReturnAt T L b X Z e ∨ (invRev K <+: invRev d₂++U ∧ K.length < 10*b.length) := by
  obtain ⟨u,r,s,source,xp,h,high⟩ := readyFast lb left px xu rt occ (i:=n) ⟨_,hv⟩ wide
  obtain ⟨A,B,C,g⟩ := h.exists_corresponding rfl
  obtain ⟨J,fj,long,seen,_⟩ := through_firstFast h g p1 lb high
  by_cases early : e ≤ A.length
  · exact .inl ⟨_,_,_,_,_,_,source,(le_trans (by omega) (wide.trans xp.length_le)),high,h,g,
      take_base base ((List.prefix_append _ _).trans seen) (by omega) early,early⟩
  right
  have fr : FracPower (invRev b) (K++J) := by
    obtain ⟨F,eq⟩ := suf
    obtain ⟨tail,te⟩ := seen
    rw [←eq,←List.append_assoc,List.append_assoc (E++F)] at te
    have ap : A <+: E++F := List.prefix_of_prefix_length_le (List.prefix_append _ B)
      (show E++F <+: A++B from ⟨(K++J)++tail,by rw [←List.append_assoc];exact te⟩)
      (by rw [←eq,← List.append_assoc,List.length_append] at le;omega)
    obtain ⟨H,hh⟩ := ap
    rw [←hh,List.append_assoc A H,List.append_assoc A (H++_)] at te
    exact Sec72.fracPower_infix (h.cost rfl g).2.2.2
      ⟨H,tail, List.append_cancel_left te⟩
  have tiny : K.length < 10*b.length := by
    have free := soft_side (one:=h.pos) (T:=T) (A:=d₃) ⟨_,_,_,p1.tri,.inr (.inr rfl)⟩
    have := Sec72.Free.bnd (nextRoots T h.pos).rotate
      (show invRev b ∈ (nextRoots T h.pos).set from rt.inverse le_rfl) free _ suf.isInfix
      (Sec72.fracPower_infix fr List.infix_append_left)
    rwa [FreeGroup.invRev_length] at this
  obtain ⟨R',rj⟩ := fj
  have whole : d₂++J++R'=(List.replicate n (invRev b)).flatten := by
    rw [List.append_assoc,rj,p1.hv₀]
  have inv := rt.inverse le_rfl
  obtain ⟨N,reach,_⟩ := Paths.align h.pos inv inv whole
    (by rw [FreeGroup.invRev_length];omega) (P:=K) (Q:=[]) (by simpa using fr)
  have rev := prefix_invRev_of_suffix reach
  rw [FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] at rev
  have up : invRev d₂++U <+: invRev d₂++(List.replicate n b).flatten :=
    ⟨invRev V,by rw [List.append_assoc,hv]⟩
  refine ⟨?_,tiny⟩
  have small : invRev K <+: invRev d₂++(List.replicate n b).flatten := by
    obtain ⟨tail,ee⟩ := rev
    have sub : invRev K <+: invRev d₂++(List.replicate (N+n) b).flatten :=
      ⟨tail++(List.replicate n b).flatten,by rw [←List.append_assoc,ee,flatten_replicate_add,List.append_assoc]⟩
    apply List.prefix_of_prefix_length_le sub
      (show invRev d₂++(List.replicate n b).flatten <+: invRev d₂++(List.replicate (N+n) b).flatten from
      ⟨(List.replicate N b).flatten,by rw [Nat.add_comm N n,flatten_replicate_add,List.append_assoc]⟩)
    rw [List.length_append,length_flatten_replicate,FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right b.length lb;omega
  exact List.prefix_of_prefix_length_le small up
    (by rw [FreeGroup.invRev_length,List.length_append];have := xu.length_le;omega)



theorem type2_fourFast [Burnside253.Paths.Hub.Stable T] {v₀ Y₀ T' : Wd m} {e : ℕ}
    (lb : 195 ≤ n) (left : X ∈ Decided.fixedWords T) (right : T' ∈ Decided.fixedWords T)
    (px : L++x <+: X) (xu : x <+: U) (yq : y++R <:+ T') (yu : y <:+ U)
    (rt : Selection.Root T k b)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc L U R)
    (wide : 21*b.length ≤ x.length) (wide' : 21*b.length ≤ y.length)
    (hv : U++invRev V=(List.replicate n b).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2
       L R V E d₁ d₂ d₃ H e₁ e₂ e₃ Q')
    (p1 : (setData T (withRoots T)).TurnP1 k b L E d₁ d₂ d₃ v₀ Y₀)
    (short : H.length ≤ 12*b.length) (word : Z=E++d₃++H++e₃++Q')
    (sl : GridSlice (invRev Z) Y.w c π d) (mark : CyclicMark T one W a P Q i)
    (hw : Primitive W) (eq : Y.w = F++ten W++G) (hi : d ≤ F.length+10*W.length)
    (lo : c ≤ (mark.sheet F.length).lo j) (fin : (mark.sheet F.length).hi (j+2) ≤ d)
    (good : j+2 < (mark.sheet F.length).size)
    (start : Q'.length+e₃.length ≤ π+((mark.sheet F.length).lo (j+2)-c))
    (stop : π+((mark.sheet F.length).hi (j+2)-c) ≤ Q'.length+e₃.length+H.length+d₃.length)
    (disjoint : e + (π+((mark.sheet F.length).hi (j+2)-c)) ≤ Z.length) :
    ReturnAt T L b X Z e ∨
    ReturnAt T (invRev R) ((invRev b).rotate V.length) (invRev T') (invRev Z)
      (π+((mark.sheet F.length).hi j-c)) := by
  let len := π+((mark.sheet F.length).hi (j+2)-c) - (Q'.length+e₃.length+H.length)
  let K := d₃.drop (d₃.length-len)
  have size : K.length=len := by unfold K len;rw [List.length_drop];omega
  have tail : K <:+ d₃ := List.drop_suffix _ _
  have base : E++d₃ <+: Z := ⟨H++e₃++Q',by rw [word];simp only [List.append_assoc]⟩
  by_cases leftMark : e ≤ E.length+d₃.length
  swap
  · right
    apply type2_rightFast (j:=j) (K:=[]) lb right yq yu rt occ wide' hv cut word
      List.nil_suffix (by exact List.nil_prefix) (by simp;omega)
      sl mark hw eq hi lo fin good start
    rw [word] at disjoint
    simp only [List.length_append] at disjoint
    rw [List.length_nil];omega
  have le : e+K.length ≤ (E++d₃).length := by
    rw [size,List.length_append]
    rw [word] at disjoint
    simp only [List.length_append] at disjoint
    unfold len
    omega
  rcases first_or_fillFast lb left px xu rt occ wide hv p1 base tail le with keep|⟨reach,tiny⟩
  · exact .inl keep
  right
  apply type2_rightFast (j:=j) lb right yq yu rt occ wide' hv cut word
    (tail.trans (List.suffix_append E d₃)) reach (by omega)
    sl mark hw eq hi lo fin good start
  rw [size]
  unfold len
  omega

end Protect
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N i j c w s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p q : ℕ → ℕ} {O Y Z H : Config m} {x y : State}

theorem Records.mirror_strongFast {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (cp : StrongCopy g (Incoming.solve A n) j c w s) (hj : j ≤ N) :
    ∃ (q : ℕ → ℕ) (H : Config m) (C : Chain) (f : Cube T (withRoots T) one N q H),
      Index (nextRoots T one) N q H ∧ Records f C ∧
      (∀ j, live C j → (entry C j).tie = f.priority listCode j) ∧
      Reflected N p q O H ∧
      (∀ i, On N i → Incoming.solve C n (N+1-i) = Incoming.solve A n i) ∧
      (f.v (Incoming.solve C n)).w = invRev (g.v (Incoming.solve A n)).w ∧
      StrongCopy f (Incoming.solve C n) (N-j)
        ((g.v (Incoming.solve A n)).w.length-(c+w)) w (O.w.length-(s+w)) := by
  obtain ⟨q,H,C,f,base,iy,hf,tf⟩ := g.reversed_chart ix (by omega)
  have bits := h.reflect_solve hf (fun _ hj => g.reflected_at f base hj) tg tf
  exact ⟨q,H,C,f,iy,hf,tf,base,bits,(g.reflect_from f base bits).word,cp.mirror f base bits hj⟩

end Burnside253.Paths.Track
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Hub
open Descending (Chain live entry site flat State SetB)
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Cube (patch)
variable {m n k N N' i j d r t π : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ}
    {O O' Y : Config m} {P Q U U' X Z b c : Wd m}
    {A B : Chain} {g : Cube T (withRoots T) hn N p O} {f : Cube T D' hn N' p' O'}
local notation "cv" => T.toTower.cls k

variable {u v a e σ z c₀ w : ℕ} {V W F G R : Wd m} {H : Grid}
variable {s : ℕ}

open FreeGroup (invRev)

theorem Records.side_rightFast [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 195 ≤ n) (fixed : Z ∈ Decided.fixedWords T) (suf : V <:+ Z) (src : V <:+ O.w)
    (stream : Stream32 T hn W) (eq : (g.v (Incoming.solve A n)).w = F++ten W++G)
    (mr : ¬ ReachesRight (g.v (Incoming.solve A n)).w V G)
    (pos : 0 < W.length) (phase : r ≤ W.length)
    (rigid : Rigid (nextRoots T hn) (W.rotate r))
    (cp : StrongCopy g (Incoming.solve A n) j (F.length+r+2*W.length) (5*W.length) s)
    (hj : j ≤ N)
    (early : ∀ i ∈ active N (Incoming.solve A n), i ≤ j →
      ((g.v (Incoming.solve A n)).s i).stop < F.length+r+W.length)
    (late : ∀ i ∈ active N (Incoming.solve A n), j < i →
      F.length+r+8*W.length < ((g.v (Incoming.solve A n)).s i).start) :
    V.length < O.w.length-(s+5*W.length)+2*W.length ∧
      (GridGuard T hn (invRev Z) (invRev V) → V.length < O.w.length-(s+5*W.length)+W.length) := by
  obtain ⟨q,H,C,f,iy,hf,tf,base,bits,word,cp'⟩ := h.mirror_strongFast ix tg lb cp hj
  have out := g.reflect_from f base bits
  have inv : (f.v (Incoming.solve C n)).w = invRev G++ten (invRev W)++invRev F := by
    simp only [word,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : (g.v (Incoming.solve A n)).w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have absent : ¬ReachesLeft (f.v (Incoming.solve C n)).w (invRev V) (invRev G) := by
    rw [word]
    rintro ⟨R,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact mr ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  have active' (i : ℕ) (hi : i ∈ active N (Incoming.solve C n)) :
      N+1-i ∈ active N (Incoming.solve A n) := by
    obtain ⟨on,bit⟩ := mem_active.mp hi
    apply mem_active.mpr
    refine ⟨on.reverse,?_⟩
    rwa [←bits _ on.reverse,show N+1-(N+1-i) = i by have := on.2;omega]
  have start : (g.v (Incoming.solve A n)).w.length-(F.length+r+2*W.length+5*W.length) =
      (invRev G).length+(W.length-r)+2*(invRev W).length := by
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length];omega
  rw [start,show 5*W.length = 5*(invRev W).length by rw [FreeGroup.invRev_length]] at cp'
  have pre := prefix_invRev_of_suffix suf
  have sub : invRev V <+: H.w := by rw [base.word];exact prefix_invRev_of_suffix src
  suffices goal : (invRev V).length < O.w.length-(s+5*(invRev W).length)+2*(invRev W).length ∧
      (GridGuard T hn (invRev Z) (invRev V) →
        (invRev V).length < O.w.length-(s+5*(invRev W).length)+(invRev W).length) by
    simpa only [FreeGroup.invRev_length] using goal
  apply hf.side_left iy tf (fixed_rev227 (by omega) fixed) pre sub (reverse_stream stream) inv absent
    (by rwa [FreeGroup.invRev_length]) (by rw [FreeGroup.invRev_length];omega)
    (reverse_rigid phase rigid) cp'
  · intro i hi le
    have on := (mem_active.mp hi).1
    have cmp := late _ (active' _ hi) (by omega)
    have t := out.stop on.reverse ((g.valid _).bar _ on.reverse).bound
    rw [show N+1-(N+1-i) = i by have := on.2;omega] at t
    rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
    omega
  intro i hi lt
  have on := (mem_active.mp hi).1
  have cmp := early _ (active' _ hi) (by have := on.2;omega)
  have t := out.start on.reverse
  rw [show N+1-(N+1-i) = i by have := on.2;omega] at t
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length]
  omega

end Burnside253.Paths.Track

