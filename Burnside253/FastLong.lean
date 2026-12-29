-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastLongGuard
import Burnside253.FlexInit

namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

theorem short_gate_of_six [Splice6 T] (pos : 1 ≤ n) : HasShortGate T := by
  intro a rt L R P Q h j
  obtain ⟨Z,old,sub⟩ := rt.long
  have ten_sub : ten a <:+: Z :=
    (TowerFull.pow_prefix_le (a:=a) (show 10 ≤ 10*n by omega)).isInfix.trans sub
  exact Splice6.get (T:=T) (L:=L) (R:=R) (P:=P) (Q:=Q)
    rt.prim rt.red rt.fresh old ten_sub h j

private theorem overlap_long (rt : Selection.Root T k a) (fg : FracPower a G)
    (bar : Bar (nextRoots T hn) (L++G++R) p I) (ne : p ≠ a.length) :
    let u := min I.stop (L.length+G.length) - max I.start L.length
    u < 11*p ∧ u < 11*a.length ∧ u < p+a.length := by
  obtain ⟨_,x,cx,rfl,rx⟩ := bar
  obtain ⟨t,ry⟩ := (frac_iff rt.prim L G R).mp fg
  let y := lineOf a rt.prim t
  have cy : (nextRoots T hn).family.current y := ⟨_,rt,t,rfl⟩
  have neq : x ≠ y := fun eq => ne (congrArg Line.p eq)
  have mt : Match x y (max I.start L.length)
      (min I.stop (L.length+G.length) - max I.start L.length) :=
    rx.common ry (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  exact ⟨(overlap cx cy neq mt).1,(overlap cy cx neq.symm mt.symm).1,
    (overlap cx cy neq mt).2.1⟩

private theorem reject_long (rt : Selection.Root T k a) (fg : FracPower a G)
    (len : 11*a.length ≤ G.length)
    (guard : OneGuard (nextRoots T hn) L G a.length)
    (bar : Bar (nextRoots T hn) (L++G++R) p I)
    (far : I.start+10*p ≤ L.length) (reach : L.length+p ≤ I.stop)
    (eq : p = a.length) : False := by
  let X := L++G++R
  let F := X.take I.start
  let M := X.take I.width
  have up := bar.bound
  have sz : F.length = I.start := by
    unfold F X;rw [List.length_take];unfold Span.stop at up;omega
  have sw : M.length = I.width := by
    unfold M X;rw [List.length_take];unfold Span.stop at up;omega
  obtain ⟨_,x,⟨b,hb,z,rfl⟩,per,rd⟩ := bar
  have pos := rt.prim.length_pos
  apply OneGuard.reject229 (J:=F) (U:=M) (E:=R) (z:=z) guard hb (per.trans eq)
    _ (List.take_prefix _ _) (by omega) (by omega) _ ⟨a,rt,rfl,fg⟩
  · rw [sz,sw];exact rd.toReads
  · unfold Span.stop at reach;omega

set_option maxHeartbeats 800000 in
theorem flank211 [Burnside253.Paths.Hub.Stable T] (mix : Mix T) (lb : 195 ≤ n)
    (rt : Selection.Root T k a) (anchor : Anchor T a P U Q)
    (l : P = L++Z) (fit : Fits (nextRoots T hn).set 20 Z)
    (arc : SupportsArc T a.length P U Z D G)
    (fl : Fits (nextRoots T hn).set (n+27) P) (fd : Fits (nextRoots T hn).set 20 D)
    (fg : FracPower (invRev a) G)
    (len : 11*a.length ≤ G.length)
    (guard : OneGuard (nextRoots T hn) (L++D) G a.length)
    (bar : Bar (nextRoots T hn) (L++D++G++R) p I)
    (big : n*p < I.width+72*p) (far : I.start+10*p ≤ (L++D).length) :
    LongPay T hn (L++D++G++R) p I.start I.width := by
  have old := fl.infix (show L <:+: P from ⟨[],Z,by simp [l]⟩)
  have pos := bar.pos
  have num := Nat.mul_le_mul_right p lb
  have again := bar
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  have rd := inside (old.append fd) cx (P:=[]) (Q:=G++R)
    (by rw [List.nil_append,←List.append_assoc];exact run.toReads)
  simp only [List.length_nil,Nat.zero_add,Nat.max_zero,Nat.add_mul] at rd
  have hi : (L++D).length+2*x.p ≤ I.stop := by unfold Span.stop at *;omega
  have ne : x.p ≠ a.length := by
    intro bad
    have f : FracPower (invRev a) G := fg
    exact reject_long (rt.inverse le_rfl) f (by rw [FreeGroup.invRev_length];exact len)
      (by rw [FreeGroup.invRev_length];exact guard) again far (by omega)
      (by rwa [FreeGroup.invRev_length])
  have ov := overlap_long (rt.inverse le_rfl) fg again (by rwa [FreeGroup.invRev_length])
  rw [FreeGroup.invRev_length] at ov
  have left := inside fd cx (P:=L) (Q:=G++R)
    (by rw [←List.append_assoc];exact run.toReads)
  rw [List.length_append] at far hi ov
  unfold Span.stop at hi left ov
  have small : x.p < a.length := by omega
  have early : I.start + 52*x.p ≤ L.length := by omega
  let H := G.take (I.stop-(L++D).length)
  let Y := L.drop I.start
  let F := L.take I.start
  have fy : F++Y = L := List.take_append_drop _ _
  have sf : F.length=I.start := by unfold F;rw [List.length_take];omega
  have sy : Y.length=L.length-I.start := List.length_drop
  have sh : H.length = I.stop-(L++D).length := by
    unfold H;rw [List.length_take,List.length_append];unfold Span.stop;omega
  have ph : H <+: G := List.take_prefix _ _
  obtain ⟨b,hb,t,rfl⟩ := cx
  change b.length < a.length at small
  change I.start+52*b.length ≤ L.length at early
  change n*b.length < _ + 72*b.length at big
  change I.start+10*b.length ≤ _ at far
  change _+2*b.length ≤ _ at hi
  change _ ≤ 20*b.length at left
  change _ < 11*b.length ∧ _ < 11*a.length ∧ _ < b.length+a.length at ov
  rw [List.length_append] at sh
  unfold Span.stop at sh
  have tot : I.width=Y.length+D.length+H.length := by omega
  have frac : FracPower b (Y++D++H) := by
    obtain ⟨V,hv⟩ := show H <+: G from ph
    refine (frac_iff hb.prim F _ (V++R)).mpr ⟨t,?_⟩
    rw [←List.append_assoc F,←List.append_assoc F,fy,List.append_assoc _ H,
      ←List.append_assoc H,hv,←List.append_assoc,sf,List.length_append,List.length_append,←tot]
    exact run.toReads
  have pre : L <+: L++D++G++R := ⟨D++G++R,by simp only [List.append_assoc]⟩
  exact flank_paid mix lb anchor l fit arc pre again hb small frac ⟨F,fy⟩ ph
    (by omega) tot (by omega) (by omega) big

end Burnside253.Paths.WindowTurn
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k i j q p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {A B L P Q Z R X W D E J K a b U V H M Y G C S : Wd m} {I I' : Span}

set_option maxHeartbeats 800000 in
theorem strong_survive [Burnside253.Paths.Hub.Stable T] [Splice6 T] {d₁ d₂ d₃ e₁ e₂ e₃ : Wd m}
    (mix : Mix T) (lb : 195 ≤ n) (rt : Selection.Root T k a) (can : P++U++Q ∈ T.Can k)
    (occ : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).MaxOcc P U Q)
    (long : n*a.length ≤ U.length+72*a.length)
    (left : Fits (roots (withRoots T) n) (n+27) P) (right : Fits (roots (withRoots T) n) (n+27) Q)
    (la : Anchor T a P U Q) (ra : Anchor T (invRev a) (invRev Q) (invRev U) (invRev P))
    (eq : U++S = (List.replicate n a).flatten)
    (cut : ((setData T (withRoots T)).toTower.ctxS (k+1) 10).Type2 P Q (invRev S) L d₁ d₂ d₃ G e₁ e₂ e₃ R)
    (len : 11*a.length ≤ G.length) : Flexible T (by omega) (T.can k (P++invRev S++Q)) := by
  have pos : 1 ≤ n := by omega
  have sel : (withRoots T).Rel = Selection.nextRel T k := rfl
  have l : 11*a.length ≤ U.length := by have := Nat.mul_le_mul_right a.length lb;omega
  have size := congrArg List.length eq
  rw [List.length_append,length_flatten_replicate] at size
  have sz := congrArg List.length cut.hv
  rw [FreeGroup.invRev_length,List.length_append,List.length_append] at sz
  have bound : G.length ≤ 72*a.length := by omega
  have fv : FracPower (invRev a) G := by
    refine ⟨n,d₂,e₁++invRev U,?_⟩
    rw [←S41.invRev_pow,←eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  have guard := guard_one pos rt can occ eq (by omega) cut
  have fd := side_fit pos sel ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have fe := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  have fz := side_fit pos sel ⟨_,_,_,cut.triD,.inl rfl⟩
  have fj := side_fit pos sel ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  rw [←nextRoots_eq T (withRoots T) pos sel] at left right fd fe fz fj
  have res := cut.hres
  change (setData T (withRoots T)).can k _ = _ at res
  rw [setData_can_of_le T (withRoots T) le_rfl] at res
  have out := T.toTower.can_mem k le_rfl (P++invRev S++Q)
  rw [res] at out
  have part : U++invRev (d₂++G++e₁) = (List.replicate n a).flatten := by
    rw [←cut.hv,FreeGroup.invRev_invRev,eq]
  have ex : L++d₃++G++(e₃++R) ∈ T.Can k := by simpa only [List.append_assoc] using out
  have cl : oldClass T d₁ * oldClass T d₂ = oldClass T d₃ :=
    (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triD
  have arc : SupportsArc T a.length P U d₁ d₃ G := supportsArc lb rt rfl can (by omega) cl part ex len
  let z := (invRev a).rotate (invRev S).length
  have hz : Selection.Root T k z := (rt.inverse le_rfl).rotate pos le_rfl _
  have per : z.length = (invRev a).length := List.length_rotate _ _
  have pc : invRev U++invRev (invRev e₁++invRev G++invRev d₂) = (List.replicate n z).flatten := by
    have q : invRev e₁++invRev G++invRev d₂ = S := by
      have v := congrArg invRev cut.hv
      simpa only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc] using v.symm
    rw [q,show z=(invRev a).rotate (invRev S).length by rfl,
      ←L515.pow_rotate (rt.inverse le_rfl).prim.length_pos,←S41.invRev_pow,←eq,
       FreeGroup.invRev_append,List.rotate_append_length_eq]
  have oc : invRev Q++invRev U++invRev P ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl can
  have ec : invRev R++invRev e₃++invRev G++(invRev d₃++invRev L) ∈ T.Can k := by
    simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl out
  have cr : oldClass T (invRev e₂) * oldClass T (invRev e₁) = oldClass T (invRev e₃) := by
    have r := (setData T (withRoots T)).toTower.triAt_cls (i:=k) cut.triE
    unfold oldClass
    rw [Tower.cls_invRev,Tower.cls_invRev,Tower.cls_invRev,←r,mul_inv_rev]
  have backarc : SupportsArc T (invRev a).length (invRev Q) (invRev U) (invRev e₂) (invRev e₃) (invRev G) := supportsArc lb hz per oc (by simp only [per,FreeGroup.invRev_length];omega) cr pc ec
    (by simp only [per,FreeGroup.invRev_length];omega)
  rw [res]
  refine ⟨out,?_⟩
  intro p I reading _
  by_cases ok : I.width+72*p≤n*p
  · exact .inl ok
  have gate : HasShortGate T := short_gate_of_six pos
  rw [List.append_assoc _ e₃] at reading ⊢
  by_cases far : I.start+10*p ≤ (L++d₃).length
  · obtain ⟨high,small,price⟩ := flank211 mix lb rt la cut.hL fz arc left fd fv len guard.1
      reading (by omega) far
    exact .inr (.inl ⟨by omega,gate,small,price⟩)
  have rev := reading.mirror (D:=withRoots T) rfl
  by_cases rightFar : (I.reflect (L++d₃++G++(e₃++R)).length).start+10*p ≤ (invRev R++invRev e₃).length
  · let K := I.reflect (L++d₃++G++(e₃++R)).length
    change Bar _ _ _ K at rev
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
      FreeGroup.invRev_append,← List.append_assoc _ (invRev G)] at rev
    have pay := flank211 mix lb (rt.inverse le_rfl) ra
      (show invRev Q = invRev R++invRev e₂ by rw [cut.hR,FreeGroup.invRev_append])
      (next_inv_fit T pos fj) backarc (next_inv_fit T pos right) (next_inv_fit T pos fe)
      (fracPower_invRev fv)
      (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];exact len)
      (by rw [FreeGroup.invRev_length];exact guard.2) rev (lt_of_not_ge ok) rightFar
    right;right
    change Permit _ _ _ _ K
    rw [FreeGroup.invRev_append,FreeGroup.invRev_append,FreeGroup.invRev_append,
      FreeGroup.invRev_append,← List.append_assoc _ (invRev G)]
    exact ⟨by have := pay.1;omega,gate,pay.2⟩
  have mid : min I.stop ((L++d₃).length+G.length) - max I.start (L++d₃).length ≤ 72*p := by
    by_cases same : p=a.length
    · omega
    have w := overlap_long (rt.inverse le_rfl) fv reading (by rwa [FreeGroup.invRev_length])
    omega
  have num := Nat.mul_le_mul_right p lb
  have bound := reading.bound
  simp only [Span.reflect,Span.stop,List.length_append,FreeGroup.invRev_length] at far rightFar mid bound
  exfalso;omega

end Burnside253.Paths.WindowTurn
