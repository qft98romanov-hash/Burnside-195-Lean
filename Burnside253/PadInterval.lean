-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexAlign

/-!
Two one-period cuts determine the intervening text. Insert ten
periods at the left edge of the first bar and ten at the right
edge of the second bar. Both old-rank powers are visible even
if the original cuts appear in the opposite order.
-/
namespace Burnside253.Paths.Track.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
open Burnside253.Step (withRoots)

variable {m n k p q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {I J I' J' : Span} {X Y L R W V a b c d U P Q H P' Q' : Wd m}
local notation "cv" => T.toTower.cls k

private theorem slide {F : Roots (Fin m × Bool)} (bar : Bar F X p I)
    (h : X = L++ten c++U) (len : c.length = p) (st : L.length = I.start)
    (e : X = L++H++a++R) (per : a.length = p)
    (room : L.length+H.length+p ≤ I.stop) :
    ten c ++ H = H ++ ten a := by
  obtain ⟨big,x,_,px,run⟩ := bar
  have pos := x.pos
  have stream (i : ℕ) : some (x.letter (L.length+i)) = pw c i := by
    have j := Nat.mod_lt i (show 0<p by omega)
    have idx : i%p < c.length := by omega
    have at0 : x.letter (L.length+(i%p)) = x.letter (L.length+i) := by
      have step := periodic_add_mul x.periodic (L.length+i%p) (i/p)
      rw [px,Nat.add_assoc,Nat.mod_add_div'] at step
      exact step.symm
    have pre : c <+: ten c := by
      have z := S41.pow_prefix_pow c (by decide : 1 ≤ 10)
      rw [S41.pow_one] at z
      exact z
    obtain ⟨D,hD⟩ := pre
    have ext : X = L++c++(D++U) := by rw [h,←hD];simp only [List.append_assoc]
    rw [←at0,←run.at_pos _ (by omega) (by unfold Span.stop;omega),ext,at_middle L c (D++U) idx,pw,len]
  have pref : H <+: (List.replicate H.length c).flatten := by
    apply prefix_pow_of_letters (by omega)
    intro i hi
    rw [←stream,←run.at_pos _ (by omega) (by omega),e,List.append_assoc (L++H),
      at_middle L H (a++R) hi]
  have rot : a = c.rotate H.length := by
    apply List.ext_getElem (by rw [List.length_rotate,per,len])
    intro i h1 h2
    apply Option.some.inj
    have y := stream (H.length+i)
    rw [←run.at_pos _ (by omega) (by omega),e,← Nat.add_assoc,← List.length_append,at_middle (L++H) a R h1,Nat.add_comm H.length i,←Sec72.pw_rotate] at y
    rw [←List.getElem?_eq_getElem h2,←List.getElem?_eq_getElem h1,y,pw,Nat.mod_eq_of_lt h2]
  rw [rot]
  exact (append_rotate_pow (by omega) pref 10).symm

private theorem front (bar : Bar (nextRoots T hn) X p I)
    (cut : X = P++a++R) (per : a.length = p)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop) :
    ∃ L c V H, Selection.Root T k c ∧ c.length=p ∧ L.length=I.start ∧
      X = L++ten c++V ∧ P=L++H ∧ ten c++H=H++ten a := by
  have size := bar.1
  obtain ⟨L,c,V,rt,len,st,e⟩ := block bar (d:=0) (e:=0) (by omega)
  rw [Nat.add_zero] at st
  have hl : L <+: X := (Pair.Cut.prefix (B:=ten c) ⟨V,e⟩)
  have hp : P <+: X := (Pair.Cut.prefix (B:=a) ⟨R,cut⟩)
  obtain ⟨H,hH⟩ := List.prefix_of_prefix_length_le hl hp (by omega)
  subst P
  exact ⟨L,c,V,H,rt,len,st,e,rfl,slide bar e len st cut per
    (by rw [List.length_append] at up;omega)⟩

private theorem insertPow (can : X ∈ T.Can k) (e : X = L++ten c++U) (rt : Selection.Root T k c) :
    L++ten c++ten c++U ∈ T.Can k := by
  rw [e] at can
  have h := T.pow_mem_can le_rfl rt.prim rt.red rt.fresh can (N:=10+10) (by decide)
  rw [flatten_replicate_add,←List.append_assoc L] at h
  exact h

theorem add_front (can : X ∈ T.Can k) (bar : Bar (nextRoots T hn) X p I)
    (cut : X = P++a++R) (per : a.length = p)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop) :
    P++ten a++a++R ∈ T.Can k := by
  obtain ⟨L,c,V,H,rt,_,_,e,rfl,slide⟩ := front bar cut per lo up
  have z := insertPow can e rt
  have tail : H++a++R = ten c++V := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using cut.symm.trans e)
  rw [List.append_assoc (L++ten c),← tail] at z
  rw [List.append_assoc L H (ten a),←slide]
  simpa only [List.append_assoc] using z


private theorem add_back (can : X ∈ T.Can k) (bar : Bar (nextRoots T hn) X q J)
    (cut : X = Q++b++R) (per : b.length = q)
    (lo : J.start ≤ Q.length) (up : Q.length+q ≤ J.stop) :
    ∃ Y, Y ∈ T.Can k ∧ Pair.Cut Y (ten b) Q ∧
      ∀ Z : Wd m, Z <+: X → Z.length ≤ J.stop → Z <+: Y := by
  have back := bar.mirror (D:=withRoots T) rfl
  have e : invRev X = invRev R ++ invRev b ++ invRev Q := by
    rw [cut,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have per' : (invRev b).length = q := by rw [FreeGroup.invRev_length,per]
  have lo' : (J.reflect X.length).start ≤ (invRev R).length := by
    simp only [Span.reflect,cut,List.length_append,FreeGroup.invRev_length];omega
  have up' : (invRev R).length+q ≤ (J.reflect X.length).stop := by
    rw [Span.end_refl bar.bound,FreeGroup.invRev_length,cut,List.length_append,List.length_append];omega
  have can' := T.invRev_mem_can le_rfl (add_front (T.invRev_mem_can le_rfl can) back e per' lo' up')
  simp only [FreeGroup.invRev_append,FreeGroup.invRev_invRev,ten,S41.invRev_pow,List.append_assoc] at can'
  have commute : b ++ ten b = ten b ++ b := by
    unfold ten
    rw [←S71d.pow_succ_eq,←S71d.pow_succ_eq']
  refine ⟨Q++b++ten b++R,by simpa only [ten,List.append_assoc] using can',⟨b++R,?_⟩,?_⟩
  · rw [List.append_assoc Q b,commute]; simp only [List.append_assoc]
  intro Z pre length
  obtain ⟨L,c,V,H,rt,_,st,_,pl,slide⟩ := front back e per' lo' up'
  have R' : R = invRev H ++ invRev L := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append] using congrArg invRev pl
  have rot : ten b ++ invRev H = invRev H ++ ten (invRev c) := by
    simpa only [FreeGroup.invRev_invRev,FreeGroup.invRev_append,ten,S41.invRev_pow] using
      congrArg invRev slide.symm
  have len : (Q++b++invRev H).length = J.stop := by
    have bound := bar.bound
    rw [cut,R',List.length_append,List.length_append,List.length_append,
      FreeGroup.invRev_length,FreeGroup.invRev_length] at bound
    simp only [Span.reflect,cut,R',List.length_append,FreeGroup.invRev_length] at st ⊢
    omega
  have first : Q++b++invRev H <+: X := ⟨invRev L,by rw [cut,R',List.append_assoc]⟩
  apply (List.prefix_of_prefix_length_le pre first (by omega)).trans
  exact ⟨ten (invRev c)++invRev L,by
    rw [R',←List.append_assoc (Q++b++ten b),List.append_assoc (Q++b) (ten b),rot]
    simp only [List.append_assoc]⟩

private theorem pad (can : X ∈ T.Can k)
    (left : Bar (nextRoots T hn) X p I) (right : Bar (nextRoots T hn) X q J)
    (ord : I.start < J.start) (h : Pair.Cut X a P) (f : Pair.Cut X b Q)
    (per : a.length = p) (per' : b.length = q)
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop)
    (lo' : J.start ≤ Q.length) (up' : Q.length+q ≤ J.stop) :
    ∃ Y Q', Y ∈ T.Can k ∧ Pair.Cut Y (ten a) P ∧ Pair.Cut Y (ten b) Q' ∧
      Q'.length = Q.length+10*p ∧ cv Q' = cv P * cv (ten a) * (cv P)⁻¹ * cv Q ∧
      ∀ H : Wd m, Q=P++H → Q'=P++ten a++H := by
  obtain ⟨S,ex⟩ := h
  obtain ⟨R,ex'⟩ := f
  obtain ⟨L,c,V,H,rt,len,st,init,rfl,slide⟩ := front left ex per lo up
  obtain ⟨Y,hY,⟨Y',ey⟩,keep⟩ := add_back can right ex' per' lo' up'
  have first : L++ten c <+: X := ⟨V,init.symm⟩
  have upto : L++H <+: X := ⟨a++S,by simp only [ex,List.append_assoc]⟩
  have size := left.1
  have bound := left.order right ord
  obtain ⟨D,hD⟩ := keep _ first (by rw [List.length_append,ten,length_flatten_replicate,len]; unfold Span.stop at bound ⊢;omega)
  obtain ⟨E,hE⟩ := keep _ upto (by omega)
  obtain ⟨G,hG⟩ := List.prefix_of_prefix_length_le
    (show L <+: X from (List.prefix_append L (ten c)).trans first)
    (show Q <+: X from Pair.Cut.prefix (B:=b) ⟨R,ex'⟩) (by omega)
  subst Q
  have tail : ten c++D = H++E := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using hD.trans hE.symm)
  have other : ten c++D = G++ten b++Y' := List.append_cancel_left (as:=L)
    (by simpa only [List.append_assoc] using hD.trans ey)
  refine ⟨L++ten c++ten c++D,L++ten c++G,insertPow hY hD.symm rt,
    ⟨E,?_⟩,⟨Y',?_⟩,?_,?_,?_⟩
  · rw [List.append_assoc (L++ten c),tail,← List.append_assoc,
      List.append_assoc L (ten c),slide]
    simp only [List.append_assoc]
  · rw [List.append_assoc (L++ten c),other];simp only [List.append_assoc]
  · simp only [List.length_append,ten,length_flatten_replicate,len];omega
  · have step : cv (ten c) * cv H = cv H * cv (ten a) := by
      simpa only [Tower.cls_append] using congrArg cv slide
    simp only [Tower.cls_append]
    rw [mul_assoc (cv L) (cv H),←step]
    group
  · intro K e
    rw [List.append_assoc L] at e
    rw [List.append_cancel_left e,←List.append_assoc,List.append_assoc L (ten c),slide]
    simp only [List.append_assoc]


private theorem gatePow (rt : Selection.Root T k a) : Pair.Gate (T.Can k) (ten a) :=
  Pair.gate_of_fresh (T:=T.toTower) T.ih11 le_rfl rt.prim rt.red rt.fresh

theorem one_prefix (can : X ∈ T.Can k) (can' : Y ∈ T.Can k)
    (left : Bar (nextRoots T hn) X p I) (left' : Bar (nextRoots T hn) Y p I')
    (rt : Selection.Root T k a) (per : a.length=p)
    (h : Pair.Cut X a P) (h' : Pair.Cut Y a P')
    (lo : I.start ≤ P.length) (up : P.length+p ≤ I.stop)
    (lo' : I'.start ≤ P'.length) (up' : P'.length+p ≤ I'.stop)
    (cls : cv P = cv P') : P=P' := by
  obtain ⟨L,u⟩ := h
  obtain ⟨R,v⟩ := h'
  have x := add_front can left u per lo up
  have y := add_front can' left' v per lo' up'
  rw [List.append_assoc (P++ten a)] at x
  rw [List.append_assoc (P'++ten a)] at y
  exact (gatePow rt).left_eq (T:=T.toTower) le_rfl x y cls

theorem one_segment (u : X ∈ T.Can k) (v : Y ∈ T.Can k)
    (ga : Selection.Root T k a) (gb : Selection.Root T k b)
    (pu : Pair.Cut X a P) (pv : Pair.Cut Y a P')
    (qu : Pair.Cut X b Q) (qv : Pair.Cut Y b Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar (nextRoots T hn) X p I) (l' : Bar (nextRoots T hn) Y p I')
    (r : Bar (nextRoots T hn) X q J) (r' : Bar (nextRoots T hn) Y q J')
    (ord : I.start < J.start) (ord' : I'.start < J'.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : I'.start ≤ P'.length) (lv' : P'.length+p ≤ I'.stop)
    (ru : J.start ≤ Q.length) (ru' : Q.length+q ≤ J.stop)
    (rv : J'.start ≤ Q'.length) (rv' : Q'.length+q ≤ J'.stop)
    (len : a.length=p) (len' : b.length=q) :
    P.length+Q'.length = P'.length+Q.length ∧
      (P.length ≤ Q.length → ∃ H : Wd m, Q=P++H ∧ Q'=P'++H) := by
  obtain ⟨A,U,ha,lx,rx,luq,cu,jx⟩ := pad u l r ord pu qu len len' lu lu' ru ru'
  obtain ⟨B,V,hb,ly,ry,lvq,cv',jy⟩ := pad v l' r' ord' pv qv len len' lv lv' rv rv'
  have right := (ends l' r' ord').1
  have val : cv V = z * cv U := by rw [cv',cu,pl,ql];group
  obtain ⟨H,eq,eq'⟩ := (gatePow ga).interval (gatePow gb) ha hb lx rx ly ry (by omega) pl val
  have a1 := congrArg List.length eq
  have a2 := congrArg List.length eq'
  rw [List.length_append] at a1 a2
  refine ⟨by omega,?_⟩
  intro le
  obtain ⟨M,hM⟩ := List.prefix_of_prefix_length_le pu.prefix qu.prefix le
  obtain ⟨N,hN⟩ := List.prefix_of_prefix_length_le pv.prefix qv.prefix (by omega)
  have s := eq.symm.trans (jx M hM.symm)
  have t := eq'.symm.trans (jy N hN.symm)
  rw [List.append_assoc P (ten a)] at s
  rw [List.append_assoc P' (ten a)] at t
  have same := (List.append_cancel_left s).symm.trans (List.append_cancel_left t)
  rw [List.append_cancel_left same] at hM
  exact ⟨N,hM.symm,hN.symm⟩

/-- The distances from the first gate to its right endpoint and from
the second gate to its left endpoint are preserved simultaneously. -/
theorem one_align {J L R : Span} {A B : Wd m} (u : U ∈ T.Can k) (v : V ∈ T.Can k)
    (ga : Selection.Root T k A) (gb : Selection.Root T k B)
    (pu : Pair.Cut U A P) (pv : Pair.Cut V A P')
    (qu : Pair.Cut U B Q) (qv : Pair.Cut V B Q')
    {z : FreeGroup (Fin m) ⧸ T.toTower.N k}
    (pl : cv P' = z*cv P) (ql : cv Q' = z*cv Q)
    (l : Bar (nextRoots T hn) U p I) (l' : Bar (nextRoots T hn) V p J) (r : Bar (nextRoots T hn) U q L) (r' : Bar (nextRoots T hn) V q R)
    (ord : I.start < L.start) (ord' : J.start < R.start)
    (lu : I.start ≤ P.length) (lu' : P.length+p ≤ I.stop)
    (lv : J.start ≤ P'.length) (lv' : P'.length+p ≤ J.stop)
    (ru : L.start ≤ Q.length) (ru' : Q.length+q ≤ L.stop)
    (rv : R.start ≤ Q'.length) (rv' : Q'.length+q ≤ R.stop)
    (len : A.length=p) (len' : B.length=q) :
    I.stop-P.length=J.stop-P'.length ∧ Q.length-L.start=Q'.length-R.start := by
  obtain ⟨eq,seg⟩ := one_segment u v ga gb pu pv qu qv pl ql l l' r r' ord ord'
    lu lu' lv lv' ru ru' rv rv' len len'
  have copy : ∀ i j : ℕ, i+P'.length=j+P.length → P.length ≤ i → i < Q.length →
      U[i]? = V[j]? := by
    intro i j e lo up
    obtain ⟨H,h,h'⟩ := seg (by omega)
    obtain ⟨X,ux⟩ := qu
    obtain ⟨Y,vy⟩ := qv
    subst Q Q'
    rw [ux,vy,List.append_assoc P H,List.append_assoc P' H,
      show i=P.length+(i-P.length) by omega,show j=P'.length+(i-P.length) by omega,
      at_middle _ _ _ (by simp only [List.length_append] at up ⊢;omega),
      at_middle _ _ _ (by simp only [List.length_append] at up ⊢;omega)]
  have a := anchor pu pv len.ge
  have b := anchor qu qv len'.ge
  have left : ∀ i j : ℕ, i+Q'.length=j+Q.length → L.start ≤ i+1 → R.start ≤ j+1 →
      i < Q.length → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : P.length ≤ i
    · exact copy i j (by omega) le hi
    exact a.inside l l' lu lu' lv lv' (by omega) (by omega) (by omega) (by omega) (by omega)
  have endL := l.order r ord
  have endR := l'.order r' ord'
  have right : ∀ i j : ℕ, i+P'.length=j+P.length → i ≤ I.stop → j ≤ J.stop →
      P.length ≤ i → U[i]? = V[j]? := by
    intro i j same low low' hi
    by_cases le : i < Q.length
    · exact copy i j same hi le
    exact b.inside r r' ru ru' rv rv' (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨le_antisymm ?_ (a.stop_le l l' lu lu' lv lv' right),
    le_antisymm ?_ (b.start_le r r' ru ru' rv rv' left (by omega))⟩
  · apply a.symm.stop_le l' l lv lv' lu lu'
    intro i j h il jl hi
    exact (right j i (by omega) jl il (by omega)).symm
  · apply b.symm.start_le r' r rv rv' ru ru' _ (by omega)
    intro i j h il jl hi
    exact (left j i (by omega) jl il (by omega)).symm

end Burnside253.Paths.Track.Bridge
