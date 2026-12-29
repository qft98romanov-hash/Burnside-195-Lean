-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Transport

/-! # Transport through a reverse step

When the new image has room for a reverse turn, its reverse anchor
is inside the old span. This identifies the old span, including both
maximal endpoints, even when intermediate words leave the strip. -/
namespace Burnside253.Paths.Track.Transport
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a c L U R S X G Y H W Z K : Wd m}
local notation "cv" => T.toTower.cls k

/-- The forward anchor gives the offset K on the inverse image.
The extra upper bound for a reverse turn ensures room for exactly
the needed offset on the original reading. -/
theorem return_cut (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (room : G.length+31*a.length ≤ n*a.length+2 ∨ 30*a.length ≤ U.length) :
    ∃ K, K ++ ten (invRev a) <+: G ∧ K.length < 20*a.length ∧
      K.length+10*a.length ≤ U.length ∧ cv (X++K) = cv (L++ten (invRev a)) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lf,lh,lv,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize room
  have len : 20*a.length ≤ d₂.length+V.length := by
    have := h.room
    have := h.root.prim.length_pos
    omega
  have long : 20 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right a.length (show n ≤ 19 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := ten (invRev a)
  have lb : b.length = 10*a.length := ten_size a
  have twice : b++b <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++b = (List.replicate (10+10) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++b <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ b).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++b++E = V := by
    have aux : d₂++(C++b++E) = d₂++V := calc
      _ = (d₂++C)++b++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lc := congrArg List.length hC
  rw [List.length_append,lb] at lc
  have p := h.root.prim.length_pos
  refine ⟨F++C,⟨E++H,?_⟩,by rw [List.length_append];omega,by rw [List.length_append];omega,?_⟩
  · change F++C++b++_ = _
    rw [← hv];simp only [List.append_assoc]
  · change _ = cv (L++b)
    have eq : T.can k (X++(F++C)) = T.can k (L++b) := by
      rw [← List.append_assoc,← hp,cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact (T.toTower.cls_eq_iff le_rfl).mpr eq

private theorem slide (pc : c.length = a.length)
    (occ : K ++ ten (invRev a) <+: G)
    (power : G++W = (List.replicate n c).flatten) :
    invRev K ++ ten (invRev c) = ten a ++ invRev K := by
  have left : K ++ ten (invRev a) <+: (List.replicate (10+n) c).flatten :=
    (occ.trans (show G <+: _ from ⟨W,power⟩)).trans (S41.pow_prefix_pow c (by omega))
  have right : ten c ++ K <+: (List.replicate (10+n) c).flatten := by
    obtain ⟨E,e⟩ := occ
    refine ⟨ten (invRev a) ++ E ++ W,?_⟩
    rw [flatten_replicate_add 10 n c,← power,← e]
    simp only [ten,List.append_assoc]
  have len : (ten c ++ K).length = (K ++ ten (invRev a)).length := by
    rw [List.length_append,List.length_append,ten_size]
    unfold ten
    rw [length_flatten_replicate,pc];omega
  have eq := (List.prefix_of_prefix_length_le right left len.le).eq_of_length len
  simpa only [ten,FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] using
    congrArg invRev eq

private theorem back_occ (pc : c.length = a.length)
    (pow : U++S = (List.replicate n a).flatten)
    (small : K.length < 20*a.length) (len : K.length+10*a.length ≤ U.length)
    (eq : invRev K ++ ten (invRev c) = ten a ++ invRev K) :
    invRev K ++ ten (invRev c) <+: U := by
  have two : invRev K <+: ten a ++ ten a ++ invRev K := by
    refine ⟨ten (invRev c) ++ ten (invRev c),?_⟩
    rw [← List.append_assoc,eq,List.append_assoc,eq,List.append_assoc]
  have cut : invRev K <+: ten a ++ ten a := by
    apply List.prefix_of_prefix_length_le two (List.prefix_append _ _)
    rw [FreeGroup.invRev_length,List.length_append]
    unfold ten;rw [length_flatten_replicate];omega
  have pre : invRev K ++ ten (invRev c) <+: (List.replicate 30 a).flatten := by
    rw [eq,show 30 = 10+(10+10) by decide,flatten_replicate_add,flatten_replicate_add 10 10 a]
    obtain ⟨V,hv⟩ := cut
    exact ⟨V,by rw [List.append_assoc,hv];rfl⟩
  apply List.prefix_of_prefix_length_le
    (pre.trans (S41.pow_prefix_pow _ (by omega : 30 ≤ 30+n)))
    ((show U <+: _ from ⟨S,pow⟩).trans (S41.pow_prefix_pow _ (by omega)))
  rw [List.length_append,FreeGroup.invRev_length,ten_size,pc]
  exact len


theorem back_anchor (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (pow : G++W = (List.replicate n c).flatten)
    (room : G.length+31*a.length ≤ n*a.length+2 ∨ 30*a.length ≤ U.length)
    (pc : c.length = a.length) :
    ∃ K, K ++ ten (invRev c) <+: U ∧ T.can k (L++K) = T.can k (X++ten (invRev c)) := by
  obtain ⟨P,occ,small,len,cls⟩ := return_cut h sel g room
  have eq := slide pc occ pow
  refine ⟨invRev P,back_occ pc h.eq small len eq,?_⟩
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have rel := congrArg (T.toTower.cls k) eq
  have inv : ten (invRev a) = invRev (ten a) := (S41.invRev_pow ..).symm
  rw [inv,T.toTower.cls_append,T.toTower.cls_append,T.toTower.cls_invRev] at cls
  rw [T.toTower.cls_append,T.toTower.cls_append] at rel
  calc
    _ = cv L * (cv (ten a))⁻¹ * (cv (ten a) * cv (invRev P)) := by
      rw [T.toTower.cls_append];group
    _ = _ := by rw [← cls,← rel,T.toTower.cls_invRev,T.toTower.cls_append];group

/-- Two opposite turns at a marked interval give literal equality
of both the words and the original spans. -/
theorem undo_side {A B C : Wd m} {I J M : Span}
    (e : Square.Side T D q A B I J) (f : Square.Side T D q B C J M)
    (sel : D.Rel = Selection.nextRel T k) : A = C ∧ I = M := by
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := e;exact h.pos
  have ba := (e.bars sel hn).1
  have bc := (f.bars sel hn).2
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,qa,rfl,rfl,li,lj,wi,wj⟩ := e
  obtain ⟨X',G',Y',c,W,H,V,Z,b,d,qc,eq,rfl,lj',lm,wj',wm⟩ := f
  rw [List.append_assoc,List.append_assoc] at eq
  obtain ⟨rfl,rest⟩ := List.append_inj eq (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj rest (by omega)
  have room := b.room
  have pc : c.length = a.length := by omega
  rw [pc] at room
  have back : L++U++R = H++V++Z := by
    have pos := h.root.prim.length_pos
    obtain ⟨c',W',rt,_,pow,out⟩ := h.reverse_at sel g (by omega)
    have e := coincident b.root rt ⟨W,b.eq⟩ ⟨W',pow⟩ (by rw [pc]; exact (h.cost sel g).2.2.1)
    subst c'
    have w := List.append_cancel_left (b.eq.trans pow.symm)
    subst W'
    exact out.symm.trans d.result
  obtain ⟨K,⟨F,hf⟩,hc⟩ := back_anchor h sel g b.eq (.inl room) pc
  obtain ⟨P,Q,pow,lo,hi,hp⟩ := b.anchor sel d
  have label := b.root.inverse le_rfl
  have cut : Marker T k (ten (invRev c)) := ⟨_,label.prim,label.red,label.fresh,rfl⟩
  have old : L++U++R = L++K++ten (invRev c)++(F++R) := by
    rw [← hf];simp only [List.append_assoc]
  have v := h.can
  have w : H++V++Z ∈ T.Can k := back ▸ h.can
  rw [old] at v ba
  rw [pow] at w bc
  have equal := fixed_prefix T le_rfl cut v w (hc.trans hp.symm)
  subst P
  have len := congrArg List.length hf
  simp only [List.length_append,ten_size] at len
  have st := ba.shared bc (by rw [ten_size];omega) (by rw [List.length_append];omega)
    (by rw [List.length_append,Span.stop];omega) (by omega) (by unfold Span.stop;omega)
  rw [← old,back,pow] at ba
  exact ⟨back,(ba.inject bc st).1⟩


end Burnside253.Paths.Track.Transport

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows

variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C : Config m} {p : ℕ → ℕ} {hn : 1 ≤ n}

theorem Step.undo (e : Step T D hn N p i A B) (f : Step T D hn N p i B C)
    (sel : D.Rel = Selection.nextRel T k)
    (a : Ordered (nextRoots T hn) N p A) (c : Ordered (nextRoots T hn) N p C) :
    A = C := by
  obtain ⟨word,center⟩ := Transport.undo_side e.side f.side sel
  apply a.ext c word
  intro j hj
  rcases lt_trichotomy j i with lt|rfl|gt
  · exact a.by_start c word hj ((e.left j hj lt).same.trans (f.left j hj lt).same)
  · exact center
  · exact a.by_end c word hj ((Front.same (e.right j hj gt)).trans (Front.same (f.right j hj gt)))

end Burnside253.Paths.Track


