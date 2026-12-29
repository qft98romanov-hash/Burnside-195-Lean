-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubEasy

/-! The three products AB, C B⁻¹ and A⁻¹ C, where C is the new
normal form of AB. The old decomposition supplies maximal free
cancellation. The three short middle words then contain all three
sides of the desired triangle. -/

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind
open FreeGroup (invRev)
open BurnsideOdd.S71d (seg seg_sub seg_mid split3 pre_take suf_drop)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C F P M Q : Wd m}

/-- The inherited ends stay outside every possible cancellation at
the junction. The middle is free of eligible tenth powers. -/
def Middle (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (A B : Wd m) : Prop :=
  ∃ P M Q, D.can (A++B) = P++M++Q ∧ P <+: A ∧ Q <:+ B ∧
    FreeMod n (setData T D).Rel 10 (k+1) M ∧
    (∀ F, F <:+ A → invRev F <+: B →
      P.length + F.length ≤ A.length ∧ Q.length + F.length ≤ B.length)

def MaxCancel (A B F : Wd m) : Prop :=
  F <:+ A ∧ invRev F <+: B ∧
    ∀ G, G <:+ A → invRev G <+: B → G.length ≤ F.length

/-- The cancellation stored by any valid decomposition is maximal,
independently of its triangle and of the rank. -/
theorem maximal_cancel {τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {f : Wd m → Wd m} {d : Dec10 m}
    (h : d.Holds n τ δ Rel f k A B) : MaxCancel A B d.X := by
  obtain ⟨_,ea,eb,red,_⟩ := h
  rw [List.append_assoc] at eb
  refine ⟨⟨_,ea.symm⟩,⟨_,eb.symm⟩,?_⟩
  intro G left right
  have rg : FreeGroup.IsReduced ((d.A'++d.D₁)++(d.D₂++d.B')) := by
    rw [← red]
    exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem
  have inv := S71d.invRev_suffix_of_prefix right
  rw [FreeGroup.invRev_invRev] at inv
  exact S71d.cancel_bound ea eb rg left inv

theorem old_maximal_cancel (T : TowerFull m n 10 0 (k : ℕ∞))
    (ha : A ∈ T.Can k) (hb : B ∈ T.Can k) :
    MaxCancel A B (T.dec k A B).X :=
  maximal_cancel (T.ih10 _ le_rfl _ _ ha hb)

/-- In the word entering the triangle, remove exactly the old
cancellation from both factors. -/
theorem reduce_after_cancel {τ δ : ℕ} {Rel : ℕ → Set (Wd m)} {f : Wd m → Wd m} {d : Dec10 m}
    (h : d.Holds n τ δ Rel f k A B) :
    FreeGroup.reduce (A++B) = A.take (A.length-d.X.length) ++ B.drop d.X.length := by
  obtain ⟨_,ea,eb,red,_⟩ := h
  rw [List.append_assoc] at eb
  have a : A.take (A.length-d.X.length) = d.A'++d.D₁ := by
    rw [ea,List.length_append,Nat.add_sub_cancel,List.take_left]
  have b : B.drop d.X.length = d.D₂++d.B' := by
    rw [eb,← FreeGroup.invRev_length (L₁:=d.X),List.drop_left]
  rw [a,b,red]

/-- It suffices to produce a middle inherited from the two surviving
parts of the old reduction. This avoids quantifying over cancellations
when applying the criterion. -/
theorem middle_iff_old (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (ha : A ∈ T.Can k) (hb : B ∈ T.Can k) :
    Middle T D A B ↔ ∃ P M Q, D.can (A++B) = P++M++Q ∧
      P <+: (T.dec k A B).A'++(T.dec k A B).D₁ ∧
      Q <:+ (T.dec k A B).D₂++(T.dec k A B).B' ∧
      FreeMod n (setData T D).Rel 10 (k+1) M := by
  let d := T.dec k A B
  have old : d.Holds n 10 0 T.Rel (T.can k) k A B := T.ih10 _ le_rfl _ _ ha hb
  obtain ⟨suf,pre,largest⟩ := maximal_cancel old
  obtain ⟨_,ea,eb,_⟩ := old
  rw [List.append_assoc] at eb
  have p : d.A'++d.D₁ <+: A := ⟨_,ea.symm⟩
  have q : d.D₂++d.B' <:+ B := ⟨_,eb.symm⟩
  have la := congrArg List.length ea
  have lb := congrArg List.length eb
  rw [List.length_append] at la
  rw [List.length_append,FreeGroup.invRev_length] at lb
  constructor
  · rintro ⟨P,M,Q,e,l,r,fr,bound⟩
    have := bound _ suf pre
    exact ⟨P,M,Q,e,List.prefix_of_prefix_length_le l p (by change P.length ≤ (d.A'++d.D₁).length; omega),
      List.suffix_of_suffix_length_le r q (by change Q.length ≤ (d.D₂++d.B').length; omega),fr⟩
  · rintro ⟨P,M,Q,e,l,r,fr⟩
    change P <+: d.A'++d.D₁ at l
    change Q <:+ d.D₂++d.B' at r
    refine ⟨P,M,Q,e,l.trans p,r.trans q,fr,?_⟩
    intro G lg rg
    have := largest _ lg rg
    have := l.length_le
    have := r.length_le
    omega

theorem MaxCancel.prefix (h : MaxCancel (invRev A) C F) :
    invRev F <+: A ∧ invRev F <+: C ∧
    ∀ U, U <+: A → U <+: C → U.length ≤ (invRev F).length := by
  have a := prefix_invRev_of_suffix h.1
  rw [FreeGroup.invRev_invRev] at a
  refine ⟨a,h.2.1,?_⟩
  intro U left right
  simpa only [FreeGroup.invRev_length] using
    h.2.2 _ (S71d.invRev_suffix_of_prefix left) (by rw [FreeGroup.invRev_invRev];exact right)

theorem MaxCancel.suffix (h : MaxCancel B (invRev C) F) :
    F <:+ B ∧ F <:+ C ∧ ∀ U, U <:+ B → U <:+ C → U.length ≤ F.length := by
  have a := S71d.invRev_suffix_of_prefix h.2.1
  rw [FreeGroup.invRev_invRev,FreeGroup.invRev_invRev] at a
  exact ⟨h.1,a,fun U left right => h.2.2 U left (prefix_invRev_of_suffix right)⟩

theorem Basic.reverse_mem (c : Basic T D) (ha : A ∈ D.Can) : invRev A ∈ D.Can := by
  have h := S71d.can_mem_D T D c.can_ext c.ih1 (invRev A)
  rwa [c.ih7,c.ih6 _ ha] at h

theorem Basic.product_cycle (c : Basic T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (e : D.can (A++B) = C) :
    C ∈ D.Can ∧ D.can (C++invRev B) = A ∧ D.can (invRev A++C) = B := by
  have hc : C ∈ D.Can := e ▸ S71d.can_mem_D T D c.can_ext c.ih1 (A++B)
  have rel := (c.ih8 (A++B) C).mpr (e.trans (c.ih6 _ hc).symm)
  rw [← FreeGroup.mul_mk] at rel
  refine ⟨hc,((c.ih8 _ _).mp ?_).trans (c.ih6 _ ha),((c.ih8 _ _).mp ?_).trans (c.ih6 _ hb)⟩
  · rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    exact S71d.grp_right _ _ _ _ rel
  · rw [← FreeGroup.mul_mk,← FreeGroup.inv_mk]
    exact S71d.grp_left _ _ _ _ rel

private theorem free_seg {Rel : ℕ → Set (Wd m)} {i j : ℕ}
    (e : C = P++M++Q) (fr : FreeMod n Rel 10 k M)
    (lo : i < j → P.length ≤ i) (hi : i < j → j + Q.length ≤ C.length) :
    FreeMod n Rel 10 k (seg C i j) := by
  apply fr.infix
  by_cases h : i < j
  · have eq : seg C P.length (C.length-Q.length) = M := by rw [e,seg_mid]
    rw [← eq]
    exact seg_sub C (lo h) (Nat.le_sub_of_add_le (hi h))
  · have empty : seg C i j = [] := by
      unfold seg
      exact List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [empty]
    exact List.nil_infix

private theorem tail_eq {v : ℕ} (y : Q <:+ B) (z : Q <:+ C) (le : v ≤ Q.length) :
    B.drop (B.length-v) = C.drop (C.length-v) := by
  have a := y.length_le
  have b := z.length_le
  have eq := congrArg (List.drop (Q.length-v)) ((suf_drop y).trans (suf_drop z).symm)
  rw [List.drop_drop,List.drop_drop,
    show B.length-Q.length+(Q.length-v) = B.length-v by omega,
    show C.length-Q.length+(Q.length-v) = C.length-v by omega] at eq
  exact eq

/-- Only the three local instances of the middle condition are needed.
The cancellation in the output is exactly the cancellation at rank k. -/
theorem Basic.three_at (c : Basic T D) (ha : A ∈ D.Can) (hb : B ∈ D.Can)
    (out : D.can (A++B) = C) (mC : Middle T D A B)
    (mA : Middle T D C (invRev B)) (mB : Middle T D (invRev A) C) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B ∧
      d.X = (T.dec k A B).X := by
  obtain ⟨hc,ea,eb⟩ := c.product_cycle ha hb out
  obtain ⟨P,M,Q,e,pA,qB,fM,bd⟩ := mC
  obtain ⟨P₁,M₁,Q₁,e₁,p₁C,q₁iB,f₁,_⟩ := mA
  obtain ⟨P₂,M₂,Q₂,e₂,p₂iA,q₂C,f₂,bd₂⟩ := mB
  rw [out] at e
  rw [ea] at e₁
  rw [eb] at e₂
  have pC : P <+: C := ⟨M++Q,by rw [e,List.append_assoc]⟩
  have qC : Q <:+ C := ⟨P++M,e.symm⟩
  have p₁A : P₁ <+: A := ⟨M₁++Q₁,by rw [e₁,List.append_assoc]⟩
  have q₁A : Q₁ <:+ A := ⟨P₁++M₁,e₁.symm⟩
  have p₂B : P₂ <+: B := ⟨M₂++Q₂,by rw [e₂,List.append_assoc]⟩
  have q₂B : Q₂ <:+ B := ⟨P₂++M₂,e₂.symm⟩
  let X := (T.dec k A B).X
  have old := T.ih10 k le_rfl A B (c.ih2 ha) (c.ih2 hb)
  have hx : MaxCancel A B X := maximal_cancel old
  have red : FreeGroup.reduce (A++B) = A.take (A.length-X.length) ++ B.drop X.length :=
    reduce_after_cancel old
  obtain ⟨U,uA,uC,longL⟩ : ∃ U, U <+: A ∧ U <+: C ∧
      ∀ W, W <+: A → W <+: C → W.length ≤ U.length :=
    ⟨_,(old_maximal_cancel T (c.ih2 (c.reverse_mem ha)) (c.ih2 hc)).prefix⟩
  obtain ⟨V,vB,vC,longR⟩ : ∃ V, V <:+ B ∧ V <:+ C ∧
      ∀ W, W <:+ B → W <:+ C → W.length ≤ V.length :=
    ⟨_,(old_maximal_cancel T (c.ih2 hb) (c.ih2 (c.reverse_mem hc))).suffix⟩
  have pU := longL _ pA pC
  have p₁U := longL _ p₁A p₁C
  have qV := longR _ qB qC
  have q₂V := longR _ q₂B q₂C
  obtain ⟨pa,qb⟩ := bd _ hx.1 hx.2.1
  have q₁X := hx.2.2 Q₁ q₁A (by
    simpa only [FreeGroup.invRev_invRev] using prefix_invRev_of_suffix q₁iB)
  have p₂X : P₂.length ≤ X.length := by
    simpa only [FreeGroup.invRev_length] using hx.2.2 (invRev P₂)
      (by simpa only [FreeGroup.invRev_invRev] using S71d.invRev_suffix_of_prefix p₂iA)
      (by rw [FreeGroup.invRev_invRev]; exact p₂B)
  have q₂U : Q₂.length + U.length ≤ C.length := by
    simpa only [FreeGroup.invRev_length] using (bd₂ (invRev U)
      (S71d.invRev_suffix_of_prefix uA) (by rw [FreeGroup.invRev_invRev]; exact uC)).2
  let u := min U.length (A.length-X.length)
  let v := min V.length (min (B.length-X.length) (C.length-u))
  have hu : u ≤ A.length-X.length := min_le_right _ _
  have hu' : u ≤ U.length := min_le_left _ _
  have hv : X.length ≤ B.length-v := by unfold v; omega
  have hw : u ≤ C.length-v := by unfold v; omega
  have a := S71d.take_congr_le ((pre_take uA).trans (pre_take uC).symm) hu'
  have b := tail_eq vB vC (show v ≤ V.length from min_le_left _ _)
  let D₁ := seg A u (A.length-X.length)
  let D₂ := seg B X.length (B.length-v)
  let D₃ := seg C u (C.length-v)
  let L := C.take u
  let R := C.drop (C.length-v)
  -- A side either lies inside the appropriate middle or is empty.
  have hd₁ : FreeMod n (setData T D).Rel 10 (k+1) D₁ :=
    free_seg e₁ f₁ (by unfold u; omega) (by omega)
  have hd₂ : FreeMod n (setData T D).Rel 10 (k+1) D₂ :=
    free_seg e₂ f₂ (by omega) (by unfold v; omega)
  have hd₃ : FreeMod n (setData T D).Rel 10 (k+1) D₃ :=
    free_seg e fM (by unfold u; omega) (by unfold v; omega)
  have ar : A = L++D₁++X := by
    have z := split3 A hu
    rw [a,suf_drop hx.1] at z
    exact z
  have br : B = invRev X++D₂++R := by
    have z := split3 B hv
    have eq := pre_take hx.2.1
    rw [FreeGroup.invRev_length] at eq
    rw [eq,b] at z
    exact z
  have cr : C = L++D₃++R := split3 C hw
  have red' : FreeGroup.reduce (A++B) = (L++D₁)++(D₂++R) := by
    rw [red,← S71d.take_seg A hu,← S71d.seg_drop B hv,a,b]
  have relation := (c.ih8 (A++B) C).mpr (out.trans (c.ih6 _ hc).symm)
  rw [ar,br,cr] at relation
  simp only [← FreeGroup.mul_mk,← FreeGroup.inv_mk] at relation
  have final := S71d.tri_rel _ _ _ _ _ _ _ relation
  exact ⟨⟨L,D₁,D₂,D₃,R,X⟩,⟨⟨hd₁,hd₂,hd₃,final⟩,ar,br,red',out.trans cr⟩,rfl⟩

/-- Lemma atri:three, giving the IH10 witness from the middle condition. -/
theorem Basic.three (c : Basic T D)
    (h : ∀ A B, A ∈ D.Can → B ∈ D.Can → Middle T D A B)
    (ha : A ∈ D.Can) (hb : B ∈ D.Can) :
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T D).Rel D.can (k+1) A B := by
  have hc := (c.product_cycle ha hb rfl).1
  obtain ⟨d,hd,_⟩ := c.three_at ha hb rfl (h _ _ ha hb)
    (h _ _ hc (c.reverse_mem hb)) (h _ _ (c.reverse_mem ha) hc)
  exact ⟨d,hd⟩

end Burnside253.Paths.Hub
