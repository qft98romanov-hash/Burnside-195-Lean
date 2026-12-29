-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFace

/-! Locate both actual right sides of the type-two triangle in one
turn. Its maximal extension beyond the residual is itself ten-free. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {a L P V Q R U S X Y : Wd m}

/-- IH9 in the old word bounds the extension by one of the two
triangle sides that supply its letters. -/
theorem Ready.right_free (h : Ready T D L U R a S) (sel : D.Rel = Selection.nextRel T k)
    {L' d₁ d₂ d₃ e₁ e₂ e₃ R' : Wd m}
    (cut : ((setData T D).toTower.ctxS (k+1) 10).Type2 L R (invRev S) L' d₁ d₂ d₃ V e₁ e₂ e₃ R')
    (hq : e₃++R' = Q++Y) (len : 11*a.length ≤ V.length)
    (fr : FracPower (invRev a) (P++V++Q)) :
    Sec72.Free (nextRoots T h.pos).set 10 Q := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have hc : ((setData T D).toTower.ctxS (k+1) 10).IsCompl a U (invRev S) :=
    ⟨S,h.eq,(TowerGlue.winv_linv _).symm⟩
  have base : d₂++V++(e₁++invRev U) = (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv,List.append_assoc _ e₁]
  obtain ⟨N,_,suff,_⟩ := align h.pos (h.root.inverse le_rfl)
    (h.root.inverse le_rfl) base (by rw [FreeGroup.invRev_length];omega) fr
  have l : 10*a.length ≤ U.length := by have := h.large;omega
  have u : U.length < n*a.length := by have := h.room;have := h.root.prim.length_pos;omega
  rw [← TowerGlue.winv_linv a,← TowerGlue.winv_linv U] at suff
  have pref : Q <+: e₃++R' := ⟨Y,hq.symm⟩
  have bound := ax.lemma_4_35_right a ha L U R _ h.ctxCan h.maximal hc l u
    _ _ _ _ _ _ _ _ _ cut Q N pref suff
  rw [nextRoots_ctx T D h.pos sel]
  rcases le_max_iff.mp bound with small|small
  · have sub : Q <+: e₁ := List.prefix_of_prefix_length_le suff
      ((List.prefix_append _ _).trans (List.prefix_append _ _)) small
    exact fun b hb bad => ax.side_runs e₁ ⟨_,_,_,cut.triE,.inl rfl⟩ b hb
      (bad.trans sub.isInfix)
  · have sub : Q <+: e₃ := List.prefix_of_prefix_length_le pref (List.prefix_append _ _) small
    exact fun b hb bad => ax.side_runs e₃ ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩ b hb
      (bad.trans sub.isInfix)

namespace Square

/-- Coordinates in the single turn. The two sides are the actual second
and third sides of a rank triangle. -/
structure FaceCut (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (one : 1 ≤ n) (A B : Wd m) (I J : Span) (p f c π : ℕ) : Prop where
  old : I.stop ≤ π
  cut : f ≤ c
  stop : f ≤ J.stop
  inner : J.start + 11*p ≤ f
  short : J.stop < f + 10*p
  absorbed : Geometry.Side (nextRoots T one).family A I.stop π
  output : Geometry.Side (nextRoots T one).family B f c
  extended : Geometry.Side (nextRoots T one).family B f J.stop
  suffix : B.drop c = A.drop π
  pos : π ≤ A.length
  bound : c ≤ B.length
  sides : ∃ e₁ e₂ e₃,
    ((setData T D).toTower.ctxS (k+1) 10).Tri e₁ e₂ e₃ ∧
    A.drop I.stop = e₂++A.drop π ∧ B.drop f = e₃++A.drop π ∧
    π = I.stop + e₂.length ∧ c = f + e₃.length

variable {A B : Wd m} {I J : Span} {p : ℕ}

theorem Side.face_cut (ed : Square.Side T D p A B I J)
    (sel : D.Rel = Selection.nextRel T k) :
    ∃ f c π, FaceCut T D one A B I J p f c π := by
  obtain ⟨L,U,R,a,S,X,G,Y,h,cor,rfl,rfl,rfl,old,out,size,width⟩ := ed
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := cor
  obtain ⟨_,_,_,limit,live,fr⟩ := h.margins sel cut hp hq hm
  let A₀ := L++U
  let B₀ := X++P++V
  have eqA : L++U++R = A₀++e₂++R' := by rw [cut.hR,List.append_assoc A₀]
  have eqB : X++(P++V++Q)++Y = B₀++e₃++R' := by
    rw [List.append_assoc B₀,hq]
    simp only [B₀,List.append_assoc]
  have eqQ : X++(P++V++Q)++Y = B₀++Q++Y := by simp only [B₀,List.append_assoc]
  have first : I.stop = A₀.length := by rw [Span.stop,old,size];simp [A₀]
  have last : J.stop = B₀.length+Q.length := by
    rw [Span.stop,out,width];simp [B₀,Nat.add_assoc]
  have cA : (L++U++R).drop (A₀.length+e₂.length) = R' := by
    rw [eqA,← List.length_append,List.drop_left]
  have cB : (X++(P++V++Q)++Y).drop (B₀.length+e₃.length) = R' := by
    rw [eqB,← List.length_append,List.drop_left]
  have fe₂ : Sec72.Free (nextRoots T one).set 10 e₂ := by
    rw [nextRoots_ctx T D one sel]
    exact (selected_axioms one sel).side_runs e₂ ⟨_,_,_,cut.triE,.inr (.inl rfl)⟩
  have fe₃ : Sec72.Free (nextRoots T one).set 10 e₃ := by
    rw [nextRoots_ctx T D one sel]
    exact (selected_axioms one sel).side_runs e₃ ⟨_,_,_,cut.triE,.inr (.inr rfl)⟩
  refine ⟨B₀.length,B₀.length+e₃.length,A₀.length+e₂.length,
    ?_,by omega,?_,?_,?_,?_,?_,?_,cB.trans cA.symm,?_,?_,?_⟩
  · rw [first];omega
  · rw [last];omega
  · simp only [out,B₀,List.length_append];omega
  · rw [last];omega
  · rw [eqA,first];exact side_of_free _ fe₂ _ _
  · rw [eqB];exact side_of_free _ fe₃ _ _
  · rw [eqQ,last];exact side_of_free _ (h.right_free sel cut hq live fr) _ _
  · rw [eqA]; simp only [List.length_append]; omega
  · rw [eqB]; simp only [List.length_append]; omega
  · refine ⟨e₁,e₂,e₃,cut.triE,?_,?_,by rw [first],rfl⟩
    · rw [cA,eqA,first,List.append_assoc A₀,List.drop_left]
    · rw [cA,eqB,List.append_assoc B₀,List.drop_left]

end Square
end Burnside253.Paths
