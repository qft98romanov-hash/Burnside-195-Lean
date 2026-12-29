-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Extension

/-! Reverse the turn at the specified maximal extension. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R U S X G Y : Wd m}

/-- Carry the phase at V back to the start of the maximal extension. -/
theorem phase_at_start (hn : 1 ≤ n) (ha : Selection.Root T k a)
    (g : FracPower a (P++V++Q)) (room : (P++V++Q).length ≤ n*a.length)
    (pv : V <+: (List.replicate n b).flatten) (hb : Selection.Root T k b)
    (len : 11*b.length ≤ V.length) :
    ∃ c W, Selection.Root T k c ∧ c.length = a.length ∧
      (P++V++Q)++W = (List.replicate n c).flatten ∧
      V++Q++W++P = (List.replicate n b).flatten := by
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot ha.prim.length_pos g
  have hc := ha.rotate hn le_rfl j
  have pre' : P++V++Q <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate];exact room
  obtain ⟨W,hw⟩ := pre'
  have rot : V++Q++W++P = (List.replicate n ((a.rotate j).rotate P.length)).flatten := by
    rw [← L515.pow_rotate hc.prim.length_pos n P.length,← hw,
      List.append_assoc P V Q,List.append_assoc P (V++Q) W,List.rotate_append_length_eq]
  have e := coincident hb (hc.rotate hn le_rfl P.length) pv
    (by rw [← rot];exact ⟨Q++W++P,by simp [List.append_assoc]⟩) len
  exact ⟨_,W,hc,List.length_rotate _ _,hw,by rw [e,rot]⟩

theorem Ready.reverse_at (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k)
    (g : Corresponds T D L R S X G Y) (room : G.length ≤ n*a.length) :
    ∃ c W, Selection.Root T k c ∧ c.length = a.length ∧
      G++W = (List.replicate n c).flatten ∧
      T.can k (X++FreeGroup.invRev W++Y) = L++U++R := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,_,_,len,fg⟩ := h.margins sel cut hp hq hm
  have ri := h.root.inverse le_rfl
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,
      FreeGroup.invRev_append,cut.hv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have pv : V <+: (List.replicate n b).flatten := by
    rw [bpow]; exact ⟨e₁++FreeGroup.invRev U++d₂, by simp [List.append_assoc]⟩
  obtain ⟨c,W,rc,pc,hw,rot⟩ := phase_at_start h.pos ri fg
    (by rwa [FreeGroup.invRev_length]) pv (ri.rotate h.pos le_rfl d₂.length)
    (by simpa [b] using len)
  refine ⟨c,W,rc,pc.trans FreeGroup.invRev_length,hw,?_⟩
  let T' := setData T D
  have ed := T'.toTower.triAt_cls (i:=k) cut.triD
  have ee := T'.toTower.triAt_cls (i:=k) cut.triE
  rw [← based_eq T X P V Q W Y,← hp,← hq,rot,bpow]
  have target := T.ih6 k le_rfl _ h.can
  apply Eq.trans _ target
  rw [← setData_can_of_le T D le_rfl]
  apply (T'.toTower.cls_eq_iff le_rfl).mp
  rw [cut.hL,cut.hR]
  simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
  group


/-- The reverse move exists without any upper bound on G, if performed
at the start of the surviving segment. -/
theorem Ready.reverse_insertion (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    Insertion T (n-22) (X++G++Y) (L++U++R) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,_,_,len,_⟩ := h.margins sel cut hp hq hm
  have ri := h.root.inverse le_rfl
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,
      FreeGroup.invRev_append,cut.hv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  refine ⟨L'++d₃,V,e₃++R',b,by rw [hp,hq];simp [List.append_assoc],
    ri.rotate h.pos le_rfl d₂.length,?_,?_,?_⟩
  · rw [bpow];exact ⟨e₁++FreeGroup.invRev U++d₂, by simp [List.append_assoc]⟩
  · simp only [b,List.length_rotate,FreeGroup.invRev_length]
    have := Nat.mul_le_mul_right a.length (show n-(n-22) ≤ 22 by omega)
    omega
  · let T' := setData T D
    have ed := T'.toTower.triAt_cls (i:=k) cut.triD
    have ee := T'.toTower.triAt_cls (i:=k) cut.triE
    rw [bpow]
    apply Eq.trans _ (T.ih6 k le_rfl _ h.can)
    rw [← setData_can_of_le T D le_rfl]
    apply (T'.toTower.cls_eq_iff le_rfl).mp
    rw [cut.hL,cut.hR]
    simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
    group

theorem Ready.left_change (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ y z l c d, y.p = a.length ∧
      LeftChange (nextRoots T h.pos).family (L++U++R) (X++G++Y) y z
        L.length (L.length+U.length) l c d ∧
      Run (X++G++Y) z X.length (X.length+G.length) := by
  have ax := selected_axioms h.pos sel
  have ha := (at_root sel h.pos).mpr h.root
  have e := nextRoots_ctx T D h.pos sel
  obtain ⟨y,hy,py,ry⟩ := run_of_maxOcc e h.maximal ha
    ⟨n,(show U <+: _ from ⟨S,h.eq⟩).isInfix⟩
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨_,_,lp,_,len,fg⟩ := h.margins sel cut hp hq hm
  obtain ⟨z,hz,pz,rz⟩ := run_of_maxOcc e hm ((at_root sel h.pos).mpr (h.root.inverse le_rfl)) fg
  rw [FreeGroup.invRev_length] at pz
  have hd : Sec72.Free (nextRoots T h.pos).set 10 d₁ := by
    rw [e]; exact ax.side_runs d₁ ⟨_,_,_,cut.triD,.inl rfl⟩
  have hd' : Sec72.Free (nextRoots T h.pos).set 10 d₃ := by
    rw [e]; exact ax.side_runs d₃ ⟨_,_,_,cut.triD,.inr (.inr rfl)⟩
  have w : X++(P++V++Q)++Y = L'++d₃++(V++Q++Y) := by
    rw [hp];simp only [List.append_assoc]
  have pl := congrArg List.length hp
  simp only [List.length_append] at pl rz
  refine ⟨y,z,L'.length,L'.length+d₃.length,L'.length+d₃.length+V.length,py,
    ⟨ry,rz.restrict (by omega) (by omega) (by omega),hy,hz,py.trans pz.symm,
      ?_,by omega,?_,?_,?_,by omega,?_⟩,by simpa only [List.length_append] using rz⟩
  · rw [cut.hL,List.length_append]; omega
  · intro i hi
    rw [w,cut.hL]
    simp only [List.append_assoc,List.getElem?_append_left hi]
  · simp only [cut.hL,List.length_append,List.append_assoc (L'++d₁)]
    exact side_of_free _ hd _ _
  · rw [w];exact side_of_free _ hd' _ _
  · intro t ht rd
    have := (rz.contains rd (by omega) (by omega)).1
    omega

end Burnside253.Paths
