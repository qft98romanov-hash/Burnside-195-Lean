-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Isolated

namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a b L P V Q R U S X G Y : Wd m}

theorem Ready.left_change_plus (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ y z l c d, y.p = a.length ∧
      LeftChange (nextRoots T h.pos).family (L++U++R) (X++G++Y) y z
        L.length (L.length+U.length) l c d ∧
      Run (X++G++Y) z X.length (X.length+G.length) ∧ X.length ≤ c ∧ c < X.length+10*z.p ∧ d ≤ X.length+G.length := by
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
      ?_,by omega,?_,?_,?_,by omega,?_⟩,by simpa only [List.length_append] using rz,?_⟩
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
  · simp only [List.length_append]; omega

open FreeGroup (invRev)
theorem reverse_occ (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k)
    (h : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R) :
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (invRev R) (invRev U) (invRev L) := by
  have t := (selected_axioms hn sel).maxOcc_winv h
  change ((setData T D).toTower.ctxS (k+1) 10).MaxOcc (winv TowerGlue.linv R)
    (winv TowerGlue.linv U) (winv TowerGlue.linv L) at t
  simpa only [TowerGlue.winv_linv] using t

theorem Ready.mirror_edge (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) :
    Ready T D (invRev R) (invRev U) (invRev L) ((invRev a).rotate S.length) (invRev S) := by
  have ri := h.root.inverse le_rfl
  refine ⟨?_,ri.rotate h.pos le_rfl _,reverse_occ h.pos sel h.maximal,?_,?_,?_⟩
  · simpa only [FreeGroup.invRev_append,List.append_assoc] using T.invRev_mem_can le_rfl h.can
  · rw [← L515.pow_rotate ri.prim.length_pos,← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,
      ← FreeGroup.invRev_length (L₁:=S),List.rotate_append_length_eq]
  · simpa only [List.length_rotate,FreeGroup.invRev_length] using h.large
  · simpa only [List.length_rotate,FreeGroup.invRev_length] using h.room

theorem Corresponds.mirror_edge (h : Corresponds T D L R S X G Y)
    (hn : 1 ≤ n) (sel : D.Rel = Selection.nextRel T k) :
    Corresponds T D (invRev R) (invRev L) (invRev S) (invRev Y) (invRev G) (invRev X) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V',e₁,e₂,e₃,R',P',Q',cut,hp,hq,rfl⟩ := h
  refine ⟨reverse_occ hn sel hm,invRev R',invRev e₂,invRev e₁,invRev e₃,
    invRev V',invRev d₂,invRev d₁,invRev d₃,invRev L',invRev Q',invRev P',?_,?_,?_,?_⟩
  · refine ⟨by rw [cut.hR,FreeGroup.invRev_append],by rw [cut.hL,FreeGroup.invRev_append],
      by rw [cut.hv]; simp only [FreeGroup.invRev_append,List.append_assoc],?_,?_,?_,?_⟩
    · have e := cut.hres
      change (setData T D).can k _ = _ at e ⊢
      rw [setData_can_of_le T D le_rfl] at e ⊢
      have hh := congrArg invRev e
      rw [← T.ih7 k le_rfl] at hh
      simpa only [FreeGroup.invRev_append,List.append_assoc] using hh
    · intro bad
      apply cut.hne
      simpa using congrArg invRev bad
    · exact (setData T D).toTower.tri_invRev (i:=k) (by simp) cut.triE
    · exact (setData T D).toTower.tri_invRev (i:=k) (by simp) cut.triD
  · simpa only [FreeGroup.invRev_append] using congrArg invRev hq
  · simpa only [FreeGroup.invRev_append] using congrArg invRev hp
  · simp only [FreeGroup.invRev_append,List.append_assoc]
end Burnside253.Paths
