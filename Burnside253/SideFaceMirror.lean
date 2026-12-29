-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceRigid
import Burnside253.ClearArmRight

/-! Reflection exchanges the two half-states. Both length equalities
and the outside blocking letters are retained. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open FreeGroup (invRev)
open Square (Bar Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
variable {m n k N i j c w s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D : RankData m} {p q : ℕ → ℕ} {O Y Z H : Config m} {x y : State}

private theorem face_rev_take (W : Wd m) (u : ℕ) :
    (invRev W).take (W.length-u) = invRev (W.drop u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.take_left]

private theorem face_rev_drop (W : Wd m) (u : ℕ) :
    (invRev W).drop (W.length-u) = invRev (W.take u) := by
  have eq := congrArg invRev (List.take_append_drop u W)
  rw [FreeGroup.invRev_append] at eq
  have len : (invRev (W.drop u)).length = W.length-u := by
    rw [FreeGroup.invRev_length,List.length_drop]
  rw [← eq,← len,List.drop_left]

theorem ClearCopy.mirror {F : Roots (Fin m × Bool)}
    (cp : ClearCopy O Y (active N x) j c w s) (ord : Ordered F N p O)
    (base : Reflected N p q O H) (word : Z.w = invRev Y.w)
    (bits : ∀ i, On N i → y (N+1-i) = x i) (hj : j ≤ N) :
    ClearCopy H Z (active N y) (N-j) (Y.w.length-(c+w)) w (O.w.length-(s+w)) := by
  have yp := cp.pos
  have op := cp.oldPos
  have yb := cp.bound
  have ob := cp.oldBound
  have yl : Z.w.length = Y.w.length := by rw [word,FreeGroup.invRev_length]
  have ol : H.w.length = O.w.length := by rw [base.word,FreeGroup.invRev_length]
  have fw (i : ℕ) (hi : i ∈ active N x) : N+1-i ∈ active N y := by
    obtain ⟨on,b⟩ := mem_active.mp hi
    exact mem_active.mpr ⟨on.reverse,(bits _ on).trans b⟩
  have bw (i : ℕ) (hi : i ∈ active N y) : N+1-i ∈ active N x := by
    obtain ⟨on,b⟩ := mem_active.mp hi
    refine mem_active.mpr ⟨on.reverse,?_⟩
    rw [←bits _ on.reverse,show N+1-(N+1-i)=i by have := on.2;omega]
    exact b
  have front (h : ∀ i ∈ active N y, N-j < i) : ∀ i ∈ active N x, i ≤ j := by
    intro i hi
    have := h _ (fw i hi)
    omega
  have back (h : ∀ i ∈ active N y, i ≤ N-j) : ∀ i ∈ active N x, j < i := by
    intro i hi
    have := h _ (fw i hi)
    omega
  refine ⟨by omega,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    have eq := cp.letter (w+1-t) (by omega)
    rw [word,base.word]
    unfold invRev
    rw [List.getElem?_reverse (by rw [List.length_map];omega),
      List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
      List.length_map,List.length_map,
      show Y.w.length-1-(Y.w.length-(c+w)-1+t)=c-1+(w+1-t) by omega,
      show O.w.length-1-(O.w.length-(s+w)-1+t)=s-1+(w+1-t) by omega,eq]
  · intro i hi le
    have on := (mem_active.mp hi).1
    have e := base.stop on.reverse (ord.bar _ on.reverse).bound
    rw [show N+1-(N+1-i)=i by have := on.2;omega] at e
    have := cp.right _ (bw i hi) (by omega)
    omega
  · intro i hi lt
    have on := (mem_active.mp hi).1
    have e := base.start on.reverse
    rw [show N+1-(N+1-i)=i by have := on.2;omega] at e
    have := cp.left _ (bw i hi) (by omega)
    omega
  · intro h
    have := cp.last (front h)
    omega
  · intro h
    have := cp.first (back h)
    omega
  · intro h
    rw [word,base.word,
      show Y.w.length-(c+w)+w+1 = Y.w.length-(c-1) by omega,
      show O.w.length-(s+w)+w+1 = O.w.length-(s-1) by omega,
      face_rev_take,face_rev_take,cp.suffix_same (front h)]
  · intro h
    rw [word,base.word,
      show Y.w.length-(c+w)-1 = Y.w.length-(c+w+1) by omega,
      show O.w.length-(s+w)-1 = O.w.length-(s+w+1) by omega,
      face_rev_drop,face_rev_drop,cp.prefix_same (back h)]

theorem StrongCopy.mirror {g : Cube T D one N p O}
    (cp : StrongCopy g x j c w s) (f : Cube T D one N q H) (base : Reflected N p q O H)
    (bits : ∀ i, On N i → y (N+1-i) = x i) (hj : j ≤ N) :
    StrongCopy f y (N-j) ((g.v x).w.length-(c+w)) w (O.w.length-(s+w)) := by
  have all := (g.reflect_from f base bits).word
  have l : (f.v (beforeIndex y (N-j))).w = invRev (g.v (fromIndex x (j+1))).w := by
    refine (g.reflect_from f base ?_).word
    intro i hi
    have := hi.2
    simp only [beforeIndex,fromIndex,bits _ hi,show N+1-i ≤ N-j ↔ j+1 ≤ i by omega]
  have r : (f.v (fromIndex y (N-j+1))).w = invRev (g.v (beforeIndex x j)).w := by
    refine (g.reflect_from f base ?_).word
    intro i hi
    have := hi.2
    simp only [beforeIndex,fromIndex,bits _ hi,show N-j+1 ≤ N+1-i ↔ i ≤ j by omega]
  have ob := cp.oldBound
  have yb := cp.bound
  refine ⟨cp.toClearCopy.mirror (g.reach x).clear_old base all bits hj,?_,?_⟩
  · rw [l,base.word,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := cp.shiftR
    omega
  · rw [all,r,FreeGroup.invRev_length,FreeGroup.invRev_length]
    have := cp.shiftL
    omega

theorem Records.mirror_strong {g : Cube T (withRoots T) one N p O} {A : Chain}
    (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 229 ≤ n) (cp : StrongCopy g (Incoming.solve A n) j c w s) (hj : j ≤ N) :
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
