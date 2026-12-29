-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Track

/-! A second turn multiplies the class on the left or on the right,
even if one of the readings is too short for the two-place input lemma. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k N i j r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B C E : Config m} {p : ℕ → ℕ} {F : Roots (Fin m × Bool)} {hn : 1 ≤ n}
variable {s : Finset ℕ} {X Y : Config m}

theorem Front.take11 {U V : Wd m} {I J : Span} {q d : ℕ}
    (h : Front q d U V I J) (_room : 6*q+d ≤ I.width) :
    U.take (I.start+10*q) = V.take (J.start+10*q) := h.full

theorem Valid.leftRoom (h : Valid T hn N p s A) (hi : On N i)
    (no : j ∉ s) (_lt : i < j) : 6*p i + cost i j (p i) ≤ (A.s i).width := by
  unfold cost
  split
  · next eq => have := h.beside hi no (.inl eq); omega
  · have := (h.bar i hi).1;omega

theorem Valid.rightRoom (h : Valid T hn N p s A) (hj : On N j)
    (no : i ∉ s) (_lt : i < j) : 6*p j + cost i j (p j) ≤ (A.s j).width := by
  unfold cost
  split
  · next eq => have := h.beside hj no (.inr eq); omega
  · have := (h.bar j hj).1;omega

theorem multiplier {U V W Z : Wd m} {I I' J J' : Span} {q : ℕ}
    (l : Square.Side T D q U V I I') (l' : Square.Side T D q W Z J J')
    (st : I.start = J.start) (pre : U.take (I.start+10*q) = W.take (J.start+10*q)) :
    T.toTower.cls k Z = T.toTower.cls k V * (T.toTower.cls k U)⁻¹ * T.toTower.cls k W := by
  obtain ⟨L,a,R,b,S,_,_,_,h,g,pa,rfl,rfl,l,_,_,_⟩ := l
  obtain ⟨L',a',R',b',S',_,_,_,h',g',pa',rfl,rfl,l',_,_,_⟩ := l'
  have ub := h.large
  have ub' := h'.large
  rw [l,l',List.append_assoc,List.append_assoc,List.take_length_add_append,
    List.take_length_add_append,List.take_append_of_le_length (by omega),
    List.take_append_of_le_length (by omega)] at pre
  obtain ⟨rfl,same⟩ := List.append_inj pre (by omega)
  have per := Square.same_period_prefix h.pos h.eq h'.eq pa.symm pa'.symm (by omega) same
  have eq := h.eq.trans ((congrArg (fun z => (List.replicate n z).flatten) per).trans h'.eq.symm)
  rw [← g.result,← g'.result,Diamond.leftClass T L a R S,Diamond.leftClass T L a' R' S',eq]
  group

theorem Step.outside (ha : Valid T hn N p s A)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j) :
    X.w = Y.w ∧
    T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w ∧
    (B.s i).start = (Y.s i).start ∧ C.w.length-(C.s j).stop = X.w.length-(X.s j).stop := by
  have f := r.left i hi lt
  have b := l.right j hj lt
  unfold Back at b
  have fp := f.take11 (ha.leftRoom hi nj lt)
  have bp := b.take11 (ha.rightRoom hj ni lt)
  have ex := multiplier (r.side.mirror sel) (r'.side.mirror sel) b.same bp
  simp only [T.toTower.cls_invRev,inv_inv] at ex
  have ex' := congrArg Inv.inv ex
  simp only [mul_inv_rev,inv_inv] at ex'
  rw [← mul_assoc] at ex'
  have ey := multiplier l.side l'.side f.same fp
  have w := (T.toTower.cls_eq_iff le_rfl).mp (ex'.trans ey.symm)
  rw [T.ih6 k le_rfl _ r'.side.can,T.ih6 k le_rfl _ l'.side.can] at w
  exact ⟨w,ex',l.side.fixed_start10 l'.side sel f.same fp,
    (r.side.mirror sel).fixed_start10 (r'.side.mirror sel) sel b.same bp⟩

theorem Ordered.by_start (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (hr : On N r) (st : (X.s r).start = (Y.s r).start) : X.s r = Y.s r := by
  have h := hx.bar r hr
  rw [eq] at h
  exact (h.inject (hy.bar r hr) st).1

theorem Ordered.by_end (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (hr : On N r) (st : X.w.length-(X.s r).stop = Y.w.length-(Y.s r).stop) : X.s r = Y.s r := by
  have h := hx.bar r hr
  rw [eq] at h st
  exact h.ends (hy.bar r hr) st

theorem Ordered.ext (hx : Ordered F N p X) (hy : Ordered F N p Y) (eq : X.w = Y.w)
    (on : ∀ r, On N r → X.s r = Y.s r) : X = Y := by
  have es : X.s = Y.s := by
    funext t
    by_cases ht : On N t
    · exact on t ht
    · rw [hx.off t ht,hy.off t ht]
  cases X;cases Y;simp_all

theorem Step.unique (l : Step T D hn N p i A B) (g : Step T D hn N p i A C)
    (sel : D.Rel = Selection.nextRel T k)
    (hb : Ordered (nextRoots T hn) N p B) (hc : Ordered (nextRoots T hn) N p C) :
    B = C := by
  have f := multiplier l.side g.side rfl rfl
  rw [mul_assoc,inv_mul_cancel,mul_one] at f
  have w := (T.toTower.cls_eq_iff le_rfl).mp f.symm
  rw [T.ih6 k le_rfl _ l.side.can,T.ih6 k le_rfl _ g.side.can] at w
  apply hb.ext hc w
  intro t ht
  rcases lt_trichotomy t i with lt|rfl|gt
  · exact hb.by_start hc w ht ((l.left t ht lt).same.symm.trans (g.left t ht lt).same)
  · exact hb.by_start hc w ht (l.side.fixed_start10 g.side sel rfl rfl)
  · exact hb.by_end hc w ht ((Front.same (l.right t ht gt)).symm.trans (Front.same (g.right t ht gt)))

theorem Step.join (ha : Valid T hn N p s A)
    (hx : Ordered (nextRoots T hn) N p X) (hy : Ordered (nextRoots T hn) N p Y)
    (l : Step T D hn N p i A B) (r : Step T D hn N p j A C)
    (r' : Step T D hn N p j B X) (l' : Step T D hn N p i C Y)
    (sel : D.Rel = Selection.nextRel T k) (hi : On N i) (hj : On N j)
    (ni : i ∉ s) (nj : j ∉ s) (lt : i < j)
    (middle : ∀ t, On N t → i < t → t < j →
      T.toTower.cls k X.w = T.toTower.cls k B.w * (T.toTower.cls k A.w)⁻¹ * T.toTower.cls k C.w →
      T.toTower.cls k Y.w = T.toTower.cls k X.w → X.s t = Y.s t) : X = Y := by
  obtain ⟨eq,mul,fl,fr⟩ := Step.outside ha l r r' l' sel hi hj ni nj lt
  apply hx.ext hy eq
  intro t ht
  rcases lt_trichotomy t i with low|e|gt
  · apply hx.by_start hy eq ht
    rw [← (r'.left t ht (by omega)).same,← (l'.left t ht low).same,
      ← (l.left t ht low).same,← (r.left t ht (by omega)).same]
  · subst t
    exact hx.by_start hy eq ht ((r'.left i hi lt).same.symm.trans fl)
  rcases lt_trichotomy t j with low|e|high
  · exact middle t ht gt low mul (by rw [eq])
  · subst t
    exact hx.by_end hy eq ht (fr.symm.trans (Front.same (l'.right j hj lt)))
  · apply hx.by_end hy eq ht
    exact (Front.same (r'.right t ht high)).symm.trans
      ((Front.same (l.right t ht gt)).symm.trans
        ((Front.same (r.right t ht high)).trans (Front.same (l'.right t ht gt))))

end Burnside253.Paths.Track
