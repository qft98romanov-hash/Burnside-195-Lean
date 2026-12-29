-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Cyclic

/-! A cut inside a 42-period block controls both edges of a normalized word.
All words are literal lists. The proof uses only IH 9 and IH 12 at the old
rank, and the selected roots at the new rank. -/

namespace Burnside253.Inside
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Descent

variable {α : Type} {S : Lines α} {D A L X Y W V P M : List α} {p d k : ℕ}

/-- Reversing the readings does not require any algebra on the alphabet. -/
def mirror (S : Lines α) : Lines α where
  read j U := S.read j U.reverse
  pos := fun h => S.pos h
  sub := fun h e => S.sub h e.reverse
  per := fun h => by simpa using (S.per h).reverse
  overlap := fun a b h => S.overlap a b (by simpa using h)

theorem mirror_thin (h : Thin S k X) : Thin (mirror S) k X.reverse := by
  intro j U r e
  have ex : U.reverse <:+: X := by simpa using e.reverse
  simpa using h (U := U.reverse) r ex

/-- A period and a shared block of p letters determine both extensions. -/
private theorem extend {P A B : List α} (hp : 0 < p) (hv : p ≤ P.length)
    (a : Descent.Periodic p (P++A)) (b : Descent.Periodic p (P++B))
    (l : A.length ≤ B.length) : A <+: B := by
  have eq : ∀ j, j < (P++A).length → (P++A)[j]? = (P++B)[j]? := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      by_cases e : j < P.length
      · rw [List.getElem?_append_left e, List.getElem?_append_left e]
      have hj' : j < (P++B).length := by simp only [List.length_append] at *; omega
      have ha := a (j-p) (by omega)
      have hb := b (j-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ j)] at ha hb
      exact ha.symm.trans ((ih (j-p) (by omega) (by omega)).trans hb)
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem (by simp [l])
  intro j hj ht
  have e := eq (P.length+j) (by rw [List.length_append]; omega)
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (by omega)] at e
  rw [List.getElem_take]
  exact Option.some.inj e

private theorem before {P A B : List α} (hp : 0 < p) (hv : p ≤ P.length)
    (a : S.read p (A++P)) (b : S.read p (B++P))
    (l : A.length ≤ B.length) : A <:+ B := by
  have u := (S.per a).reverse
  have v := (S.per b).reverse
  rw [List.reverse_append] at u v
  exact List.reverse_prefix.mp
    (extend hp (by simpa using hv) u v (by simpa using l))

private theorem cross (hp : 0 < p)
    (hl : 11*p ≤ M.length) (hm : S.read p (A++M)) (hv : M <+: V)
    {R : List α} (hr : R <+: V) (hR : 11*d ≤ R.length) (hx : S.read d (L++R))
    (hL : L <:+ D) (limit : A <:+ D → D.length ≤ A.length) : L <:+ A := by
  let U := V.take (min M.length R.length)
  have u : U <+: M :=
    List.prefix_of_prefix_length_le (List.take_prefix _ _) hv
      (by unfold U;rw [List.length_take];omega)
  have v : U <+: R :=
    List.prefix_of_prefix_length_le (List.take_prefix _ _) hr
      (by unfold U;rw [List.length_take];omega)
  have hv' := hv.length_le
  have hlen : 11 * min p d ≤ U.length := by unfold U; rw [List.length_take]; omega
  have ua : A++U <+: A++M := by
    obtain ⟨T,e⟩ := u
    exact ⟨T, by rw [List.append_assoc,e]⟩
  have ub : L++U <+: L++R := by
    obtain ⟨T,e⟩ := v
    exact ⟨T, by rw [List.append_assoc,e]⟩
  have a := S.sub hm ua.isInfix
  have b := S.sub hx ub.isInfix
  have he := S.overlap (S.sub a List.infix_append_right)
    (S.sub b List.infix_append_right) hlen
  subst d
  apply before hp (by omega) b a
  by_contra! e
  have := limit ((before hp (by omega) a b e.le).trans hL)
  have := hL.length_le
  omega


/-- If a long reading crosses the repaired edge, it already occurred on
the old word. No estimate for the untouched end is needed. -/
theorem left (hk : 21 ≤ k) (ra : Thin S 10 A) (rd : Thin S 10 D)
    (limit : A <:+ D → D.length ≤ A.length) (guard : P <+: A++V)
    (rp : S.read p P) (size : 21*p ≤ P.length)
    (orig : Thin S k (A++V)) : Thin S k (D++V) := by
  have hp := S.pos rp
  have seg : ∃ M, P=A++M ∧ M <+: V := by
    obtain ⟨Q,h⟩ := guard
    rcases List.append_eq_append_iff.mp h with ⟨M,e,_⟩|⟨M,e,f⟩
    · have := ra rp (show P <:+: A from ⟨[],M,e.symm⟩)
      omega
    · exact ⟨M,e,Q,f.symm⟩
  obtain ⟨M,rfl,v⟩ := seg
  have := ra (S.sub rp List.infix_append_left) List.infix_rfl
  rw [List.length_append] at size
  intro d U r e
  have big := Nat.mul_le_mul_right d hk
  rcases List.infix_append_iff.mp e with h|h|⟨L,R,rfl,l,h⟩
  · have := rd r h; omega
  · exact orig r (List.infix_append_of_infix_right h)
  · by_contra! bad
    have le := rd (S.sub r List.infix_append_left) l.isInfix
    rw [List.length_append] at bad
    have ans := cross hp (by omega) rp v h (by omega) r l limit
    obtain ⟨Z,ez⟩ := ans
    obtain ⟨Q,eq⟩ := h
    have hin : L++R <:+: A++V := ⟨Z,Q,by rw [← ez,← eq];simp only [List.append_assoc]⟩
    have := orig r hin
    rw [List.length_append] at this
    omega

theorem right (hk : 21 ≤ k) (ra : Thin S 10 A) (rd : Thin S 10 D)
    (limit : A <+: D → D.length ≤ A.length) (guard : P <:+ V++A)
    (rp : S.read p P) (size : 21*p ≤ P.length)
    (orig : Thin S k (V++A)) : Thin S k (V++D) := by
  have g := List.reverse_prefix.mpr guard
  have o : Thin (mirror S) k (V++A).reverse := mirror_thin orig
  rw [List.reverse_append] at g o
  have r : (mirror S).read p P.reverse := by
    change S.read p P.reverse.reverse
    simpa using rp
  have ans : Thin (mirror S) k (D.reverse++V.reverse) :=
    left hk (mirror_thin ra) (mirror_thin rd)
      (fun h => by simpa using limit (List.reverse_suffix.mp h)) g r
      (by simpa using size) o
  intro d U h e
  have hr : (mirror S).read d U.reverse := by
    change S.read d U.reverse.reverse
    simpa using h
  have ee := e.reverse
  rw [List.reverse_append] at ee
  simpa using ans hr ee

variable {m n i : ℕ} {R : ℕ∞} (T : Tower m n 10 0 R)

private theorem as_thin (hn : 110 ≤ n) (h3 : T.IH3At (i+1))
    (h5 : RootOverlap T i) {U : Wd m} (free : T.Free i U) :
    Thin (towerLines T hn h3 h5) 10 U := by
  rintro _ W ⟨a,ha,rfl,f⟩ h
  exact Nat.le_of_lt (Sec72.Free.bnd (rt_rot T h3) ha ((tfree_iff T i _).mp free) W h f)

/-- Replace the right edge and then the left one, using old IH 12 twice.
Only the original word needs two guards. -/
theorem normalize (hn : 110 ≤ n) (hi : (i : ℕ∞) ≤ R) (h7 : T.H7) (h12 : T.H12 0)
    (h3 : T.IH3At (i+1)) (h5 : RootOverlap T i)
    (h9 : ∀ A u, A ∈ T.Can i → u <:+: A → u ≠ [] → FreeGroup.mk u ∉ T.N i)
    {A U P b : Wd m} (hA : A ∈ T.Can i) (hin : U <:+: A)
    (hb : b ∈ Rt T (i+1)) (hf : FracPower b P) (sz : P.length = 21*b.length)
    (pre : P <+: U) (suf : P <:+ U) (len : 2*P.length ≤ U.length)
    (hk : 21 ≤ k) (bound : Bounded T (i+1) k U) :
    Bounded T (i+1) k (T.can i U) := by
  let S := towerLines T hn h3 h5
  have hp := (rt_prim T h3 _ hb).length_pos
  have r : S.read b.length P := ⟨b,hb,rfl,hf⟩
  have src : Thin S k U := by
    rintro _ W ⟨a,ha,rfl,f⟩ h
    exact bound a W ha f h
  have short : ∀ {X}, T.Free i X → Thin S 10 X := fun f =>
    as_thin T hn h3 h5 f
  have hs := T.sideFree_zero i h3
  obtain ⟨L,Rr,e⟩ := hin
  obtain ⟨H,D,F,t,e₁,e₂⟩ := h12 i hi A (L++U) hA ⟨Rr,e⟩
  obtain ⟨fd,_,ff⟩ := hs D [] F t
  have df := T.triAt_cls t
  rw [T.cls_nil,mul_one] at df
  have middle : ∃ M, H=L++M ∧ U=M++D := by
    rcases List.append_eq_append_iff.mp e₁ with h|⟨Z,_,ed⟩
    · exact h
    have := short fd r (suf.isInfix.trans (show U <:+: D from ⟨Z,[],by rw [List.append_nil,ed]⟩))
    omega
  obtain ⟨M,rfl,rfl⟩ := middle
  have cand : L ++ (M++F) ∈ T.Can i := by
    have h := T.can_mem i hi (L++(M++D))
    rw [e₂,List.append_assoc] at h
    exact h
  have limit : D <+: F → F.length ≤ D.length := by
    rintro ⟨Z,ez⟩
    by_cases h : Z = []
    · rw [← ez,h,List.append_nil]
    have zi : Z <:+: L++(M++F) :=
      ⟨L++M++D,[],by rw [← ez,List.append_nil]; simp only [List.append_assoc]⟩
    have zc : T.cls i Z = 1 := by
      rw [← ez,T.cls_append] at df
      exact mul_left_cancel (df.symm.trans (mul_one _).symm)
    exact (h9 _ Z cand zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  have mid : Thin S k (M++F) := right hk (short fd) (short ff) limit suf r sz.ge src
  have pp : P <+: M++F := by
    have x : D <:+ M++D := List.suffix_append _ _
    have y : D.length ≤ P.length := by
      by_contra! bad
      have := short fd r (List.suffix_of_suffix_length_le suf x bad.le).isInfix
      omega
    rw [List.length_append] at len
    exact (List.prefix_of_prefix_length_le pre (List.prefix_append M D)
      (by omega)).trans (List.prefix_append M F)
  obtain ⟨B,G,W,s,e₃,e₄⟩ := T.ih12_suffix h7 h12 (i := i)
    (by rw [Nat.add_zero];exact hi) cand (List.suffix_append _ _)
  obtain ⟨_,fb,fg⟩ := hs [] B G s
  have bg := T.triAt_cls s
  rw [T.cls_nil,one_mul] at bg
  have eq : T.can i (M++D) = T.can i (M++F) := by
    apply (T.cls_eq_iff hi).mp
    rw [T.cls_append,T.cls_append,df]
  have can := T.can_mem i hi (M++F)
  rw [e₄] at can
  have lim : B <:+ G → G.length ≤ B.length := by
    rintro ⟨Z,ez⟩
    by_cases h : Z = []
    · rw [← ez,h,List.nil_append]
    have zi : Z <:+: G++W := ⟨[],B++W,by rw [← ez];simp [List.append_assoc]⟩
    have zc : T.cls i Z = 1 := by
      rw [← ez,T.cls_append] at bg
      exact mul_right_cancel (bg.symm.trans (one_mul _).symm)
    exact (h9 _ Z can zi h ((T.cls_eq_one_iff i Z).mp zc)).elim
  rw [e₃] at pp mid
  have ans : Thin S k (G++W) := left hk (short fb) (short fg) lim pp r sz.ge mid
  rw [eq,e₄]
  intro a v ha hv hh
  exact ans (d := a.length) ⟨a,ha,rfl,hv⟩ hh

end Burnside253.Inside
