-- SPDX-License-Identifier: GPL-3.0-only
-- Translations follow Burnside253.WindowWords, with arbitrary length
-- and the actual membership in the complete list of input marks.
import Burnside253.PairFrame
import Burnside253.Marks

namespace Burnside253.Pair
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c Geometry Windows Marks
variable {α : Type} {v q N K : ℕ} {w : List α} {D : Roots α}

/-- One arithmetic progression of actual input marks. The phased line
at each start is identical for all copies, even beyond the blockers. -/
def Band (D : Roots α) (w : List α) (q v K N : ℕ) : Prop :=
  ∃ (a t p : ℕ) (phase : ℕ → α), q < a ∧ a ≤ q+v ∧ 0 < p ∧ K*p ≤ t ∧ t < v+p ∧
    ∀ j, j+3 ≤ N → ∃ u ∈ Marks.all D.family w,
      u.start = a+j*v ∧ u.stop = a+j*v+t ∧ u.line.p = p ∧
      ∀ z, u.line.letter (u.start+z) = phase z

theorem band_of_inner {V : Line α} {u : Mark α}
    (hw : Reads w V q (q+N*V.p)) (hit : u ∈ Marks.all D.family w)
    (hl : q < u.start) (hr : u.stop < q+N*V.p)
    (hk : K*u.line.p ≤ u.width) (le : u.line.p ≤ V.p) :
    Band D w q V.p K N := by
  have good := mem_iff.mp hit
  have run := good.run
  have eq : u.stop = u.start+u.width := (Nat.add_sub_of_le run.order).symm
  have bound : u.width < V.p+u.line.p := by
    have ne : V ≠ u.line := by
      rintro rfl
      exact run.left (u.start-1) (by omega) (hw.at_pos _ (by omega) (by omega))
    have common : Match V u.line u.start u.width := by
      intro j hj hj'
      exact Option.some.inj ((hw.at_pos j (by omega) (by omega)).symm.trans
        (run.at_pos j hj (by omega)))
    exact Nat.lt_of_not_ge fun bad => ne (eq_of_sum common bad)
  let a := q+1+(u.start-q-1)%V.p
  let k := (u.start-q-1)/V.p
  have l : q < a := by unfold a;omega
  have r : a ≤ q+V.p := by
    have := Nat.mod_lt (u.start-q-1) V.pos
    unfold a;omega
  have rep : u.start = a+k*V.p := by
    have := Nat.mod_add_div' (u.start-q-1) V.p
    unfold a k;omega
  refine ⟨a,u.width,u.line.p,fun z => u.line.letter (u.start+z),l,r,u.line.pos,hk,bound,?_⟩
  intro j hj
  let s := a+j*V.p
  have small : s+u.width < q+N*V.p := by
    have h := Nat.mul_le_mul_right V.p hj
    rw [Nat.add_mul] at h
    unfold s; omega
  have start : q < s := by unfold s;omega
  obtain ⟨y,cy,py,align⟩ := D.translate good.current (u.start-1) (s-1)
  have copy (z : ℕ) (hz : z ≤ u.width+1) :
      w[s-1+z]? = w[u.start-1+z]? := by
    rw [hw.at_pos _ (by omega) (by omega),hw.at_pos _ (by omega) (by omega)]
    rw [show s-1+z = a-1+z+j*V.p by unfold s;omega,
        show u.start-1+z = a-1+z+k*V.p by omega,
        periodic_add_mul V.periodic,periodic_add_mul V.periodic]
  have run' : Run w y s (s+u.width) := by
    refine ⟨⟨by omega,by have := hw.bound;omega,?_⟩,?_,?_⟩
    · intro i hi he
      let z := i-(s-1)
      have ez : s-1+z = i := by unfold z;omega
      have e := copy z (by omega)
      rw [ez] at e
      rw [e,run.at_pos _ (by omega) (by omega),← ez,align]
    · intro i hi
      have e := copy 0 (by omega)
      have f := align 0
      simp only [Nat.add_zero] at e f
      rw [show i=s-1 by omega,e,f]
      exact run.left _ (by omega)
    · have e := copy (u.width+1) (by omega)
      have f := align (u.width+1)
      rw [show s-1+(u.width+1)=s+u.width by omega,
        show u.start-1+(u.width+1)=u.stop by omega] at e f
      rw [e,f]
      exact run.right
  refine ⟨⟨y,s,s+u.width⟩,mem_iff.mpr ⟨cy,run',?_⟩,rfl,rfl,py,?_⟩
  · have move (z : ℕ) : y.letter (s+z) = u.line.letter (u.start+z) := by
      have h := align (z+1)
      rw [show s-1+(z+1)=s+z by omega,show u.start-1+(z+1)=u.start+z by omega] at h
      exact h
    exact (Line.rich_transfer (a:=s+u.width) (b:=u.stop) py move (by omega)).mpr good.rich
  · intro z
    have h := align (z+1)
    rw [show s-1+(z+1)=s+z by omega,show u.start-1+(z+1)=u.start+z by omega] at h
    exact h


variable {m n i k : ℕ} {a b L U : Wd m}

private theorem cross_seam (hN : 4 ≤ N) (hK : 21 ≤ K)
    (pre : (List.replicate (K-21) b).flatten <+: a)
    (suf : (List.replicate 21 b).flatten <:+ a) (L U : Wd m) :
    ∃ P Q, L ++ (List.replicate N a).flatten ++ U =
      P ++ (List.replicate K b).flatten ++ Q ∧
      P.length+21*b.length = L.length+3*a.length := by
  obtain ⟨F,ef⟩ := suf
  obtain ⟨G,eg⟩ := pre
  let P := L ++ (List.replicate 2 a).flatten ++ F
  refine ⟨P,G ++ (List.replicate (N-4) a).flatten ++ U,?_,?_⟩
  · have left : (List.replicate N a).flatten =
        (List.replicate 2 a).flatten ++ (F ++ (List.replicate 21 b).flatten) ++
          ((List.replicate (K-21) b).flatten ++ G) ++ (List.replicate (N-4) a).flatten := by
      rw [ef,eg,← Sec72.flatten_replicate_succ,← Sec72.flatten_replicate_succ,
        ← flatten_replicate_add,show 2+1+1+(N-4)=N by omega]
    have right : (List.replicate K b).flatten =
        (List.replicate 21 b).flatten ++ (List.replicate (K-21) b).flatten := by
      rw [← flatten_replicate_add,Nat.add_sub_of_le hK]
    rw [left,right]
    simp only [P,List.append_assoc]
  · have len := congrArg List.length ef
    rw [List.length_append,length_flatten_replicate] at len
    unfold P
    rw [List.length_append,List.length_append,length_flatten_replicate]
    omega

/-- Already the 13-turn normalized input carries the three required
marker copies, at translates 0, 1 and 10. This concerns the INPUT only. -/
theorem frame_band {R : ℕ∞} {T : Tower m n 10 0 R} {E : Roots (Fin m × Bool)}
    (eq : E.set = Rt T (i+1)) (hn : 13 ≤ N) (hk : 52 ≤ K)
    (cap : k ≤ 3*(K-1)) (hp : Primitive a)
    (h : Frame T i K a)
    (size : Bounded T (i+1) k (L ++ (List.replicate N a).flatten ++ U)) :
    Band E (L ++ (List.replicate N a).flatten ++ U) L.length a.length K N := by
  obtain ⟨b,hb,lt,pre,suf⟩ := h
  obtain ⟨P,Q,e,len⟩ := cross_seam (by omega : 4 ≤ N) (by omega : 21 ≤ K) pre suf L U
  have root : b ∈ E.set := eq.symm ▸ hb
  have frac : FracPower b (List.replicate K b).flatten := ⟨K,List.infix_refl _⟩
  obtain ⟨u,hit,per,left,right,width⟩ := Marks.cover root frac e (by
    rw [length_flatten_replicate]
    exact Nat.mul_le_mul_right _ hk)
  rw [length_flatten_replicate] at right width
  have wide : u.width ≤ k*b.length := by
    obtain ⟨l,x,r,c,ee,_,_,xx,hc,cc,hf,_,_⟩ :=
      Marks.literal (C := T.ctxS (i+1) 10) eq hit
    rw [← xx,← per,← cc]
    exact size _ _ hc hf ⟨l,r,ee.symm⟩
  have wide' : u.width < 3*a.length := by
    have t := Nat.mul_le_mul_right b.length cap
    rw [Nat.mul_assoc] at t
    omega
  have bl : b.length < a.length :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega : 0 < K-1)) lt
  have big := Nat.mul_le_mul_right b.length hk
  have room := Nat.mul_le_mul_right a.length hn
  have txt : FracPower a (List.replicate N a).flatten := ⟨N,List.infix_refl _⟩
  obtain ⟨r,hw⟩ := (frac_iff hp L _ U).mp txt
  rw [length_flatten_replicate] at hw
  have stop : u.start+u.width = u.stop := Nat.add_sub_of_le (mem_iff.mp hit).run.order
  exact band_of_inner (V := lineOf a hp r) hw hit (by omega)
    (by change u.stop < L.length+N*a.length;omega) (by rw [per];exact width)
    (by rw [per];exact bl.le)


/-- On an unchanged central power the three old vertex equations are
literal. This resolves the all-zero case independently of all tables. -/
theorem unchanged {R : ℕ∞} {T : Tower m n 10 0 R}
    (h : Frame T i K a) (hk : 31 ≤ K) (hn : 11 ≤ N) (L U : Wd m) :
    Marked T i a (L ++ (List.replicate N a).flatten ++ U) := by
  obtain ⟨b,hb,_,pre,_⟩ := h
  have sub := (S41.pow_prefix_pow b (by omega : 10 ≤ K-21)).trans pre
  have cut (j : ℕ) (hj : j ≤ 10) :
      Vertex T i (L ++ (List.replicate N a).flatten ++ U) b L a [] j := by
    have post := S41.pow_prefix_pow a (by omega : 1 ≤ N-j)
    rw [S41.pow_one] at post
    obtain ⟨Q,eq⟩ := sub.trans post
    refine ⟨L ++ (List.replicate j a).flatten,⟨Q++U,?_⟩,?_⟩
    · have e : (List.replicate N a).flatten =
          (List.replicate j a).flatten ++ (List.replicate 10 b).flatten ++ Q := by
        rw [List.append_assoc,eq,← flatten_replicate_add,Nat.add_sub_of_le (by omega : j ≤ N)]
      rw [e]
      simp only [List.append_assoc]
    · rw [T.cls_append,T.cls_pow,T.cls_nil,mul_one]
  exact ⟨0,b,L,a,[],hb,by rw [List.rotate_zero];exact .text _,cut 0 (by decide),
    cut 1 (by decide),cut 10 le_rfl⟩

end Burnside253.Pair
