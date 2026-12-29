-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonCarry
import Burnside253.TrackAll
import Burnside253.CornerMixed

/-! Complementary readings cannot both miss 88 clean cuts.
Transport is independent of the choice of a cyclic order on the alphabet. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J K : Span}

theorem complementary_marks (e : Square.Side T D p A B I J) (sel : D.Rel = Selection.nextRel T k)
    (budget : 2*j+21 ≤ n) :
    Marked (nextRoots T hn) A p I j ∨ Marked (nextRoots T hn) B p J j := by
  by_cases tiny : j < 2
  · exact .inl (Marked.of_long (e.bars sel hn).1
      (le_trans (Nat.mul_le_mul_right _ (show j+1 ≤ 10 by omega)) (e.bars sel hn).1.large))
  obtain ⟨old,now⟩ := e.bars sel hn
  obtain ⟨_,x,hx,px,rx⟩ := old
  obtain ⟨_,y,hy,py,ry⟩ := now.mirror sel
  obtain ⟨l,r,ll,rr,_,le,phase⟩ := e.corner_phase sel rx ry px py
  obtain ⟨a,lo,hi,ca⟩ := x.exists_clean_at I.start
  by_cases fst : a + j*p ≤ I.stop
  · exact .inl ⟨x,hx,px,rx,a,lo,fst,ca⟩
  right
  apply Marked.unmirror now (by omega)
  let u := a+(j+10)*p-l
  have start : l+u=a+(j+10)*p := by
    unfold u
    rw [Nat.add_mul]
    omega
  have clean : x.clean (l+u) := by
    rw [start,←px]
    exact (x.clean_mul _ _).mpr ca
  have eq (i : ℕ) : x.letter (l+u+i) = y.letter (r+u+i) := by
    rw [Nat.add_assoc,Nat.add_assoc,phase]
  refine ⟨y,hy,py,ry,r+u,by omega,?_,(Line.clean_transfer (px.trans py.symm) eq).mp clean⟩
  have b := Nat.mul_le_mul_right p budget
  rw [Nat.add_mul, Nat.mul_assoc] at b
  rw [Nat.add_mul] at start
  omega

namespace Marked

private theorem clean_near_right {α : Type} {S : Family α} {x y : Line α} {s u r : ℕ}
    (h : Match x y s u) (hx : S.current x) (hy : S.current y)
    (ne : x ≠ y) (small : y.p ≤ x.p) (hi : r ≤ s+u) (cl : x.clean r) :
    r < s+x.p := by
  by_contra! bad
  obtain ⟨_,sum,eq⟩ := overlap hx hy ne h
  let d := x.p-y.p
  have hd : y.p+d = x.p := Nat.add_sub_of_le small
  have lt : y.p < x.p := lt_of_le_of_ne small (fun e => by have := eq e.symm;omega)
  have := y.pos
  apply cl d (by omega) (by omega)
  intro i il
  have e := h (r+i-d-y.p) (by omega) (by omega)
  have f := h (r+i-d) (by omega) (by omega)
  rw [show r+x.p+i-d = r+i-d+x.p by omega,x.periodic,f,
    show r+i-d = (r+i-d-y.p)+y.p by omega,y.periodic,←e]
  conv => rhs; rw [
    show r+i = r+i-d-y.p+x.p by omega,x.periodic]

theorem pay_near_front (cheap : q ≤ p) (h : Marked F A p I (j+11)) (now : Bar F B p K)
    (right : Bar F A q J) (lt : I.start < J.start)
    (same : I.start = K.start) (full : SamePrefix A B (I.start+p))
    (loss : I.width ≤ K.width+10*p+I.contact J) : Marked F B p K j := by
  have early := (show Bar F A p I by
    obtain ⟨x,c,e,r,rest⟩ := h
    have := Marked.width (show Marked F A p I (j+11) from ⟨x,c,e,r,rest⟩)
    rw [Nat.add_mul] at this
    exact Bar.of_long (by omega) c e r).order right lt
  obtain ⟨x,cx,rfl,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  obtain ⟨_,z,cz,pz,rz⟩ := right
  have ck := (x.clean_mul _ (j+11)).mpr clean
  have upper : a+(j+11)*x.p < J.start+x.p := by
    by_cases inter : J.start ≤ I.stop
    · have mt : Match x z J.start (I.contact J) :=
        rx.common rz.toReads lt.le le_rfl le_rfl early.le
      exact clean_near_right mt cx cz (rx.distinct rz lt early inter) (by omega)
        (by rw [Span.contact, Nat.add_sub_of_le inter];exact hi) ck
    · have := x.pos;omega
  rw [Nat.add_mul] at hi upper
  have endpos : a+j*x.p ≤ K.stop := by
    unfold Span.contact at loss
    unfold Span.stop at loss hi ⊢
    omega
  have eq : x = y := by
    apply eq_of_one (s:=I.start) (n:=x.p) _ py.symm le_rfl
    intro i l u
    apply Option.some.inj
    rw [←rx.at_pos _ l (by omega),full i u,
      ry.at_pos _ (by omega) (by unfold Span.stop;omega)]
  subst y
  exact ⟨x,cy,py,ry,a,by omega,endpos,clean⟩


theorem slide_near_front (cheap : q ≤ p) {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : I.start < J.start) (lt' : I'.start < J'.start) (keep : Front p d A B I I')
    (big : 47 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+11) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+11) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have mult := Nat.mul_le_mul_right p big
  constructor
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    apply h.pay_near_front cheap after old lt keep.same (take_prefix keep.full keep.same)
    have := (before.contact old lt).1
    exact (ed.loss_left sel before after keep.same (by omega)).le
  · intro h
    have size := h.width
    rw [Nat.add_mul] at size
    have gain := keep.gain
    apply h.pay_near_front cheap before now lt' keep.same.symm (take_prefix keep.full.symm keep.same.symm)
    exact (ed.gain_left sel before after lt keep.same (by omega)).le

theorem slide_near_back (cheap : q ≤ p) {I' J' : Span} (ed : Square.Side T D q A B J J') (sel : D.Rel = Selection.nextRel T k)
    (before : Bar (nextRoots T hn) A p I) (after : Bar (nextRoots T hn) B p I')
    (lt : J.start < I.start) (lt' : J'.start < I'.start) (keep : Back p d A B I I')
    (big : 47 ≤ j) (budget : d ≤ 21*p) :
    (Marked (nextRoots T hn) A p I (j+11) → Marked (nextRoots T hn) B p I' j) ∧
    (Marked (nextRoots T hn) B p I' (j+11) → Marked (nextRoots T hn) A p I j) := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  obtain ⟨left,right⟩ := slide_near_front cheap (ed.mirror sel) sel (before.mirror sel) (after.mirror sel)
    ((Marked.reflect_lt old before).mpr lt) ((Marked.reflect_lt now after).mpr lt') keep big budget
  exact ⟨fun h => unmirror after (by omega) (left (h.mirror (by omega) (before.mirror sel))),
    fun h => unmirror before (by omega) (right (h.mirror (by omega) (after.mirror sel)))⟩

end Marked
end Burnside253.Paths.Track

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State live Chain entry site orientedTag)
variable {m n k p q d j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B : Wd m} {I J : Span}

theorem Marked.equal_front (h : Bar F A p I) (u : Bar F B p J)
    (keep : Front p d A B I J) (eq : I.width = J.width) :
    Marked F A p I j ↔ Marked F B p J j := by
  have same := Marked.take_prefix keep.full keep.same
  exact ⟨fun t => t.copy_front u keep.same same (by have := h.1; omega) eq.le,
    fun t => t.copy_front h keep.same.symm (Marked.take_prefix keep.full.symm keep.same.symm)
      (by have := u.1;omega) eq.ge⟩

theorem Marked.equal_back (h : Bar (nextRoots T hn) A p I) (u : Bar (nextRoots T hn) B p J)
    (keep : Back p d A B I J) (eq : I.width = J.width)
    (sel : D.Rel = Selection.nextRel T k) :
    Marked (nextRoots T hn) A p I 87 ↔ Marked (nextRoots T hn) B p J 87 := by
  have l := h.mirror sel
  have r := u.mirror sel
  have e := Marked.equal_front (j:=87) l r keep (by rw [Span.width_reflect,Span.width_reflect,eq])
  exact ⟨fun t => unmirror u (by decide) (e.mp (t.mirror (by decide) l)),
    fun t => unmirror h (by decide) (e.mpr (t.mirror (by decide) r))⟩

section
variable {N i : ℕ} {r : ℕ → ℕ} {O : Config m} {C : Chain}

namespace Cube
variable (g : Cube T D hn N r O)

theorem mark_far (hi : On N i) (hj : On N j) (away : j+1 < i ∨ i+1 < j)
    (x : State) : g.mark (Function.update x j false) i 87 ↔ g.mark (Function.update x j true) i 87 := by
  have e := g.pair hj x
  have eq := g.far hi hj away x
  unfold mark
  rcases away with lt|gt
  · exact Marked.equal_back ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.right _ hi (by omega)) eq g.rules.selected
  · exact Marked.equal_front ((g.valid _).bar _ hi) ((g.valid _).bar _ hi)
      (e.left _ hi (by omega)) eq

theorem mark_reduce (hi : On N i) (x : State) :
    g.mark x i 87 ↔ g.mark (patch i (x (i-1)) (x i) (x (i+1))) i 87 := by
  by_cases h : ∃ j ∈ active N x, j+1 < i ∨ i+1 < j
  · obtain ⟨j,mj,away⟩ := h
    obtain ⟨hj,hx⟩ := mem_active.mp mj
    have eq := g.mark_far hi hj away x
    rw [← hx,Function.update_eq_self] at eq
    rw [← eq,mark_reduce hi (Function.update x j false)]
    rw [Function.update_of_ne (show i-1 ≠ j by omega),Function.update_of_ne (show i ≠ j by omega),
      Function.update_of_ne (show i+1 ≠ j by omega)]
  · have same : g.v x = g.v (patch i (x (i-1)) (x i) (x (i+1))) := by
      apply g.agree
      intro j hj
      simp only [patch]
      split_ifs with e f d
      · rw [e]
      · rw [f]
      · rw [d]
      by_contra! bad
      have y : x j = true := by cases k : x j <;> simp_all
      exact h ⟨j,mem_active.mpr ⟨hj,y⟩,by omega⟩
    unfold mark
    rw [same]
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mj

end Cube

theorem Records.tag_at {g : Cube T D hn N r O} (h : Records g C)
    (hi : On N i) (x : State) : (entry C i).tag (x (i-1)) (x i) (x (i+1)) = true ↔ g.mark x i 87 :=
  (h.tags _ (h.isOn.mpr hi) _ _ _).trans (g.mark_reduce hi x).symm

end
end Burnside253.Paths.Track
