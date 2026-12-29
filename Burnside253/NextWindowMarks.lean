-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextWindow
import Burnside253.VertexList

/-! How many entries of a complete list can meet the seam?
The argument includes contact at just one endpoint and an empty seam. -/
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span marked_bar span)
open Track (Config Index On)
variable {m p q N i j : ℕ} {F : Roots (Fin m × Bool)}
    {L M R X : Wd m} {I J : Span} {O : Config m} {r : ℕ → ℕ}

/-- Endpoints count as contacts. -/
def Meets (L M : Wd m) (I : Span) : Prop :=
  L.length ≤ I.stop ∧ I.start ≤ L.length+M.length

/-- A bar using strictly more than 31 periods on the seam is unique,
and has fewer than 93 periods in the whole word. -/
theorem SeamAt.recognize {b : ℕ} (h : SeamAt b F L M R) :
    ∃ s t, ∀ {p : ℕ} {I : Span}, Bar F (L++M++R) p I →
      max I.start L.length + 31*p < min I.stop (L.length+M.length) →
      I.start = s ∧ I.stop = t ∧ I.width < b*p := by
  rcases h with short|⟨A,G,B,rfl,fa,fb,y,s,t,cy,base,le,ge,_,bound⟩
  · refine ⟨0,0,?_⟩
    rintro p I ⟨_,x,cx,rfl,run⟩ long
    have h : Fits F.set 62 M := by
      rcases short with f|⟨A,B,rfl,fa,fb⟩
      · exact f.mono (by decide)
      exact fa.append fb
    have := inside h cx run.toReads
    omega
  refine ⟨s,t,?_⟩
  rintro p I ⟨_,x,cx,rfl,run⟩ long
  have first := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x I.start I.stop from
      by simpa only [List.append_assoc] using run.toReads)
  have second := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x I.start I.stop from
      by simpa only [List.append_assoc] using run.toReads)
  simp only [List.length_append] at first second long
  have hp := x.pos
  have wide : max I.start s + 11*x.p < min I.stop t := by omega
  have agree : Match x y (max I.start s) (min I.stop t - max I.start s) :=
    run.common base.toReads (le_max_left ..) (le_max_right ..) (min_le_left ..) (min_le_right ..)
  have eq : x = y := by
    by_contra ne
    have := (Geometry.overlap cx cy ne agree).1
    omega
  subst y
  have a := run.contains base.toReads (by omega) (by omega)
  have b := base.contains run.toReads (by omega) (by omega)
  unfold Span.stop at a b ⊢
  omega

theorem Seam.recognize (h : Seam F L M R) :
    ∃ s t, ∀ {p : ℕ} {I : Span}, Bar F (L++M++R) p I →
      max I.start L.length + 31*p < min I.stop (L.length+M.length) →
      I.start = s ∧ I.stop = t ∧ I.width < 93*p :=
  SeamAt.recognize h

theorem Seam.anchor (h : Seam F L M R) (bar : Bar F (L++M++R) p I)
    (wide : 115*p ≤ I.width) :
    I.start+42*p ≤ L.length ∨ L.length+M.length+42*p ≤ I.stop := by
  obtain ⟨_,_,recognize⟩ := h.recognize
  by_contra! bad
  have hlen : max I.start L.length + 31*p < min I.stop (L.length+M.length) := by
    unfold Span.stop at *
    have := bar.pos
    omega
  have := (recognize bar hlen).2.2
  omega

theorem Seam.large_meets {n : ℕ} (fl : Fits F.set (n+44) L)
    (fr : Fits F.set (n+44) R) (bar : Bar F (L++M++R) p I)
    (large : (n+44)*p < 2*I.width) : L.length < I.stop ∧ I.start < L.length+M.length := by
  obtain ⟨_,x,cx,rfl,run⟩ := bar
  have l := inside (P:=[]) (Q:=M++R) fl cx
    (show Reads ([]++L++(M++R)) x I.start I.stop from
      by simpa only [List.append_assoc,List.nil_append] using run.toReads)
  have r := inside (P:=L++M) (Q:=[]) fr cx
    (show Reads (L++M++R++[]) x I.start I.stop from by simpa using run.toReads)
  have endp := run.bound
  simp only [List.length_append,List.length_nil,Nat.zero_add,Span.stop] at endp l r ⊢
  omega

theorem site_bar (ix : Index F N r O) (hi : On N i) :
    Bar F O.w (r i) (O.s i) := by
  obtain ⟨_,hit,s,per⟩ := ix.label hi
  rw [s,per]
  exact marked_bar hit

/-- Every site strictly between two seam contacts spends less than
eleven periods on each shoulder. -/
theorem between_contacts {t : ℕ} (ix : Index F N r O)
    (hi : On N i) (hj : On N j) (lt : i < t) (gt : t < j)
    (a : Meets L M (O.s i)) (b : Meets L M (O.s j)) :
    ∃ x a, F.family.current x ∧ Run O.w x (O.s t).start (O.s t).stop ∧ x.p = r t ∧
      (O.s t).start ≤ a ∧ a+47*x.p ≤ (O.s t).stop ∧ x.clean a ∧
      L.length < a+10*x.p ∧ a+37*x.p < L.length+M.length := by
  have ht : On N t := ⟨hi.1.trans lt,gt.le.trans hj.2⟩
  obtain ⟨_,x,cx,px,rx⟩ := site_bar ix hi
  obtain ⟨_,y,cy,py,ry⟩ := site_bar ix ht
  obtain ⟨_,z,cz,pz,rz⟩ := site_bar ix hj
  obtain ⟨al,ar⟩ := ix.strict hi ht lt
  obtain ⟨bl,br⟩ := ix.strict ht hj gt
  have l := (rx.ordered_overlap ry cx cy al ar).2.1
  have rr := (ry.ordered_overlap rz cy cz bl br).1
  rw [py] at l rr
  have low := ix.width_lower ht
  have hp := y.pos
  have a' := a.1
  have b' := b.2
  obtain ⟨y',cy',py',ry',rhy'⟩ := ix.rich ht
  have good : Marks.Good _ _ ⟨y',(O.s t).start,(O.s t).stop⟩ := ⟨cy',ry',rhy'⟩
  obtain ⟨a₀,h₁,h₂,c⟩ := rhy'
  have b₁ : (O.s i).stop < a₀ + 10*y'.p := good.before cx rx al ar h₁ c
  have b₂ : a₀ + 37*y'.p < (O.s j).start := good.after cz rz bl br h₂ c
  exact ⟨y',a₀,cy',ry',py',h₁,h₂,c,by omega,by omega⟩

private theorem cross_split {A B : Wd m} {x : Line (Fin m × Bool)} {s t a : ℕ}
    (fa : Fits F.set 20 A) (fb : Fits F.set 42 B)
    (cx : F.family.current x) (rx : Run (L++(A++B)++R) x s t)
    (lo : s ≤ a) (hi : a+47*x.p ≤ t)
    (l : L.length < a+10*x.p) (r : a+37*x.p < L.length+(A++B).length) :
    s < L.length+A.length ∧ L.length+A.length+20*x.p < t := by
  have u := inside (P:=L) (Q:=B++R) fa cx
    (show Reads (L++A++(B++R)) x s t from by simpa only [List.append_assoc] using rx.toReads)
  have v := inside (P:=L++A) (Q:=R) fb cx
    (show Reads (L++A++B++R) x s t from by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at u v r
  have := x.pos
  omega

private theorem cross_axis {A G B : Wd m} {x y : Line (Fin m × Bool)} {s t a u v : ℕ}
    (fa : Fits F.set 20 A) (fb : Fits F.set 20 B)
    (cy : F.family.current y) (base : Run (L++(A++G++B)++R) y u v)
    (le : u ≤ L.length+A.length) (ge : L.length+A.length+G.length ≤ v)
    (cx : F.family.current x) (rx : Run (L++(A++G++B)++R) x s t)
    (lo : s ≤ a) (hi : a+47*x.p ≤ t) (cl : x.clean a)
    (l : L.length < a+10*x.p) (r : a+37*x.p < L.length+(A++G++B).length)
    (wide : L.length ≤ a ∨ a+40*x.p < L.length+(A++G++B).length) :
    s = u := by
  have fst := inside (P:=L) (Q:=G++B++R) fa cx
    (show Reads (L++A++(G++B++R)) x s t from by simpa only [List.append_assoc] using rx.toReads)
  have snd := inside (P:=L++A++G) (Q:=R) fb cx
    (show Reads (L++A++G++B++R) x s t from by simpa only [List.append_assoc] using rx.toReads)
  simp only [List.length_append] at fst snd r wide
  have hp := x.pos
  have xy : x=y := by
    by_contra ne
    rcases wide with left|right
    · have agr := rx.common base.toReads (l:=a+17*x.p) (r:=a+27*x.p)
        (by omega) (by omega) (by omega) (by omega)
      exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 17).mpr cl)
    have agr := rx.common base.toReads (l:=a+20*x.p) (r:=a+30*x.p)
      (by omega) (by omega) (by omega) (by omega)
    exact agr.no_clean_left cx cy ne le_rfl (by omega) ((x.clean_mul a 20).mpr cl)
  subst y
  have := rx.contains base.toReads (by omega) (by omega)
  have := base.contains rx.toReads (by omega) (by omega)
  omega

/-- Thus all the contacts in a complete, ordered list lie in a block
of at most three consecutive indices. -/
theorem Seam.three (h : Seam F L M R) (ix : Index F N r O) (e : O.w = L++M++R)
    (hi : On N i) (hj : On N j) (a : Meets L M (O.s i)) (b : Meets L M (O.s j)) :
    j ≤ i+2 := by
  by_contra! bad
  have lo : On N (i+1) := ⟨by omega,by have := hj.2;omega⟩
  have up : On N (i+2) := ⟨by omega,by have := hj.2;omega⟩
  obtain ⟨x,c,cx,rx,px,lx,hx,kx,ax,bx⟩ :=
    between_contacts ix hi hj (show i < i+1 by omega) (by omega) a b
  obtain ⟨y,d,cy,ry,py,ly,hy,ky,ay,by'⟩ :=
    between_contacts ix hi hj (show i < i+2 by omega) (by omega) a b
  obtain ⟨lt,gt⟩ := ix.strict lo up (by omega)
  rw [e] at rx ry
  have ppos := x.pos
  have qpos := y.pos
  have ov := rx.ordered_overlap ry cx cy lt gt
  have early : L.length < (O.s (i+2)).start := by omega
  have late : (O.s (i+1)).stop < L.length+M.length := by omega
  rcases h with (small|⟨A,B,rfl,fa,fb⟩)|⟨A,G,B,rfl,fa,fb,z,s,t,cz,rz,le,ge,_,_⟩
  · have := inside small cx rx.toReads
    have := x.pos
    omega
  · have a₁ := cross_split fa fb cx rx lx hx ax bx
    have b₁ := cross_split fa fb cy ry ly hy ay by'
    have := (rx.ordered_overlap ry cx cy lt gt).1
    omega
  have p₁ := cross_axis fa fb cz rz le ge cx rx lx hx kx ax bx (.inr (by omega))
  have p₂ := cross_axis fa fb cz rz le ge cy ry ly hy ky ay by' (.inl (by omega))
  omega

end Burnside253.Paths.WindowTurn
