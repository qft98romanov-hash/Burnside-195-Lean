-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerLoss

/-! The mixed case: a right intersection before a turn and a left
intersection after it. Reflect the output and align the two central
streams using the residual of the complement. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x x' y z : Line α} {S : Family α} {s t u v l r : ℕ}

/-- Moving both origins preserves a phase agreement established on
one period. -/
theorem Line.phase (eq : x.p = x'.p)
    (h : ∀ i, i < x.p → x.letter (l+i) = x'.letter (r+i)) :
    ∀ i, x.letter (l+i) = x'.letter (r+i) := by
  intro i
  have e := Nat.mod_add_div' i x.p
  conv => lhs; rw [← e,← Nat.add_assoc,periodic_add_mul x.periodic]
  conv => rhs; rw [← e,← Nat.add_assoc,eq,periodic_add_mul x'.periodic,← eq]
  exact h _ (Nat.mod_lt i x.pos)

/-- Compare the two intersections in the orientation of the old
central stream. The old right boundary is moved forward by 42 periods.
The meeting and length inequalities need no rounding. -/
theorem two_rights (hx : S.current x) (hx' : S.current x')
    (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x' ≠ z) (h : Match x y s u) (g : Match x' z t v)
    (eq : x.p = x'.p) (align : ∀ i, x.letter (l+i) = x'.letter (r+i))
    (rt : r ≤ t) (meet : s+52*x.p+r ≤ l+t+v) :
    s+u+r+31*x.p < l+t := by
  by_contra! bad
  obtain ⟨u₁,u₂,_⟩ := overlap hx hy xy h
  obtain ⟨v₁,v₂,_⟩ := overlap hx' hz xz g
  have ly : y.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hy le s s (fun i hi => h _ (by omega) (by omega))
  have lz : z.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx' hz (by omega) t t (fun i hi => g _ (by omega) (by omega))
  let d := 10*x.p-y.p
  let e := 10*x.p-z.p
  have hd : y.p+d = 10*x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = 10*x.p := Nat.add_sub_of_le lz.le
  have first := h.short_shift 42 hd
  have next := g.short_shift 0 (show z.p+e = 10*x'.p by omega)
  rw [zero_mul,Nat.add_zero] at next
  have second : ∀ i, l+(t-r)+z.p ≤ i → i < l+(t-r)+v →
      x.letter (i+e) = x.letter i := by
    intro i lo hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show l ≤ i by omega)
    rw [Nat.add_assoc,align,align,← Nat.add_assoc]
    exact next _ (by omega) (by omega)
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  omega

end Burnside253.Geometry

namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k p q r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B L U R a S : Wd m} {I I' J J' K : Span}
    {x x' : Line (Fin m × Bool)}

private theorem old_stream (h : Ready T D L U R a S)
    (read : Run (L++U++R) x L.length (L.length+U.length)) (px : x.p = a.length) :
    ∀ i, some (x.letter (L.length+i)) = pw a i := by
  have eq : x.p = (lineOf a h.root.prim 0).p := px
  have start := h.large
  have pre : U <+: (List.replicate n a).flatten := ⟨S,h.eq⟩
  have ph := Line.phase (l:=L.length) (r:=0) eq (by
    intro i hi
    apply Option.some.inj
    rw [← read.at_pos _ (by omega) (by omega),at_middle _ _ _ (by omega),
      lineOf_pw,Nat.zero_add,Nat.zero_add]
    rw [List.getElem?_eq_getElem (show i < U.length by omega)]
    exact (pw_eq_of_prefix pre (by omega)).symm)
  intro i
  rw [ph,lineOf_pw,Nat.zero_add,Nat.zero_add]

/-- Compare A with the reflected output. Here l and r are the origins
of the same surviving subword of the original power in the two phased
streams. -/
theorem Side.corner_phase (ed : Side T D p A B I I')
    (sel : D.Rel = Selection.nextRel T k)
    (rx : Run A x I.start I.stop)
    (rx' : Run (invRev B) x' (I'.reflect B.length).start (I'.reflect B.length).stop)
    (px : x.p = p) (px' : x'.p = p) :
    ∃ l r, l ≤ I.stop+10*p ∧ (I'.reflect B.length).start ≤ r ∧ r+11*p ≤ (I'.reflect B.length).stop ∧
      I.start+n*p+r ≤ l+(I'.reflect B.length).stop+10*p ∧
      ∀ i, x.letter (l+i) = x'.letter (r+i) := by
  obtain ⟨L,U,R,a,S,X,G,Y,t,g,rfl,rfl,rfl,st,st',wd,wd'⟩ := ed
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',P,Q,cut,hp,hq,rfl⟩ := g
  obtain ⟨bd,be,_,_,long,_⟩ := t.margins sel cut hp hq hm
  have old : Run (L++U++R) x L.length (L.length+U.length) := by
    rw [Span.stop,st,wd] at rx
    exact rx
  have text : U++invRev e₁++invRev V++invRev d₂ = (List.replicate n a).flatten := by
    rw [← t.eq,← (show invRev (invRev S) = S from FreeGroup.invRev_invRev),cut.hv]
    simp only [FreeGroup.invRev_append,List.append_assoc]
  have newText : invRev (X++(P++V++Q)++Y) =
      (invRev Y++invRev Q)++invRev V++(invRev P++invRev X) := by
    simp only [FreeGroup.invRev_append,List.append_assoc]
  have size := congrArg List.length text
  simp only [List.length_append,FreeGroup.invRev_length,length_flatten_replicate] at size
  let l := L.length+(U++invRev e₁).length
  let r := (invRev Y++invRev Q).length
  have ll : l = L.length+(U.length+e₁.length) := by
    simp only [l,List.length_append,FreeGroup.invRev_length]
  have rr : r = Y.length+Q.length := by
    simp only [r,List.length_append,FreeGroup.invRev_length]
  let J := I'.reflect (X++(P++V++Q)++Y).length
  have a₀ : J.start = Y.length := by
    simp only [J,Span.reflect,Span.stop,st',wd',List.length_append];omega
  have b₀ : J.stop = Y.length+P.length+V.length+Q.length := by
    rw [Span.stop,a₀]
    simp only [J,Span.width_reflect,wd',List.length_append];omega
  change Run _ _ J.start J.stop at rx'
  change ∃ l r, l ≤ I.stop+10*a.length ∧ J.start ≤ r ∧ r+11*a.length ≤ J.stop ∧
    I.start+n*a.length+r ≤ l+J.stop+10*a.length ∧ _
  rw [Span.stop,st,wd]
  refine ⟨l,r,by omega,by omega,by omega,by omega,Line.phase (px.trans px'.symm) ?_⟩
  intro i hi
  have iv : i < (invRev V).length := by rw [FreeGroup.invRev_length];omega
  apply Option.some.inj
  rw [← rx'.at_pos (r+i) (by omega) (by omega),newText,at_middle _ _ _ iv]
  change some (x.letter (L.length+(U++invRev e₁).length+i)) = _
  rw [Nat.add_assoc,old_stream t old px]
  have pre : (U++invRev e₁)++invRev V <+: (List.replicate n a).flatten := ⟨_,text⟩
  have len : (U++invRev e₁).length+i < (U++invRev e₁++invRev V).length := by
    simp only [List.length_append];omega
  rw [pw_eq_of_prefix pre len,← List.getElem?_eq_getElem len,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

/-- The right neighbour has already turned, the left one has not.
The old allowance from the right yields the new reserve for the left. -/
theorem Side.mixed_right (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (right : Bar (nextRoots T hn) A q J) (left : Bar (nextRoots T hn) B r K)
    (ord : I.start < J.start) (ord' : K.start < I'.start)
    (upper : I.width + 62*p ≤ n*p + I.contact J) :
    21*p + K.contact I' < I'.width := by
  by_contra! bad
  obtain ⟨old,now⟩ := ed.bars sel hn
  have pos := old.pos
  have total := (ed.cost sel).1
  have u := (old.contact right ord).1
  have v := (left.contact now ord').2
  have lt' : (I'.reflect B.length).start < (K.reflect B.length).start := by
    have := left.order now ord'
    have := now.bound
    simp only [Span.reflect];omega
  have left' := left.mirror sel
  have new' := now.mirror sel
  have eq := Span.reflect_contact left.bound now.bound
  have wold := old.order right ord
  have wnew := new'.order left' lt'
  let M := I'.reflect B.length
  let H := K.reflect B.length
  change M.contact H = K.contact I' at eq
  have ww : M.width = I'.width := rfl
  have ol : J.start ≤ I.stop := by unfold Span.contact at *;omega
  have or' : H.start ≤ M.stop := by unfold Span.contact at *;omega
  obtain ⟨_,x,cx,px,rx⟩ := old
  obtain ⟨_,x',cx',px',rx'⟩ := new'
  obtain ⟨_,y,cy,py,ry⟩ := right
  obtain ⟨_,z,cz,pz,rz⟩ := left'
  have h : Match x y J.start (I.contact J) :=
    rx.common ry.toReads ord.le le_rfl le_rfl wold.le
  have g : Match x' z H.start (M.contact H) :=
    rx'.common rz.toReads lt'.le le_rfl le_rfl wnew.le
  obtain ⟨l,b,early,base,late,span,align⟩ := ed.corner_phase sel rx rx' px px'
  change M.start ≤ b at base
  change b+11*p ≤ M.stop at late
  change I.start+n*p+b ≤ l+M.stop+10*p at span
  have oldEnd : J.start + I.contact J = I.stop := Nat.add_sub_of_le ol
  have newEnd : H.start + M.contact H = M.stop := Nat.add_sub_of_le or'
  have oldLen : I.stop = I.start+I.width := rfl
  have newLen : M.stop = M.start+I'.width := rfl
  have meet : J.start+52*x.p+b ≤ l+H.start+M.contact H := by omega
  have z := two_rights cx cx' cy cz (rx.distinct ry ord wold ol)
    (rx'.distinct rz lt' wnew or') h g (px.trans px'.symm) align (by omega) meet
  omega

theorem Side.mixed_left (ed : Side T D p A B I I') (sel : D.Rel = Selection.nextRel T k)
    (left : Bar (nextRoots T hn) A q J) (right : Bar (nextRoots T hn) B r K)
    (ord : J.start < I.start) (ord' : I'.start < K.start)
    (upper : I.width + 62*p ≤ n*p + J.contact I) :
    21*p + I'.contact K < I'.width := by
  obtain ⟨old,now⟩ := ed.bars sel hn
  have lt : (I.reflect A.length).start < (J.reflect A.length).start := by
    have := left.order old ord
    have := old.bound
    simp only [Span.reflect];omega
  have gt : (K.reflect B.length).start < (I'.reflect B.length).start := by
    have := now.order right ord'
    have := right.bound
    simp only [Span.reflect];omega
  have h := (ed.mirror sel).mixed_right sel (left.mirror sel) (right.mirror sel) lt gt
    (by rw [Span.reflect_contact left.bound old.bound];exact upper)
  rw [Span.reflect_contact now.bound right.bound] at h
  exact h

end Burnside253.Paths.Square
