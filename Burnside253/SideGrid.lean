-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearMark
import Burnside253.ClearArmAuto

/-! Compare a source and its fixed extension on a copied subinterval
of the tenfold output. The beginning of the copy is measured by π in
the source and c in the output, and its end in the output by d. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)

variable {m n k N M z f c π d a b e i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O X Y : Config m} {A B U V W F G : Wd m}
    {H : Grid} {D : Roots (Fin m × Bool)}

class Directed (ix : Index D N p O) : Prop where
  all : ∀ d, Forward ix d

instance {ix : Index D N p O} [h : Directed ix] (d : ℕ) : Forward ix d := h.all d

structure GridSlice (A B : Wd m) (c π d : ℕ) : Prop where
  order : c ≤ d
  bound : d ≤ B.length
  oldBound : π+(d-c) ≤ A.length
  copy : ∀ t, t < d-c → A[π+t]? = B[c+t]?

namespace GridSlice
/-- A clean cut can be followed by strictly less than eleven periods
inside a soft stream. Any longer copy would produce a square at the cut. -/
theorem clean_clip (sl : GridSlice A B c π d) (st : Stream12 T one W)
    (eq : B = F++ten W++G) (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} {l t : ℕ} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x l t) (clean : x.clean l)
    (start : π ≤ l) (fit : t ≤ π+(d-c)) : t < l+11*x.p := by
  by_contra! bad
  let P := Transport.part A l (l+11*x.p)
  have bound := rd.bound
  have size : P.length = 11*x.p := by
    unfold P;rw [Transport.size (by omega)];omega
  have pos := x.pos
  have letter (i : ℕ) (lt : i < 11*x.p) : P[i]? = some (x.letter (l+i)) := by
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt (by omega),List.getElem?_drop,rd.at_pos _ (by omega) (by omega)]
  have wp : 0 < W.length := by omega
  have pw0 : FracPower W P := by
    apply fracPower_of_letters wp (ρ:=c-F.length+(l-π))
    intro i lt
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt (by omega),List.getElem?_drop,
      show l+i=π+(l-π+i) by omega,sl.copy _ (by omega),eq,
      show c+(l-π+i) = F.length+(c-F.length+(l-π)+i) by omega,
      at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
      Sec72.getElem?_pow (by omega)]
  have win : 10*x.p < W.length ∧ W.length < 11*x.p := by
    obtain ⟨v,hv,u,rfl⟩ := cx
    have pv : FracPower v P := by
      apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=u+l)
      intro i lt
      rw [size] at lt
      rw [letter i lt,lineOf_pw,Nat.add_assoc]
    exact (st hv pw0 pv).2 size.ge
  let δ := 11*x.p - W.length
  apply clean δ (by unfold δ;omega) (by unfold δ;omega)
  intro i lt
  obtain ⟨z,ff⟩ := pw0.letters
  unfold δ at *
  have same : x.letter (l+(i+W.length)) = x.letter (l+i) := by
    apply Option.some.inj
    rw [←letter _ (by omega),←letter _ (by omega),ff _ (by omega),ff _ (by omega),
      ←Nat.add_assoc,pw_add_length]
  have shift (a : ℕ) : x.letter (a+10*x.p) = x.letter a := by
    simp only [show 10*x.p=x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p+x.p by omega,←Nat.add_assoc,x.periodic]
  rw [←shift,show l+x.p+i-(11*x.p-W.length)+10*x.p=l+(i+W.length) by omega,same]

theorem clean_remainder (sl : GridSlice A B c π d) (st : Stream12 T one W)
    (eq : B = F++ten W++G) (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {u : Marks.Mark (Fin m × Bool)} {t : ℕ} (good : Marks.Good (nextRoots T one).family A u)
    (start : π ≤ u.start) (fit : t ≤ π+(d-c)) (last : t ≤ u.stop) :
    t+36*u.line.p < u.stop := by
  obtain ⟨a,l,h,cx⟩ := good.rich
  have := u.line.pos
  by_cases le : a ≤ t
  · have := sl.clean_clip st eq lo hi good.current (good.run.toReads.restrict l le last) cx (by omega) fit
    omega
  omega



theorem of_prefix (s : GridSlice A B c π d) (pre : U <+: X.w) (src : U <+: A)
    (lo : c ≤ e) (hi : e ≤ d) (fit : π+(e-c) ≤ U.length) : GridSlice X.w B c π e := by
  refine ⟨lo,hi.trans s.bound,fit.trans pre.length_le,?_⟩
  intro t ht
  have bound : π+t < U.length := by omega
  have align : X.w[π+t]? = A[π+t]? := by
    obtain ⟨R,w⟩ := pre
    obtain ⟨Q,v⟩ := src
    rw [←w,←v,List.getElem?_append_left bound,List.getElem?_append_left bound]
  exact align.trans (s.copy t (by omega))

/-- A subreading expressed in the coordinates of the output. -/
theorem transfer (s : GridSlice A B c π d) {x : Line (Fin m × Bool)}
    (cx : D.family.current x) (rd : Reads A x a b)
    (lo : π ≤ a) (hi : b ≤ π+(d-c)) :
    ∃ y, D.family.current y ∧ y.p = x.p ∧ Reads B y (c+(a-π)) (c+(b-π)) := by
  obtain ⟨y,cy,py,align⟩ := D.translate cx π c
  have bound := s.bound
  have ord := s.order
  have le := rd.order
  refine ⟨y,cy,py,by omega,by omega,?_⟩
  intro t lt ht
  have eq := s.copy (t-c) (by omega)
  have line := align (t-c)
  rw [Nat.add_sub_of_le (show c ≤ t by omega)] at eq line
  rw [←eq,line,rd.at_pos _ (by omega) (by omega)]

theorem short (s : GridSlice A B c π d)
    (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x a b) (left : π ≤ a) (right : b ≤ π+(d-c)) :
    b ≤ a+31*x.p := by
  obtain ⟨y,cy,py,read⟩ := s.transfer cx rd left right
  have := s.order
  have := stream.short eq cy read (by omega) (by omega)
  omega

theorem short_clean (s : GridSlice A B c π d)
    (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    {x : Line (Fin m × Bool)} {t : ℕ} (cx : (nextRoots T one).family.current x)
    (rd : Reads A x a b) (left : π ≤ a) (right : b ≤ π+(d-c)) (clean : x.clean t)
    (l : a ≤ t) (r : t+22*x.p ≤ b) (wide : a+22*x.p < b) : False := by
  let P := Transport.part A a b
  have size : P.length = b-a := Transport.size rd.bound
  have letter (i : ℕ) (lt : i < P.length) : P[i]? = some (x.letter (a+i)) := by
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt lt,List.getElem?_drop,rd.at_pos _ (by omega) (by omega)]
  have wp : 0 < W.length := by omega
  have pw : FracPower W P := by
    apply fracPower_of_letters wp (ρ:=c-F.length+(a-π))
    intro i lt
    rw [size] at lt
    unfold P
    rw [Transport.part,List.getElem?_take_of_lt lt,List.getElem?_drop,
      show a+i=π+(a-π+i) by omega,s.copy _ (by omega),eq,
      show c+(a-π+i) = F.length+(c-F.length+(a-π)+i) by omega,
      at_middle F _ G (by rw [ten,length_flatten_replicate];omega),ten,
      Sec72.getElem?_pow (by omega)]
  obtain ⟨y,cy,py,align⟩ := (nextRoots T one).translate cx a 0
  have ry : Reads P y 0 P.length := by
    refine ⟨Nat.zero_le _,le_rfl,?_⟩
    intro i _ lt
    have lin := align i
    rw [zero_add] at lin
    rw [lin,letter i lt]
  have tag : Marked (nextRoots T one) P x.p ⟨0,P.length⟩ 22 := by
    refine ⟨y,cy,py,by simpa only [Span.stop,zero_add] using complete_run ry,t-a,
      Nat.zero_le _,by dsimp [Span.stop];omega,?_⟩
    apply (Line.clean_transfer py (fun i => ?_)).mpr clean
    have lin := align (t-a+i)
    rw [zero_add,show a+(t-a+i)=t+i by omega] at lin
    exact lin
  obtain ⟨v,hv,u,rfl⟩ := cx
  have pv : FracPower v P := by
    apply fracPower_of_letters ((nextRoots T one).primitive _ hv).length_pos (ρ:=u+a)
    intro i lt
    rw [letter _ lt,lineOf_pw,Nat.add_assoc]
  apply stream hv pw pv _ tag
  change a+22*v.length < b at wide
  omega

theorem blocked (s : GridSlice A B c π d)
    (cells : Cells B V H) (rigid : Rigid D V)
    (hj : j < H.size) (lo : c ≤ H.lo j) (hi : H.hi j ≤ d)
    {x : Line (Fin m × Bool)} (cx : D.family.current x)
    (rd : Reads A x a b) (left : a ≤ π+(H.lo j-c)) (right : π+(H.hi j-c) ≤ b) :
    False := by
  have le : H.lo j ≤ H.hi j := Nat.le_add_right .. 
  have sub := rd.restrict (a:=π+(H.lo j-c)) (b:=π+(H.hi j-c)) left (by omega) right
  obtain ⟨y,cy,_,read⟩ := s.transfer cx sub (by omega) (by omega)
  exact cells.not_line rigid hj cy read (by omega) (by omega)

end GridSlice


namespace Index

private theorem grid_bar (ix : Index D N p O) (hi : On N i) :
    Bar D O.w (p i) (O.s i) := by
  obtain ⟨u,hit,s,per⟩ := ix.label hi
  rw [s,per]
  exact Square.marked_bar hit

/-- The overlap with an earlier mark costs less than 11 periods and
the absorbed side less than 10 periods. -/
theorem grid_entry (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π) :
    π < (O.s i).start + 21*p i := by
  have contact := ix.viewer_earlier after on lt
  have width := ix.width_lower after
  obtain ⟨_,x,cx,px,run⟩ := grid_bar ix after
  by_contra! bad
  apply side x cx ((O.s i).start+11*p i) ((O.s i).start+11*p i) (by omega) (by omega)
  intro j hj
  exact run.at_pos _ (by omega) (by unfold Span.stop;omega)

/-- Every later site must reach past the visible copy. This also
covers a putative site stopping in the absorbed side itself. -/
theorem grid_exit (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w B c π d) (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length) :
    π+(d-c) < (O.s i).stop := by
  have select := (dir.all ((O.s i).stop+1)).light _ after (Nat.lt_succ_self _)
  have data : ∃ x, (nextRoots T one).family.current x ∧ x.p = p i ∧
      Run O.w x (O.s i).start (O.s i).stop ∧ ∃ a, (O.s i).start ≤ a ∧
      a+47*x.p ≤ (O.s i).stop ∧ x.clean a ∧
      (a+50*x.p ≤ (O.s i).stop ∨ (O.s z).stop < a+2*x.p) := by
    rcases select with hit|low
    · obtain ⟨x,cx,px,run,a,la,ra,clean⟩ := hit
      exact ⟨x,cx,px,run,a,la,by omega,clean,.inl (by omega)⟩
    obtain ⟨x,cx,px,run,a,la,ra,clean⟩ := ix.rich after
    have less := low _ _ (ix.bar on) (ix.rich on) (ix.lt _ _ on after lt)
    unfold Span.contact at less
    exact ⟨x,cx,px,run,a,la,by omega,clean,.inr (by omega)⟩
  obtain ⟨x,cx,px,run,a,la,ra,clean,extra⟩ := data
  obtain ⟨_,y,cy,_,ry⟩ := grid_bar ix on
  have good : Marks.Good (nextRoots T one).family O.w ⟨x,(O.s i).start,(O.s i).stop⟩ :=
    ⟨cx,run,a,la,ra,clean⟩
  have contact : (O.s z).stop < a+10*x.p :=
    good.before cy ry (ix.strict on after lt).1 (ix.strict on after lt).2 la clean
  have xpos := x.pos
  obtain ⟨r,over,space⟩ : ∃ r : ℕ, (O.s z).stop < a+r*x.p ∧ a+r*x.p+40*x.p ≤ (O.s i).stop := by
    rcases extra with full|small
    · exact ⟨10,contact,by omega⟩
    exact ⟨2,small,by omega⟩
  have start : π < a+r*x.p+10*x.p := by
    by_contra! bad
    apply side x cx (a+r*x.p) (a+r*x.p) (by omega) (by omega)
    intro j hj
    exact run.at_pos _ (by omega) (by omega)
  by_contra! bad
  have rd := run.toReads.restrict (a:=max π (O.s i).start) (b:=(O.s i).stop)
    (le_max_right ..) (by omega) le_rfl
  exact s.short_clean stream eq lo hi cx rd (le_max_left ..) bad
    ((x.clean_mul a (r+10)).mpr clean) (by rw [Nat.add_mul];omega) (by rw [Nat.add_mul];omega) (by omega)

theorem grid_start (ix : Index (nextRoots T one) N p O)
    [dir : Directed ix] (on : On N z) (after : On N i) (lt : z < i)
    (side : Geometry.Side (nextRoots T one).family O.w (O.s z).stop π)
    (s : GridSlice O.w B c π d) (stream : Stream32 T one W) (eq : B = F++ten W++G)
    (lo : F.length ≤ c) (hi : d ≤ F.length+10*W.length)
    (cells : Cells B V H) (rigid : Rigid (nextRoots T one) V)
    (hj : j < H.size) (left : c ≤ H.lo j) (right : H.hi j ≤ d) :
    π+(H.lo j-c) < (O.s i).start := by
  have exit := ix.grid_exit on after lt side s stream eq lo hi
  obtain ⟨_,x,cx,_,run⟩ := grid_bar ix after
  by_contra! bad
  exact s.blocked cells rigid hj left right cx run.toReads bad (by omega)

end Index

end Burnside253.Paths.Track

