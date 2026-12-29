-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowWords

/-! Rigid shifts on actual words, their visible cells and the four-cell
obstruction. A separator pair may have a nonempty gap. -/
namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry

variable {α : Type} {D : Roots α} {P Q V w Z : List α}
  {q v l r s i : Nat} {G : Grid}

/-- A rigid shift contains a separator but cannot itself be read on any
current line. -/
structure Rigid (D : Roots α) (Z : List α) : Prop where
  separator : ∃ b ∈ D.set, (List.replicate 10 b).flatten <:+: Z
  blocked : ∀ b ∈ D.set, ¬FracPower b Z

/-- Every cell of the chosen finite grid is the same literal word Z. -/
structure Cells (w Z : List α) (G : Grid) : Prop where
  width : G.width = Z.length
  at_pos : ∀ i, i < G.size → ∀ j, j < Z.length → w[G.lo i+j]? = Z[j]?

def shifts (P V : List α) (h : Nat) (pos : 0 < V.length) : Grid :=
  ⟨P.length+h,V.length,V.length,9,pos,Nat.le_refl _⟩

theorem nine_shifts (P Q V : List α) {h : Nat} (pos : 0 < V.length) (hh : h ≤ V.length) :
    Cells (P++(List.replicate 10 V).flatten++Q) (V.rotate h) (shifts P V h pos) := by
  constructor
  · rw [List.length_rotate]; rfl
  intro i hi j hj
  change i < 9 at hi
  change (P++(List.replicate 10 V).flatten++Q)[P.length+h+i*V.length+j]? = _
  have bound := Nat.mul_le_mul_right V.length (show i ≤ 8 by omega)
  rw [show P.length+h+i*V.length+j = P.length+(j+h+i*V.length) by omega,
    at_middle P _ Q (by rw [length_flatten_replicate]; rw [List.length_rotate] at hj; omega),
    Sec72.getElem?_pow (by rw [List.length_rotate] at hj; omega),
    periodic_add_mul (pw_add_length V),← pw_of_lt hj,Sec72.pw_rotate]

theorem Cells.not_line (cells : Cells w Z G) (rigid : Rigid D Z)
    (hi : i < G.size) {y : Line α} (cy : D.family.current y)
    (rd : Reads w y l r) (hl : l ≤ G.lo i) (hr : G.hi i ≤ r) : False := by
  obtain ⟨b,hb,a,rfl⟩ := cy
  apply rigid.blocked _ hb
  apply fracPower_of_letters (D.primitive _ hb).length_pos (ρ:=a+G.lo i)
  intro j hj
  rw [← cells.at_pos i hi j hj,
    rd.at_pos _ (by omega) (by unfold Grid.hi at hr; have := cells.width; omega),
    lineOf_pw,Nat.add_assoc]

/-- Locate the separator at actual positions inside any grid cell. -/
theorem Cells.pin (cells : Cells w Z G) (rigid : Rigid D Z)
    (hi : i < G.size) (hr : G.hi i ≤ w.length) :
    ∃ y z, D.family.current y ∧ G.lo i ≤ z ∧ z+10*y.p ≤ G.hi i ∧ Reads w y z (z+10*y.p) := by
  obtain ⟨b,hb,L,R,he⟩ := rigid.separator
  let T := (List.replicate 10 b).flatten
  let z := G.lo i+L.length
  have hlen : Z.length = L.length+10*b.length+R.length := by
    rw [← he,List.length_append,List.length_append,length_flatten_replicate]
  have hhi : z+10*b.length ≤ G.hi i := by
    rw [Grid.hi,cells.width]; unfold z; omega
  obtain ⟨u,align'⟩ := align (D.primitive _ hb) 0 0 z
  refine ⟨lineOf b (D.primitive _ hb) u,z,⟨b,hb,u,rfl⟩,by unfold z; omega,hhi,?_⟩
  change Reads w _ z (z+10*b.length)
  refine ⟨by omega,by omega,?_⟩
  intro t ht h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hj : j < 10*b.length := by omega
  have eq := cells.at_pos i hi (L.length+j) (by omega)
  rw [← he,at_middle L _ R (by rw [length_flatten_replicate]; omega),Sec72.getElem?_pow hj] at eq
  rw [align',lineOf_pw,Nat.zero_add,Nat.zero_add]
  unfold z
  rw [Nat.add_assoc,eq]

theorem Cells.no_whole (cells : Cells w Z G) (rigid : Rigid D Z) (hr : r ≤ w.length)
    (part : (∃ y, D.family.current y ∧ Reads w y l r) ∨ Side D.family w l r) :
    G.whole l r = 0 := by
  by_contra! bad
  unfold Grid.whole at bad
  obtain ⟨hi,hl,he⟩ := (G.contains_iff (a:=l) (b:=r) (i:=G.starts l)).mpr ⟨le_rfl,by omega⟩
  rcases part with ⟨y,cy,rd⟩ | free
  · exact cells.not_line rigid hi cy rd hl he
  · obtain ⟨u,z,cu,hz,hz',rd⟩ := cells.pin rigid hi (by omega)
    have := free.bound cu rd (by omega) (by omega)
    omega


variable {c : Nat} {mark : Nat → Nat → Prop}

/-- The two-separator comparison used by the manuscript's four-cell
argument. Unlike ArmWords.clear this also allows a gap between powers. -/
def PairClear (D : Roots α) (w : List α) (l r : Nat) (mark : Nat → Nat → Prop) : Prop :=
  ∀ y z a b, D.family.current y → D.family.current z → l ≤ a → a+10*y.p ≤ b →
    b+10*z.p ≤ r → Reads w y a (a+10*y.p) → Reads w z b (b+10*z.p) →
      ∃ L R, mark L R ∧ L < b+10*z.p ∧ a < R

/-- One comparison principle suffices for both the 22-period argument
and the four-cell argument. -/
theorem PairClear.adjacent (h : PairClear D w l r mark)
    (y : Line α) (cy : D.family.current y) (z : Nat) (hl : l ≤ z)
    (hr : z+20*y.p ≤ r) (rd : Reads w y z (z+20*y.p)) :
    ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R := by
  obtain ⟨L,R,m,hL,hR⟩ := h y y z (z+10*y.p) cy cy hl le_rfl (by omega)
    (rd.restrict le_rfl (by omega) (by omega))
    (rd.restrict (by omega) (by omega) (by omega))
  exact ⟨L,R,m,by omega,hR⟩

theorem next_cell (G : Grid) (j : Nat) : G.hi j ≤ G.lo (j+1) := by
  rw [Grid.hi,Grid.lo,Grid.lo,Nat.add_mul,Nat.one_mul]
  have := G.fits
  omega

/-- The two middle separators of four consecutive cells force a mark.
Entry through either end contains an entire rigid cell. A mark confined
to the interior violates shortness. The endpoints of the mark may be
clipped to the arm. -/
theorem Cells.four (cells : Cells w Z G) (rigid : Rigid D Z)
    (hr : r ≤ w.length) (arm : ArmWords D w l r c mark)
    (pair : PairClear D w l r mark) : G.whole l r ≤ 3 := by
  by_contra! bad
  unfold Grid.whole at bad
  let k := G.starts l
  have sub (j : Nat) (lo : k ≤ j) (hi : j ≤ k+3) :
      j < G.size ∧ l ≤ G.lo j ∧ G.hi j ≤ r := by
    apply G.contains_iff.mpr
    unfold k at *
    omega
  obtain ⟨i₀,l₀,r₀⟩ := sub k le_rfl (by omega)
  obtain ⟨i₁,l₁,r₁⟩ := sub (k+1) (by omega) (by omega)
  obtain ⟨i₂,l₂,r₂⟩ := sub (k+2) (by omega) (by omega)
  obtain ⟨i₃,l₃,r₃⟩ := sub (k+3) (by omega) le_rfl
  obtain ⟨y,a,cy,la,ra,ry⟩ := cells.pin rigid i₁ (by omega)
  obtain ⟨z,b,cz,lb,rb,rz⟩ := cells.pin rigid i₂ (by omega)
  have e₁ := next_cell G k
  have e₂ : G.hi (k+1) ≤ G.lo (k+2) := next_cell G (k+1)
  have e₃ : G.hi (k+2) ≤ G.lo (k+3) := next_cell G (k+2)
  obtain ⟨L,R,m,hL,hR⟩ := pair y z a b cy cz (by omega) (by omega) (by omega) ry rz
  obtain ⟨u,cu,extent,rd⟩ := arm.project L R m (by omega) (by omega)
  have left : l < L := by
    by_contra! no
    exact cells.not_line rigid i₀ cu rd (by omega) (by omega)
  have right : R < r := by
    by_contra! no
    exact cells.not_line rigid i₃ cu rd (by omega) (by omega)
  rw [Nat.max_eq_right (Nat.le_of_lt left),Nat.min_eq_right (Nat.le_of_lt right)] at rd
  exact Nat.not_lt_of_ge (extent left right)
    (arm.short u cu L R (by omega) (by omega) rd)


/-- This predicate includes empty pieces without requiring an arbitrary
choice of a current root for the empty word. -/
def Outer (D : Roots α) (w : List α) (l r : Nat) : Prop :=
  (∃ y, D.family.current y ∧ Reads w y l r) ∨ Side D.family w l r

theorem Outer.empty (D : Roots α) (w : List α) (l : Nat) : Outer D w l l := by
  right
  intro y _ a _ ha h
  have := y.pos
  omega

/-- A literal occurrence of a fractional power gives an outer piece. -/
theorem Outer.frac {L M R b : List α} (hb : b ∈ D.set) (hf : FracPower b M) :
    Outer D (L++M++R) L.length (L.length+M.length) := by
  obtain ⟨u,hu⟩ := (frac_iff (D.primitive _ hb) L M R).mp hf
  exact .inl ⟨_,⟨b,hb,u,rfl⟩,hu⟩

theorem Outer.free {L M R : List α} (h : Sec72.Free D.set 10 M) :
    Outer D (L++M++R) L.length (L.length+M.length) :=
  .inr (side_of_free D h L R)

/-- The four physical outer cuts force a copy containing at least five
whole consecutive cells. No capacity assumption is used. -/
theorem Cells.five {a b d e : Nat}
    (cells : Cells w Z G) (rigid : Rigid D Z)
    (num : 9 ≤ G.whole a e) (order : b ≤ e ∧ l ≤ e ∧ d ≤ e ∧ e ≤ w.length)
    (left : Outer D w a b) (outL : Outer D w b l)
    (outR : Outer D w r d) (right : Outer D w d e) :
    5 ≤ G.whole l r := by
  have nl := cells.no_whole rigid (by omega : b ≤ w.length) left
  have nr := cells.no_whole rigid order.2.2.2 right
  have ol := cells.no_whole rigid (by omega : l ≤ w.length) outL
  have or' := cells.no_whole rigid (by omega : d ≤ w.length) outR
  exact G.copy (δ:=0) (τ:=0) num (by rw [nl,nr]) ol or'

/-- Rigid shifts are impossible in the prefix case. All requirements
are word-level: the two flanks, two sides, free middle and the
two-separator comparison on the only arm. -/
theorem prefix_no_rigid {a b d e z : Nat}
    (cells : Cells w Z G) (num : 9 ≤ G.whole a e)
    (order : a ≤ b ∧ b ≤ l ∧ l ≤ r ∧ r ≤ z ∧ z ≤ d ∧ d ≤ e ∧ e ≤ w.length)
    (left : Outer D w a b) (outL : Outer D w b l)
    (outR : Outer D w z d) (right : Outer D w d e)
    (tail : Outer D w r z) (arm : ArmWords D w l r c mark)
    (pair : PairClear D w l r mark) : ¬ Rigid D Z := by
  intro rigid
  have copy := cells.five rigid num (by omega) left outL outR right
  have m := cells.no_whole rigid (by omega : z ≤ w.length) tail
  have cap := cells.four rigid (by omega : r ≤ w.length) arm pair
  have one := G.one_cut l r z
  omega


/-- End-to-end version for a real prefix window with the original
RankCtx. In particular the four-cell bound is not an input. -/
theorem prefix_literal {C : RankCtx α} {b d z h : Nat}
    (eqRoots : D.set = C.Root)
    (window : w = P++(List.replicate 10 V).flatten++Q)
    (prim : Primitive V) (foreign : V ∉ D.set)
    (none : NoInner C w P.length V.length c) (threshold : 11 ≤ c)
    (order : P.length ≤ b ∧ b ≤ l ∧ l ≤ r ∧ r ≤ z ∧ z ≤ d ∧ d ≤ P.length+10*V.length)
    (left : Outer D w P.length b) (outL : Outer D w b l)
    (outR : Outer D w z d) (right : Outer D w d (P.length+10*V.length))
    (tail : Outer D w r z)
    (visible : ∀ i e, mark i e → VisibleMark C w l r c i e)
    (pair : PairClear D w l r mark)
    (phase : h ≤ V.length) : ¬ Rigid D (V.rotate h) := by
  obtain ⟨v,pv,rd⟩ := ten_reads prim P Q
  have non := foreign_of_nonroot foreign pv rd
  rw [← window,← pv] at rd
  have full : P.length+10*V.length ≤ w.length := by rw [← pv]; exact rd.bound
  rw [← pv] at none
  have arm := projected_arm eqRoots rd non none threshold (by omega : P.length ≤ l)
    (by omega : r ≤ P.length+10*v.p) visible pair.adjacent
  have cells := nine_shifts P Q V prim.length_pos phase
  rw [← window] at cells
  let g := shifts P V h prim.length_pos
  have num : 9 ≤ g.whole P.length (P.length+10*V.length) := by
    apply Grid.nine
    · change P.length ≤ P.length+h; omega
    · change P.length+h ≤ P.length+V.length; omega
    · exact le_rfl
  exact prefix_no_rigid cells num (by omega) left outL outR right tail arm pair

end Burnside253.Windows

