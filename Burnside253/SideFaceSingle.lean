-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideFaceCut

/-! An isolated turn can use the very same suffix as a left face.
A guard in that suffix leaves at least one letter beyond the image. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k z f c π d t e f₀ c₀ p : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {one : 1 ≤ n} {O Y Z : Config m} {F : Roots (Fin m × Bool)} {A B : Wd m}

/-- Transfer ten-freeness from a translated interval, allowing either
endpoint of the source interval to be cut off. -/
theorem face_side (h : Geometry.Side F.family A f₀ c₀)
    (room : f₀+(c-f) ≤ c₀)
    (keep : ∀ j, j < c-f → A[f₀+j]? = B[f+j]?) :
    Geometry.Side F.family B f c := by
  intro x cx a u lower upper rd
  apply h x cx (f₀+(a-f)) u (by omega) (by omega)
  intro j hj
  rw [Nat.add_assoc,keep (a-f+j) (by omega),← Nat.add_assoc,Nat.add_sub_of_le lower]
  exact rd j hj

theorem face_before (h : Geometry.Side F.family A f c)
    (gate : ClearGate F A t e) (le : f ≤ t) : c < e := by
  obtain ⟨x,cx,len,rd⟩ := gate
  by_contra! bad
  have := h.bound cx rd le bad
  omega

/-- The coordinates in the single-turn word are recorded existentially,
since comparisons of the isolated turn will use its literal suffix. -/
def SingleFace (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Z : Config m) (z π : ℕ) : Prop :=
  ∃ d f c, (O.s z).stop ≤ π ∧ π ≤ O.w.length ∧
    f ≤ c ∧ c ≤ Z.w.length ∧ (Z.s z).start+11*d ≤ f ∧
    f ≤ (Z.s z).stop ∧ (Z.s z).stop < f+10*d ∧
    Z.w.drop c = O.w.drop π ∧
    Geometry.Side (nextRoots T one).family Z.w f c ∧
    Geometry.Side (nextRoots T one).family Z.w f (Z.s z).stop

theorem SingleFace.of_cut (h : Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f c π) :
    SingleFace T one O Z z π :=
  ⟨p,f,c,h.old,h.pos,h.cut,h.bound,h.inner,h.stop,h.short,h.suffix,h.output,h.extended⟩

theorem SingleFace.prefix (h : SingleFace T one O Z z π) :
    ∃ P : Wd m, Z.w = P ++ O.w.drop π ∧
      ∀ t e, π ≤ t → ClearGate (nextRoots T one) O.w t e →
        (Z.s z).stop < P.length + (e-π) := by
  obtain ⟨_,f,c,_,_,fc,bound,_,_,_,suff,_,side⟩ := h
  refine ⟨Z.w.take c,by rw [←suff,List.take_append_drop],?_⟩
  intro t e le gate
  rw [List.length_take,min_eq_left bound]
  by_contra! bad
  have part : Geometry.Side (nextRoots T one).family Z.w c (Z.s z).stop :=
    fun x cx a u lo hi => side x cx a u (fc.trans lo) hi
  have back : Geometry.Side (nextRoots T one).family O.w π e := by
    refine face_side part bad ?_
    intro j hj
    have keep := congrArg (fun w => w[j]?) suff
    simp only [List.getElem?_drop] at keep
    exact keep
  exact (lt_irrefl _) (face_before back gate le)

/-- The additional width beyond the residual is identical in the
single turn and at the displayed end of the copy. -/
def ExactFace (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (one : 1 ≤ n)
    (O Y Z : Config m) (z p f c π d : ℕ) : Prop :=
  ∃ f₀ c₀, Square.FaceCut T D one O.w Z.w (O.s z) (Z.s z) p f₀ c₀ π ∧
    (Z.s z).stop + f = (Y.s z).stop + f₀ ∧
    c₀ + f = c + f₀ ∧
    (∀ j, j < d-f → Z.w[f₀+j]? = Y.w[f+j]?)

theorem ExactFace.single (h : ExactFace T D one O Y Z z p f c π d) :
    SingleFace T one O Z z π := by
  obtain ⟨_,_,cut,_⟩ := h
  exact .of_cut cut

theorem ExactFace.extended (h : ExactFace T D one O Y Z z p f c π d)
    (le : (Y.s z).stop ≤ d) :
    Geometry.Side (nextRoots T one).family Y.w f (Y.s z).stop := by
  obtain ⟨a,b,cut,eq,_,keep⟩ := h
  have := cut.stop
  exact face_side cut.extended (by omega) (fun j hj => keep j (by omega))

/-- If E₃K contains a separator, the whole image and its next letter
are strictly before the chosen suffix coordinate in the isolated word. -/
theorem ExactFace.before (h : ExactFace T D one O Y Z z p f c π d)
    (le : (Y.s z).stop ≤ d) (gate : ClearGate (nextRoots T one) Y.w t e)
    (early : f ≤ t) {q : ℕ} (late : e ≤ c+(q-π)) :
    ∃ P : Wd m, Z.w = P ++ O.w.drop π ∧ (Z.s z).stop < P.length+(q-π) := by
  have lt := face_before (h.extended le) gate early
  obtain ⟨a,b,cut,eq,eq',_⟩ := h
  refine ⟨Z.w.take b,by rw [←cut.suffix,List.take_append_drop],?_⟩
  rw [List.length_take,min_eq_left cut.bound]
  omega

end Burnside253.Paths.Track
