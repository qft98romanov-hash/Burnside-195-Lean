-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.AxisSolve
import Burnside253.Phase203

/-! Transport the clean cuts using the phase at the vertex. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open Descending (State Chain entry)
open Cube (patch)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D E : RankData m}
    {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n}

theorem Marked.of_phase {F : Roots (Fin m × Bool)} {A B : Wd m} {I J : Span} {d : ℕ}
    (h : Marked F A d I 87) (now : Bar F B d J)
    (phase : (A.drop I.start).take d = (B.drop J.start).take d)
    (size : I.width = J.width) : Marked F B d J 87 := by
  obtain ⟨x,cx,px,rx,a,lo,hi,clean⟩ := h
  obtain ⟨_,y,cy,py,ry⟩ := now
  have pos : 0 < d := px ▸ x.pos
  unfold Span.stop at hi
  have eq (t : ℕ) : x.letter (I.start+t) = y.letter (J.start+t) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases lt : t < d
      · have e := congrArg (fun w => w[t]?) phase
        rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,List.getElem?_drop,List.getElem?_drop,
          rx.at_pos _ (by omega) (by unfold Span.stop;omega),ry.at_pos _ (by omega) (by unfold Span.stop;omega)] at e
        exact Option.some.inj e
      rw [show I.start+t = I.start+(t-d)+x.p by omega,
        show J.start+t = J.start+(t-d)+y.p by omega,x.periodic,y.periodic]
      exact ih _ (by omega)
  refine ⟨y,cy,py,ry,J.start+(a-I.start),by omega,by unfold Span.stop;omega,?_⟩
  apply (Line.clean_transfer (x:=x) (y:=y) (s:=a) (t:=J.start+(a-I.start)) (px.trans py.symm) ?_).mp clean
  intro t
  rw [Nat.add_assoc,←eq,show I.start+(a-I.start+t)=a+t by omega]


theorem Cube.mark_equal (g : Cube T D hn N p O) (f : Cube T E hn M q Y)
    (hi : On N i) (hj : On M j) (ph : O.phase p i = Y.phase q j)
    (same : ∀ b, g.leftAt i b = f.leftAt j b)
    (wd : ∀ l b r, g.w (patch i l b r) i = f.w (patch j l b r) j) (l b r : Bool) :
    g.mark (patch i l b r) i 87 ↔ f.mark (patch j l b r) j 87 := by
  have pi := hi.1
  have pj := hj.1
  have per : p i = q j := by rw [←g.phase_length hi,←f.phase_length hj,ph]
  have phase : (g.v (patch i l b r)).phase p i = (f.v (patch j l b r)).phase q j := by
    rw [g.vertex_phase hi,f.vertex_phase hj,g.coord_actual hi,f.coord_actual hj,ph,same]
    simp [patch,show i-1 ≠ i by omega,show j-1 ≠ j by omega]
  have bg := (g.valid (patch i l b r)).bar _ hi
  have bf := (f.valid (patch j l b r)).bar _ hj
  unfold Config.phase at phase
  unfold Cube.mark
  rw [per] at bg phase ⊢
  exact ⟨fun h => h.of_phase bf phase (wd l b r),fun h => h.of_phase bg phase.symm (wd l b r).symm⟩

theorem Records.tags_equal {g : Cube T D hn N p O} {f : Cube T E hn M q Y} {A B : Chain}
    (h : Records g A) (hf : Records f B)
    (hi : On N i) (hj : On M j) (ph : O.phase p i = Y.phase q j)
    (same : ∀ b, g.leftAt i b = f.leftAt j b)
    (wd : ∀ l b r, g.w (patch i l b r) i = f.w (patch j l b r) j) :
    (entry A i).tag = (entry B j).tag := by
  funext l b r
  apply Bool.eq_iff_iff.mpr
  rw [h.tags _ (h.isOn.mpr hi),hf.tags _ (hf.isOn.mpr hj)]
  exact g.mark_equal f hi hj ph same wd l b r

end Burnside253.Paths.Track
