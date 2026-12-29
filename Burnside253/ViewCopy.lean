-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.VertexPeriod
import Burnside253.Anchor

/-! Translate a maximal reading inside a literal power. The two
strict margins let us copy the two blocking letters as well. No
threshold beyond the definition of a bar is needed. -/
namespace Burnside253.Paths.Square
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
variable {m d h : ℕ} {D : Roots (Fin m × Bool)} {I : Span} {Y F a G : Wd m}

private theorem shifted_letter (w : Y = F++(List.replicate h a).flatten++G)
    (j : ℕ) (lo : F.length ≤ j) (hi : j+a.length < F.length+h*a.length) :
    Y[j]? = Y[j+a.length]? := by
  have eq := Track.block_letter (z:=j-F.length) w (by omega)
  rw [show F.length+(j-F.length)=j by omega,
      show F.length+(j-F.length+a.length)=j+a.length by omega] at eq
  exact eq

theorem Bar.previous_power (bar : Bar D Y d I) (w : Y = F++(List.replicate h a).flatten++G)
    (start : F.length+a.length < I.start) (stop : I.stop < F.length+h*a.length) :
    ∃ J, Bar D Y d J ∧ J.start+a.length = I.start ∧ J.width = I.width := by
  obtain ⟨⟨long,closed⟩,x,cx,px,run⟩ := bar
  obtain ⟨y,cy,py,align⟩ := D.translate cx a.length 0
  have phase (u : ℕ) : y.letter u = x.letter (u+a.length) := by
    simpa only [Nat.zero_add,Nat.add_comm a.length] using align u
  let J : Span := ⟨I.start-a.length,I.width⟩
  have st : J.start+a.length = I.start := Nat.sub_add_cancel (by omega)
  have en : J.stop+a.length = I.stop := by
    unfold Span.stop
    rw [Nat.add_right_comm,st]
  have bound := run.bound
  have endp : F.length+h*a.length ≤ Y.length := by
    rw [w,List.length_append,List.length_append,length_flatten_replicate]
    omega
  have ord := run.order
  have protect : Closed D Y J.start J.stop := by
    intro z l r cz rd lo hi
    let u := max l (J.start-1)
    let v := min r (J.stop+1)
    obtain ⟨z',cz',_,al⟩ := D.translate cz 0 a.length
    have tr : Reads Y z' (u+a.length) (v+a.length) := by
      unfold u v
      refine ⟨by omega,by omega,?_⟩
      intro j lj hj
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
      rw [al,Nat.zero_add,Nat.add_comm a.length k,← shifted_letter w k (by omega) (by omega)]
      exact rd.at_pos _ (by omega) (by omega)
    have := closed cz' tr (by unfold u;omega) (by unfold v;omega)
    unfold u v at this
    omega
  refine ⟨J,⟨⟨long,protect⟩,y,cy,py.trans px,⟨⟨Nat.le_add_right _ _,by omega,?_⟩,?_,?_⟩⟩,st,rfl⟩
  · intro j hj he
    rw [shifted_letter w j (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) (by omega)
  · intro j hj
    rw [shifted_letter w j (by omega) (by unfold Span.stop at stop;omega),phase]
    exact run.left _ (by omega)
  · rw [shifted_letter w J.stop (by have := run.order;omega) (by omega),phase,en]
    exact run.right

/-- Shift forward under the symmetric strict margins. -/
theorem Bar.next_power (bar : Bar D Y d I) (w : Y = F++(List.replicate h a).flatten++G)
    (start : F.length < I.start) (stop : I.stop+a.length < F.length+h*a.length) :
    ∃ J, Bar D Y d J ∧ J.start = I.start+a.length ∧ J.width = I.width := by
  obtain ⟨⟨long,closed⟩,x,cx,px,run⟩ := bar
  obtain ⟨y,cy,py,align⟩ := D.translate cx 0 a.length
  have phase (u : ℕ) : y.letter (u+a.length) = x.letter u := by
    simpa only [Nat.zero_add,Nat.add_comm a.length] using align u
  have bound : F.length+h*a.length ≤ Y.length := by
    rw [w,List.length_append,List.length_append,length_flatten_replicate]
    omega
  let J : Span := ⟨I.start+a.length,I.width⟩
  have st : J.start = I.start+a.length := rfl
  have en : J.stop = I.stop+a.length := by
    unfold Span.stop
    rw [st,Nat.add_right_comm]
  have ord := run.order
  have protect : Closed D Y J.start J.stop := by
    intro z l r cz rd lo hi
    let u := max l (J.start-1)
    let v := min r (J.stop+1)
    obtain ⟨z',cz',_,al⟩ := D.translate cz a.length 0
    have tr : Reads Y z' (u-a.length) (v-a.length) := by
      unfold u v
      refine ⟨by omega,by omega,?_⟩
      intro j lj hj
      have eq : z'.letter j = z.letter (j+a.length) := by
        simpa only [Nat.zero_add,Nat.add_comm a.length] using al j
      rw [shifted_letter w j (by omega) (by omega),eq]
      exact rd.at_pos _ (by omega) (by omega)
    have := closed cz' tr (by unfold u;omega) (by unfold v;omega)
    unfold u v at this
    omega
  refine ⟨J,⟨⟨long,protect⟩,y,cy,py.trans px,⟨⟨Nat.le_add_right _ _,by omega,?_⟩,?_,?_⟩⟩,st,rfl⟩
  · intro j hj he
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
    rw [Nat.add_comm a.length u,←shifted_letter w u (by omega) (by omega),phase]
    exact run.at_pos _ (by omega) (by omega)
  · intro j hj
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show a.length ≤ j by omega)
    rw [Nat.add_comm a.length u,←shifted_letter w u (by omega) (by omega),phase]
    exact run.left _ (by omega)
  · rw [en,←shifted_letter w I.stop (by omega) stop,phase]
    exact run.right

theorem Bar.previous (bar : Bar D Y d I) (w : Y = F++ten a++G)
    (start : F.length+a.length < I.start) (stop : I.stop < F.length+10*a.length) :
    ∃ J, Bar D Y d J ∧ J.start+a.length = I.start ∧ J.width = I.width :=
  bar.previous_power (h:=10) w start stop

end Burnside253.Paths.Square
