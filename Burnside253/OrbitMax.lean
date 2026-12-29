-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OrbitCore

/-! A mark of largest period among all strict marks yields a phase. -/
namespace Burnside253.Paths.Track.Orbit
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar Rich Label span)
variable {m n k N l v d q r i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {F : Roots (Fin m × Bool)} {L R a Z W : Wd m} {X : Config m} {p : ℕ → ℕ}
    {I J K : Span}

theorem skip {s : ℕ} (a : Bar F W r I) (b : Rich F W q J) (c : Bar F W s K)
    (left : I.start < J.start) (right : J.start < K.start) : I.stop < K.start := by
  have u := (a.contact (LetterBlock.bar b) left).2
  have v := ((LetterBlock.bar b).contact c right).1
  have w := b.width
  have p := (LetterBlock.bar b).pos
  unfold Span.contact Span.stop at u v
  unfold Span.stop
  omega

theorem top (ri : Rich F W q I) (it : inner l v I)
    (maximal : ∀ r J, Rich F W r J → inner l v J → r ≤ q) : Phase F W l v q I := by
  intro J _ _ rj jt pad
  have b := LetterBlock.bar rj
  have pos := b.pos
  right
  intro s K c rk
  constructor
  · intro lt
    rcases le_or_gt K.start l with e|e
    · obtain ⟨z,S,rs,first,second⟩ := pad.1
      have := skip c rs b (by omega) second
      unfold Span.contact
      omega
    have m := maximal _ _ rk ⟨e,(c.order b lt).trans jt.2⟩
    have := c.smaller_contact b lt
    omega
  intro lt
  rcases le_or_gt (l+10*v) K.stop with e|e
  · obtain ⟨z,S,rs,first,second⟩ := pad.2
    have last : S.start < K.start := by
      rcases lt_trichotomy S.start K.start with p|p|p
      · exact p
      · have := ((LetterBlock.bar rs).inject c p).1
        subst S
        omega
      have := c.order (LetterBlock.bar rs) p
      omega
    have := skip b rs c first last
    unfold Span.contact
    omega
  have m := maximal _ _ rk ⟨jt.1.trans lt,e⟩
  have := b.smaller_contact c lt
  omega

theorem has_phase (ri : Rich F W q I) (it : inner l v I) :
    ∃ r J, Rich F W r J ∧ inner l v J ∧ Phase F W l v r J := by
  classical
  let P (r : ℕ) := ∃ J, Rich F W r J ∧ inner l v J
  let d := Nat.findGreatest P W.length
  have upper (r J) (rj : Rich F W r J) (jt : inner l v J) : r ≤ d := by
    have b := (LetterBlock.bar rj).bound
    have m := rj.width
    unfold Span.stop at b
    by_contra! lt
    exact Nat.findGreatest_is_greatest (P:=P) lt (by omega) ⟨J,rj,jt⟩
  have pos := (LetterBlock.bar ri).pos.trans_le (upper _ _ ri it)
  obtain ⟨J,rj,jt⟩ : P d := Nat.findGreatest_of_ne_zero (P:=P) (n:=W.length) rfl pos.ne'
  exact ⟨_,_,rj,jt,top rj jt upper⟩

end Burnside253.Paths.Track.Orbit
