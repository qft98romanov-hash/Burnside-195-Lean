-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportRebase
import Burnside253.TrackInitial

/-! # Sites appearing after a single turn

The turned site is still long, hence appears in the new complete list.
Turning that site back restores the old word. Every new unmatched site
is then short, and in fact can only be a neighbour of the inverse turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State)
open Square (Bar Span)
variable {m n k N M i j a t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {A B Y Z O : Config m} {p q : ℕ → ℕ}

namespace Pin

/-- Locate the complete span, including its period, in another list. -/
theorem locate {I : Span} {d : ℕ} (idx : Index F M q Y) (ord : Ordered F M q Y)
    (bar : Bar F Y.w d I) (big : 52*d ≤ I.width) :
    ∃ t, On M t ∧ I = Y.s t ∧ d = q t := by
  obtain ⟨u,hit,pu,su⟩ := bar.hit big
  obtain ⟨t,ht,st,_⟩ := idx.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  exact ⟨t,ht,bar.inject (ord.bar _ ht) (by rw [su];exact st.symm)⟩

/-- Locate the complete span, including its period, in another list. -/
theorem locate51_bar {I : Span} {d : ℕ} (idx : Index F M q Y) (ord : Ordered F M q Y)
    (bar : Bar F Y.w d I) (big : 51*d ≤ I.width) :
    ∃ t, On M t ∧ I = Y.s t ∧ d = q t := by
  have mark : Marked F Y.w d I 47 := Marked.of_long bar (by omega)
  have rich : Square.Rich F Y.w d I := by
    obtain ⟨x,c,rfl,r,m⟩ := mark
    exact ⟨x,c,rfl,r,m⟩
  obtain ⟨u,hit,pu,su⟩ := rich.hit
  obtain ⟨t,ht,st,_⟩ := idx.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  exact ⟨t,ht,bar.inject (ord.bar _ ht) (by rw [su];exact st.symm)⟩

/-- Track the same site forward and backward, without assuming a match
between the two entire lists. The distance to the appropriate outer end
is preserved on each side of the turn. -/
theorem carry (go : Step T D hn N p i A B) (back : Step T D hn M q t Y Z)
    (ai : Ordered (nextRoots T hn) N p A) (bi : Ordered (nextRoots T hn) N p B)
    (yi : Ordered (nextRoots T hn) M q Y) (zi : Ordered (nextRoots T hn) M q Z)
    (wa : A.w = Z.w) (wb : B.w = Y.w)
    (ca : A.s i = Z.s t) (cb : B.s i = Y.s t)
    (hi : On N i) (ht : On M t) (ha : On N a) (hj : On M j)
    (orig : A.s a = Z.s j) : B.s a = Y.s j := by
  have bar := bi.bar a ha
  rw [wb] at bar
  rcases lt_trichotomy a i with lt|eq|gt
  · have cmp := ai.lt _ _ ha hi lt
    rw [orig,ca] at cmp
    have jt : j < t := by
      rcases lt_trichotomy j t with h|rfl|h
      · exact h
      · exact (lt_irrefl _ cmp).elim
      exact ((zi.lt _ _ ht hj h).not_ge cmp.le).elim
    apply (bar.inject (yi.bar j hj) _).1
    rw [← (go.left a ha lt).same,orig,← (back.left j hj jt).same]
  · subst a
    have jt : j = t := by
      rw [ca] at orig
      rcases lt_trichotomy j t with h|h|h
      · have c := zi.lt _ _ hj ht h
        rw [orig] at c
        exact (lt_irrefl _ c).elim
      · exact h
      have c := zi.lt _ _ ht hj h
      rw [orig] at c
      exact (lt_irrefl _ c).elim
    rw [jt,cb]
  have cmp := ai.lt _ _ hi ha gt
  rw [orig,ca] at cmp
  have tj : t < j := by
    rcases lt_trichotomy t j with h|rfl|h
    · exact h
    · exact (lt_irrefl _ cmp).elim
    exact ((zi.lt _ _ hj ht h).not_ge cmp.le).elim
  have e : A.w.length-(A.s a).stop = B.w.length-(B.s a).stop :=
    Front.same (go.right a ha gt)
  have d : Y.w.length-(Y.s j).stop = Z.w.length-(Z.s j).stop :=
    Front.same (back.right j hj tj)
  rw [wb,wa,orig] at e
  exact bar.ends (yi.bar j hj) (e.symm.trans d.symm)

end Pin

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

include g in
theorem pin_start : Ordered (nextRoots T hn) N p O := by
  have h := (g.valid zero).toOrdered
  rw [g.start] at h
  exact h

theorem pin_step (hi : On N i) :
    Step T D hn N p i O (g.v (patch i false true false)) := by
  have h := g.next (x:=zero) hi rfl
  have eq : Function.update zero i true = patch i false true false := by
    funext a
    by_cases e : a = i <;> simp [patch,zero,e]
  rw [eq,g.start] at h
  exact h

theorem pin_large (hi : On N i) :
    51*p i ≤ g.w (patch i false true false) i := by
  have pos := hi.1
  have h := (g.valid (patch i false true false)).turned i hi (mem_active.mpr ⟨hi,by simp [patch]⟩)
  simpa [w,debt,mem_active,patch,show i-1 ≠ i by omega] using h

/-- One inverse edge works simultaneously for all sites of the new
index. A site is matched when its width at the other end of
this edge reaches the threshold. -/
theorem pin_inverse (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w) :
    ∃ t, On M t ∧ (g.v (patch i false true false)).s i = Y.s t ∧ p i = q t ∧
      O.w = (f.v (patch t false true false)).w ∧
      O.s i = (f.v (patch t false true false)).s t ∧
      ∀ j, On M j →
        52*q j ≤ f.w (patch t false true false) j →
          ∃ a, On N a ∧ ((g.v (patch i false true false)).s a).start = (Y.s j).start := by
  have go := g.pin_step hi
  have bg := (g.valid (patch i false true false)).toOrdered
  have bar := bg.bar _ hi
  rw [word] at bar
  obtain ⟨t,ht,matchY,period⟩ := Pin.locate51_bar iy f.pin_start bar (g.pin_large hi)
  have back := f.pin_step ht
  have zf := (f.valid (patch t false true false)).toOrdered
  have side := go.side
  rw [word,matchY,period] at side
  obtain ⟨word',matchO⟩ := Transport.undo_side side back.side g.rules.selected
  refine ⟨t,ht,matchY,period,word',matchO,?_⟩
  intro j hj
  · intro big
    have other := zf.bar _ hj
    rw [← word'] at other
    obtain ⟨a,ha,same,_⟩ := Pin.locate ix g.pin_start other big
    have moved := Pin.carry go back g.pin_start bg f.pin_start zf word' word
      matchO matchY hi ht ha hj same.symm
    exact ⟨a,ha,by rw [moved]⟩

theorem pin (ix : Index (nextRoots T hn) N p O)
    (iy : Index (nextRoots T hn) M q Y) (hi : On N i)
    (word : (g.v (patch i false true false)).w = Y.w) (hj : On M j)
    (miss : ∀ a, On N a → ((g.v (patch i false true false)).s a).start ≠ (Y.s j).start) :
    ∃ z : State, z j = false ∧ f.w z j < 52*q j := by
  obtain ⟨t,ht,matchY,_,_,_,eq⟩ := g.pin_inverse f ix iy hi word
  have small : f.w (patch t false true false) j < 52*q j := by
    by_contra! big
    obtain ⟨a,ha,st⟩ := eq j hj big
    exact miss _ ha st
  have ne : j ≠ t := by
    rintro rfl
    exact miss i hi (congrArg Span.start matchY)
  exact ⟨_,by simp [patch,ne],small⟩

end Cube
end Burnside253.Paths.Track

