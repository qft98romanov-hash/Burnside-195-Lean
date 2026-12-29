-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Paired94
import Burnside253.GapShield

/-! Order of *all* sites of two cubes in their common text is
preserved under simultaneous switches of corresponding pairs. In
particular, the gap containing an unmatched bar does not change. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j u v N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

private theorem order_reflect (va : Ordered F N p A) (vb : Ordered F M q B)
    (word : A.w = B.w) (hi : On N i) (hj : On M j) :
    B.w.length - (B.s j).stop < A.w.length - (A.s i).stop ↔
      (A.s i).start < (B.s j).start := by
  have bar := va.bar i hi
  rw [word] at bar ⊢
  exact GapShield.reflect_lt bar (vb.bar _ hj)

private theorem change_offsets (g : Cube T D hn N p O) (x : State)
    (hi : On N i) (bit : a i = true) :
    let V := g.v (renameBits x (Function.update a i false))
    let W := g.v (renameBits x a)
    (∀ t, On N t → t < i → (V.s t).start = (W.s t).start) ∧
    (∀ t, On N t → i < t → V.w.length - (V.s t).stop = W.w.length - (W.s t).stop) := by
  dsimp only
  have e := g.pair hi (renameBits x a)
  have m : renameBits x (Function.update a i false) =
      Function.update (renameBits x a) i (x i) := by
    funext j
    by_cases h : j = i
    · subst j; simp [renameBits]; cases x i <;> rfl
    simp [renameBits,h]
  rw [m]
  cases z : x i
  · have k : renameBits x a i = true := by simp [renameBits,z,bit]
    rw [← k,Function.update_eq_self] at e
    exact ⟨fun t ht lt => (e.left t ht lt).same,
      fun t ht gt => Front.same (e.right t ht gt)⟩
  · have k : renameBits x a i = false := by simp [renameBits,z,bit,swap]
    rw [← k,Function.update_eq_self] at e
    exact ⟨fun t ht lt => (e.left t ht lt).same.symm,
      fun t ht gt => (Front.same (e.right t ht gt)).symm⟩


private theorem across_pair
    (va : Ordered F N p A) (vb : Ordered F M q B)
    (va' : Ordered F N p A') (vb' : Ordered F M q B')
    (word : A.w = B.w) (word' : A'.w = B'.w)
    (pair : MatchSites N M A B u v) (pair' : MatchSites N M A' B' u v)
    (la : ∀ t, On N t → t < u → (A.s t).start = (A'.s t).start)
    (ra : ∀ t, On N t → u < t → A.w.length - (A.s t).stop = A'.w.length - (A'.s t).stop)
    (lb : ∀ t, On M t → t < v → (B.s t).start = (B'.s t).start)
    (rb : ∀ t, On M t → v < t → B.w.length - (B.s t).stop = B'.w.length - (B'.s t).stop)
    (hi : On N i) (hj : On M j) :
    (A.s i).start < (B.s j).start ↔ (A'.s i).start < (B'.s j).start := by
  rcases lt_trichotomy i u with lt|rfl|gt
  · by_cases le : j < v
    · rw [la _ hi lt,lb _ hj le]
    have l := va.lt _ _ hi pair.1 lt
    have l' := va'.lt _ _ hi pair'.1 lt
    rw [pair.2.2] at l
    rw [pair'.2.2] at l'
    rcases eq_or_lt_of_le (le_of_not_gt le) with rfl|le'
    · exact iff_of_true l l'
    exact iff_of_true (l.trans (vb.lt _ _ pair.2.1 hj le'))
      (l'.trans (vb'.lt _ _ pair'.2.1 hj le'))
  · rw [pair.2.2,pair'.2.2]
    rcases lt_trichotomy j v with lt|rfl|gt
    · exact iff_of_false (vb.lt _ _ hj pair.2.1 lt).not_gt (vb'.lt _ _ hj pair'.2.1 lt).not_gt
    · simp
    exact iff_of_true (vb.lt _ _ pair.2.1 hj gt) (vb'.lt _ _ pair'.2.1 hj gt)
  · by_cases le : v < j
    · rw [← order_reflect va vb word hi hj,← order_reflect va' vb' word' hi hj,
        rb _ hj le,ra _ hi gt]
    have r := va.lt _ _ pair.1 hi gt
    have r' := va'.lt _ _ pair'.1 hi gt
    rw [pair.2.2] at r
    rw [pair'.2.2] at r'
    rcases eq_or_lt_of_le (le_of_not_gt le) with rfl|le'
    · exact iff_of_false r.not_gt r'.not_gt
    exact iff_of_false ((vb.lt _ _ hj pair.2.1 le').trans r).not_gt
      ((vb'.lt _ _ hj pair'.2.1 le').trans r').not_gt

theorem Contact.start_iff {a b : State} (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hi : On N i) (hj : On M j) :
    ((g.v x).s i).start < (Y.s j).start ↔
      ((g.v (renameBits x a)).s i).start < ((f.v b).s j).start := by
  by_cases h : ∃ u, u ∈ active N a
  · obtain ⟨u,mu⟩ := h
    obtain ⟨hu,au⟩ := mem_active.mp mu
    obtain ⟨v,uv⟩ := bits.2.1 u hu au
    have bv := (bits.1 u v uv).symm.trans au
    have before := bits.clear uv (g.valid x).toOrdered f.pin_start
    have ret := start_iff c before hi hj
    obtain ⟨w,fw⟩ := c.after_iff before
    obtain ⟨w',fw'⟩ := c.after_iff bits
    obtain ⟨la,ra⟩ := change_offsets g x hu au
    obtain ⟨lb,rb⟩ := change_offsets f zero uv.2.1 bv
    exact ret.trans (across_pair (g.valid _).toOrdered (f.valid _).toOrdered
      (g.valid _).toOrdered (f.valid _).toOrdered w w' ((fw _ _).mp uv) ((fw' _ _).mp uv)
      la ra lb rb hi hj)
  · have na : ∀ i, On N i → a i = false := by
      intro t ht
      cases e : a t
      · rfl
      exact (h ⟨t,mem_active.mpr ⟨ht,e⟩⟩).elim
    have nb : ∀ j, On M j → b j = false := by
      intro t ht
      cases e : b t
      · rfl
      obtain ⟨i,r⟩ := bits.2.2 _ ht e
      exact (h ⟨i,mem_active.mpr ⟨r.1,(bits.1 _ _ r).trans e⟩⟩).elim
    have ga : g.v (renameBits x a) = g.v x := by
      apply g.agree
      intro t ht
      rw [renameBits,na t ht]
      cases x t <;> rfl
    have fb : f.v b = Y := (f.agree (y:=zero) nb).trans f.start
    rw [ga,fb]
termination_by (active N a).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mu

theorem Contact.reverse_start_iff (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hi : On N i) (hj : On M j) :
    (Y.s j).start < ((g.v x).s i).start ↔
      ((f.v b).s j).start < ((g.v (renameBits x a)).s i).start := by
  have lt := c.start_iff bits hi hj
  have eq := (c.after_iff bits).2 i j
  simp only [MatchSites,hi,hj,true_and] at eq
  omega

theorem Contact.gap_iff (c : Contact g f x) (bits : MatchBits N M (g.v x) Y a b)
    (hj : On M j) (u : ℕ) :
    Gap N (g.v x) u (Y.s j) ↔ Gap N (g.v (renameBits x a)) u ((f.v b).s j) := by
  constructor
  · intro h
    exact ⟨h.le,fun i hi le => (c.start_iff bits hi hj).mp (h.left i hi le),
      fun i hi lt => (c.reverse_start_iff bits hi hj).mp (h.right i hi lt)⟩
  intro h
  exact ⟨h.le,fun i hi le => (c.start_iff bits hi hj).mpr (h.left i hi le),
    fun i hi lt => (c.reverse_start_iff bits hi hj).mpr (h.right i hi lt)⟩

end Burnside253.Paths.Track
