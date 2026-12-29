-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CornerCube
import Burnside253.Paired94
import Burnside253.Relate
import Burnside253.TransportReverse
import Burnside253.Face


/-! Matching a set of turns in the refined corner cube with an ordinary
cube starting at a vertex. The proof uses only the realised sides and
the ordered spans, so no 72-period reserve is required on the first cube. -/

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j i' j' N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}

private structure Switched227 (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (b : Bool) (A B : Config m) : Prop where
  center : if b then Square.Side T D (p i) B.w A.w (B.s i) (A.s i)
    else Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ t, On N t → t < i → (A.s t).start = (B.s t).start
  right : ∀ t, On N t → i < t → A.w.length - (A.s t).stop = B.w.length - (B.s t).stop

private theorem Cube227.switched (g : Cube227 T D hn N p O) (hi : On N i) (bit : a i = true) :
    Switched227 T D N p i (x i) (g.v (renameBits x (Function.update a i false)))
      (g.v (renameBits x a)) := by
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
    exact ⟨e.side,fun t ht lt => (e.left t ht lt).same,
      fun t ht gt => Front.same (e.right t ht gt)⟩
  · have k : renameBits x a i = false := by simp [renameBits,z,bit,swap]
    rw [← k,Function.update_eq_self] at e
    exact ⟨e.side,fun t ht lt => (e.left t ht lt).same.symm,
      fun t ht gt => (Front.same (e.right t ht gt)).symm⟩

private theorem Switched227.pair {u v : Bool} (l : Switched227 T D N p i u A A')
    (r : Switched227 T D M q j v B B') (h : MatchSites N M A B i j)
    (oa : Ordered (nextRoots T hn) N p A) (ob : Ordered (nextRoots T hn) M q B)
    (oa' : Ordered (nextRoots T hn) N p A') (ob' : Ordered (nextRoots T hn) M q B')
    (sel : D.Rel = Selection.nextRel T k) (word : A.w = B.w)
    (both : u = true → v = true → ReturnUnique T D) :
    A'.w = B'.w ∧ ∀ i' j', MatchSites N M A B i' j' → MatchSites N M A' B' i' j' := by
  obtain ⟨sp,pr⟩ := h.span_period oa ob word
  have one := l.center
  have two := r.center
  rw [word,sp,pr] at one
  have center : A'.w = B'.w ∧ A'.s i = B'.s j := by
    cases u <;> cases v <;> simp only [↓reduceIte,Bool.false_eq_true] at one two
    · have e := multiplier one two rfl rfl
      rw [mul_assoc,inv_mul_cancel,mul_one] at e
      have w := (T.toTower.cls_eq_iff le_rfl).mp e.symm
      rw [T.ih6 k le_rfl _ one.can,T.ih6 k le_rfl _ two.can] at w
      have first := one.fixed_start two sel rfl rfl
      have a' := oa'.bar i h.1
      rw [w] at a'
      exact ⟨w,(a'.inject (ob'.bar _ h.2.1) first).1⟩
    · obtain ⟨w,s⟩ := Transport.undo_side two one sel
      exact ⟨w.symm,s.symm⟩
    · exact Transport.undo_side one two sel
    · exact both rfl rfl one two
  refine ⟨center.1,?_⟩
  intro i' j' h'
  refine ⟨h'.1,h'.2.1,?_⟩
  rcases lt_trichotomy i' i with lt|eq|gt
  · exact (l.left _ h'.1 lt).symm.trans (h'.2.2.trans
      (r.left _ h'.2.1 ((h'.lt h oa ob).mp lt)))
  · rw [eq,(h'.eq_iff h oa ob).mp eq,center.2]
  · have st : A'.w.length - (A'.s i').stop = B'.w.length - (B'.s j').stop := by
      rw [← l.right _ h'.1 gt,← r.right _ h'.2.1 ((h.lt h' oa ob).mp gt),word,
        h'.span oa ob word]
    have a' := oa'.bar i' h'.1
    rw [center.1] at a' st
    exact congrArg Span.start (a'.ends (ob'.bar j' h'.2.1) st)

noncomputable def Cube.corner (g : Cube T D hn N p O) : Cube227 T D hn N p O :=
  ⟨rules227 g.rules.selected,g.v,fun x => (g.reach x).refined g.rules.selected⟩

namespace Cube227
variable (g : Cube227 T D hn N p O) (f : Cube227 T D hn M q Y)

theorem relate_of {a b : State} (word : (g.v x).w = (f.v y).w)
    (bits : MatchBits N M (g.v x) (f.v y) a b)
    (both : ∀ i j, MatchSites N M (g.v x) (f.v y) i j → x i = true → y j = true →
      ReturnUnique T D) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
    ∀ i j, MatchSites N M (g.v x) (f.v y) i j →
      MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j := by
  by_cases h : ∃ i, i ∈ active N a
  · obtain ⟨i,mi⟩ := h
    obtain ⟨hi,ai⟩ := mem_active.mp mi
    obtain ⟨j,hij⟩ := bits.2.1 i hi ai
    have bj := (bits.1 i j hij).symm.trans ai
    obtain ⟨w,s⟩ := relate_of word
      (bits.clear hij (g.valid x).toOrdered (f.valid y).toOrdered) both
    have t := (g.switched (x:=x) hi ai).pair (f.switched (x:=y) hij.2.1 bj) (s _ _ hij)
      (g.valid _).toOrdered (f.valid _).toOrdered (g.valid _).toOrdered (f.valid _).toOrdered
      g.rules.selected w (both i j hij)
    exact ⟨t.1,fun u v e => t.2 _ _ (s _ _ e)⟩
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
    have fb : f.v (renameBits y b) = f.v y := by
      apply f.agree
      intro t ht
      rw [renameBits,nb t ht]
      cases y t <;> rfl
    rw [ga,fb]
    exact ⟨word,fun _ _ e => e⟩
termination_by (active N a).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

/-- The second cube may have an entirely different number of sites,
and its periods and priority data need not be indexed in the same way. -/
theorem relate_zero (word : (g.v x).w = Y.w) (bits : MatchBits N M (g.v x) Y a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
    ∀ i j, MatchSites N M (g.v x) Y i j →
      MatchSites N M (g.v (renameBits x a)) (f.v b) i j := by
  have hb : renameBits zero b = b := rfl
  simpa only [f.start,hb] using g.relate_of f (x:=x) (y:=zero) (a:=a) (b:=b)
    (by rw [f.start]; exact word) (by rw [f.start]; exact bits)
    (fun _ _ _ _ bad => by cases bad)

end Cube227
end Burnside253.Paths.Track
