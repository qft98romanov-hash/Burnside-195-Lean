-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportRebase

/-! Matching sites in two independently indexed configurations. No
completeness of either list of current images is assumed. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State swap)
open Square (Bar Span)
variable {m n k i j i' j' N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {A B A' B' O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State}
    {F : Roots (Fin m × Bool)}

def MatchSites (N M : ℕ) (A B : Config m) (i j : ℕ) : Prop :=
  On N i ∧ On M j ∧ (A.s i).start = (B.s j).start

namespace MatchSites
variable (h : MatchSites N M A B i j)

theorem symm : MatchSites N M A B i j → MatchSites M N B A j i :=
  fun u => ⟨u.2.1,u.1,u.2.2.symm⟩

include h

theorem span_period (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    A.s i = B.s j ∧ p i = q j := by
  have bar := oa.bar i h.1
  rw [word] at bar
  exact bar.inject (ob.bar j h.2.1) h.2.2

theorem span (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    A.s i = B.s j := (h.span_period oa ob word).1

theorem width (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    (A.s i).width = (B.s j).width := congrArg Span.width (h.span oa ob word)

theorem period (oa : Ordered F N p A) (ob : Ordered F M q B) (word : A.w = B.w) :
    p i = q j := (h.span_period oa ob word).2

theorem lt (h' : MatchSites N M A B i' j') (oa : Ordered F N p A) (ob : Ordered F M q B) :
    i < i' ↔ j < j' := by
  constructor
  · intro le
    have w := oa.lt _ _ h.1 h'.1 le
    rw [h.2.2,h'.2.2] at w
    rcases lt_trichotomy j j' with u|rfl|v
    · exact u
    · exact (lt_irrefl _ w).elim
    · exact (w.not_ge (ob.lt _ _ h'.2.1 h.2.1 v).le).elim
  · intro le
    have w := ob.lt _ _ h.2.1 h'.2.1 le
    rw [← h.2.2,← h'.2.2] at w
    rcases lt_trichotomy i i' with u|rfl|v
    · exact u
    · exact (lt_irrefl _ w).elim
    · exact (w.not_ge (oa.lt _ _ h'.1 h.1 v).le).elim

theorem eq_iff (h' : MatchSites N M A B i' j') (oa : Ordered F N p A) (ob : Ordered F M q B) :
    i = i' ↔ j = j' := by
  have := h.lt h' oa ob
  have := h'.lt h oa ob
  omega

theorem right_unique (h' : MatchSites N M A B i j') (ob : Ordered F M q B) : j = j' := by
  have eq := h.2.2.symm.trans h'.2.2
  rcases lt_trichotomy j j' with lo|e|hi
  · exact ((ob.lt _ _ h.2.1 h'.2.1 lo).ne eq).elim
  · exact e
  · exact ((ob.lt _ _ h'.2.1 h.2.1 hi).ne eq.symm).elim

theorem left_unique (h' : MatchSites N M A B i' j) (oa : Ordered F N p A) : i = i' :=
  h.symm.right_unique h'.symm oa

end MatchSites

/-- The bit masks coincide on matched sites and are supported only on
these sites. Outside the two lists their values are irrelevant. -/
def MatchBits (N M : ℕ) (A B : Config m) (a b : State) : Prop :=
  (∀ i j, MatchSites N M A B i j → a i = b j) ∧
  (∀ i, On N i → a i = true → ∃ j, MatchSites N M A B i j) ∧
  (∀ j, On M j → b j = true → ∃ i, MatchSites N M A B i j)

theorem MatchBits.clear (bits : MatchBits N M A B a b)
    (site : MatchSites N M A B i j) (oa : Ordered F N p A) (ob : Ordered F M q B) :
    MatchBits N M A B (Function.update a i false) (Function.update b j false) := by
  refine ⟨?_,?_,?_⟩
  · intro u v h
    by_cases e : u = i
    · rw [e,(h.eq_iff site oa ob).mp e,Function.update_self,Function.update_self]
    · rw [Function.update_of_ne e,Function.update_of_ne (mt (h.eq_iff site oa ob).mpr e)]
      exact bits.1 _ _ h
  · intro u hu eq
    by_cases e : u = i
    · simp [e] at eq
    · rw [Function.update_of_ne e] at eq
      exact bits.2.1 u hu eq
  · intro v hv eq
    by_cases e : v = j
    · simp [e] at eq
    · rw [Function.update_of_ne e] at eq
      exact bits.2.2 v hv eq


/-- Injectivity of a turn keeping the marked image, needed only when
both coordinate charts traverse the same edge backwards. -/
def ReturnUnique (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) : Prop :=
  ∀ {U V W : Wd m} {r : ℕ} {I J K : Span},
    Square.Side T D r V U J I → Square.Side T D r W U K I → V = W ∧ J = K

private structure Switched (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
    (N : ℕ) (p : ℕ → ℕ) (i : ℕ) (b : Bool) (A B : Config m) : Prop where
  center : if b then Square.Side T D (p i) B.w A.w (B.s i) (A.s i)
    else Square.Side T D (p i) A.w B.w (A.s i) (B.s i)
  left : ∀ t, On N t → t < i → (A.s t).start = (B.s t).start
  right : ∀ t, On N t → i < t → A.w.length - (A.s t).stop = B.w.length - (B.s t).stop

private theorem Cube.switched (g : Cube T D hn N p O) (hi : On N i) (bit : a i = true) :
    Switched T D N p i (x i) (g.v (renameBits x (Function.update a i false)))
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

private theorem Switched.pair {u v : Bool} (l : Switched T D N p i u A A')
    (r : Switched T D M q j v B B') (h : MatchSites N M A B i j)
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

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D hn M q Y)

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

end Cube
end Burnside253.Paths.Track
