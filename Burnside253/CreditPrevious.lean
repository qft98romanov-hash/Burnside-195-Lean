-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CreditLabel

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
variable {m n k N i j p r t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {A B L : Wd m} {I J : Span} {F : Roots (Fin m × Bool)}
    {O : Config m} {q : ℕ → ℕ}

theorem PriorSmall.index (v : PriorSmall F O.w (q i) (O.s i).start)
    (ix : Index F N q O) (ord : Ordered F N q O) (hi : On N i) :
    On N (i-1) ∧ q (i-1) ≤ q i := by
  obtain ⟨u,K,bar,wide,le,lt,keep,nxt⟩ := v
  obtain ⟨j,hj,rfl,per⟩ := ix.essential wide (keep.essential bar.pos nxt)
  have : j < i := by
    rcases lt_trichotomy j i with h|rfl|h
    · exact h
    · exact (lt_irrefl _ lt).elim
    · exact (not_lt_of_ge (ord.lt _ _ hi hj h).le lt).elim
  have eq : j=i-1 := by
    by_contra bad
    have hk : On N (i-1) := by unfold On at *;omega
    exact nxt _ _ (ord.bar _ hk) (ix.rich hk) (ix.strict hj hk (by omega)).1
      (ix.strict hk hi (by omega)).1
  exact eq ▸ And.intro hj (per.le.trans le)

private theorem copy_before (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (wide : Square.Rich F A r I) : Bar F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨_,x,cx,px,rx⟩ := bar
  have := wide.width
  refine Bar.of_long (by omega) cx px (rx.copy (l:=L.length) ?_ (by omega) b.length_le)
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

private theorem copy_prior (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (rich : Square.Rich F A r I) :
    Square.Rich F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨x,cx,px,rx,rg⟩ := rich
  refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

private theorem copy_full (bar : Bar F A r I) (endOn : Bar F A p J)
    (lt : I.start < J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) (rich : Clean50 F A r I) :
    Clean50 F B r I := by
  have c := (bar.contact endOn lt).2
  unfold Span.contact at c
  obtain ⟨x,cx,px,rx,rg⟩ := rich
  refine ⟨x,cx,px,rx.copy (l:=L.length) ?_ (by omega) b.length_le,rg⟩
  obtain ⟨V,v⟩ := a
  obtain ⟨W,w⟩ := b
  intro i hi
  rw [←v,←w,List.getElem?_append_left hi,List.getElem?_append_left hi]

theorem PriorSmall.transfer (h : PriorSmall F A p I.start) (before : Bar F A p I)
    (after : Bar F B p J) (eq : I.start=J.start) (long : J.start+11*p ≤ L.length)
    (a : L <+: A) (b : L <+: B) : PriorSmall F B p J.start := by
  obtain ⟨u,K,bar,wide,le,lt,keep,nxt⟩ := h
  refine ⟨_,_,copy_before bar before lt (by rw [eq];exact long) a b wide,
    copy_prior bar before lt (by rw [eq];exact long) a b wide,le,by omega,?_,?_⟩
  · rcases keep with full|⟨bound,prev⟩
    · exact .inl (copy_full bar before lt (by rw [eq]; exact long) a b full)
    refine .inr ⟨by omega,?_⟩
    intro r M new_mark large low
    have high : M.start < J.start := by omega
    exact prev _ _ (copy_before new_mark after high long b a large)
      (copy_prior new_mark after high long b a large) low
  intro r M new_mark large low high
  exact nxt _ _ (copy_before new_mark after high long b a large)
    (copy_prior new_mark after high long b a large) low (by omega)

end Burnside253.Paths.Track
