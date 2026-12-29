-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastQuick
import Burnside253.FastJoint

/-! The two lines meeting the p-reading have unequal types:
the left one has period at most p, the renewed middle may have a
period between 9p and 10p. Their common constraints are stronger
than the separate estimates by 2p and 11p. -/
namespace Burnside253.Geometry
open BurnsideOdd
variable {α : Type} {x y z : Line α} {S : Family α}
  {l r a b s t u v d e j : ℕ}

theorem mixed_contacts (hx : S.current x) (hy : S.current y) (hz : S.current z)
    (xy : x ≠ y) (xz : x ≠ z) (h : Match x y s u) (g : Match x z t v)
    (yl : y.p ≤ x.p) (wide : s+j*x.p+x.p ≤ t+v) :
    s+j*x.p+u < t+11*x.p := by
  by_contra! bad
  obtain ⟨_,u₂,eu⟩ := overlap hx hy xy h
  obtain ⟨v₁,v₂,_⟩ := overlap hx hz xz g
  have ly : y.p < x.p := lt_of_le_of_ne yl (fun eq => by have := eu eq.symm;omega)
  have lz : z.p < 10*x.p := by
    by_contra! le
    exact S.exclude hx hz le t t (fun i hi => g _ (by omega) (by omega))
  let d := x.p-y.p
  let e := 10*x.p-z.p
  have hd : y.p+d = x.p := Nat.add_sub_of_le ly.le
  have he : z.p+e = 10*x.p := Nat.add_sub_of_le lz.le
  have first := h.one_shift j hd
  have second := g.short_shift 0 he
  rw [zero_mul,Nat.add_zero] at second
  have := x.two_shifts (by omega : 0 < d) (by omega : 0 < e) first second
    (by omega) (by omega) (by omega)
  have := y.pos
  omega
end Burnside253.Geometry

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k t N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

theorem Records.quick_contact {r : ℕ} (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (fixed : Incoming.ZeroTest A n) (e : O.w = L++Z++R)
    (fit : Fits (nextRoots T hn).set 20 Z)
    (bar : Bar (nextRoots T hn) O.w q I) (wide : 11*q ≤ I.width)
    (thin : 15*q ≤ I.width ∨ ∀ x, (nextRoots T hn).family.current x → x.p=q →
      Reads O.w x I.start I.stop → ∀ l r, Reads O.w x l r → Geometry.Side (nextRoots T hn).family O.w l r → r ≤ l+4*q)
    (st : I.start = L.length + Z.length)
    (hi : On N i) (before : (O.s i).start < L.length)
    (after : L.length ≤ (O.s i).stop) (le : p i < q)

    (cap : ∀ j, On N j → j+1=i → p j ≤ p i → (O.s j).contact (O.s i) ≤ r) :
    (O.s i).width < ((g.v (Function.update zero i true)).s i).width + 10*p i + r ∨
      (87*p i < ((g.v (Function.update zero i true)).s i).width ∧ (O.s i).width < 98*p i+r) := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have pos : 0 < (entry A i).p := (v.table _ li true).pos
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  have col : (entry A i).F false false false =
      (entry A i).F false false b := by
    cases b
    · rfl
    have right := best.right
    rw [Incoming.zero_iff.mpr fixed] at right
    obtain ⟨hj,small⟩ := h.allow_small li true right
    change On N (i+1) at hj
    change p (i+1) ≤ p i at small
    have less := (ix.strict hi hj (by omega)).1
    rcases lt_trichotomy I.start (O.s (i+1)).start with lt|eq|gt
    · have step := g.next (x:=zero) hj rfl
      rw [g.start] at step
      have other := quick_full step.side (g.pin_start.bar _ hi) (by have := ix.width_lower hi; omega) bar
        (by omega) lt le small wide thin
      have eq := (other.inject ((g.valid (Function.update zero (i+1) true)).bar _ hi)
        (step.left i hi (by omega)).same).1
      have tab := h.length_at li (Function.update zero (i+1) true)
      simp only [Sweep.len,site,↓reduceIte,Function.update_self,Function.update_of_ne
        (show i-1 ≠ i+1 by omega),Function.update_of_ne (show i ≠ i+1 by omega)] at tab
      change (entry A i).F false false true = _ at tab
      have old : (entry A i).F false false false = ((O.s i).width:ℤ) := by
        rw [← g.start];exact h.length_at li zero
      rw [old,tab,eq]
    · have := (bar.inject (g.pin_start.bar _ hj) eq).2
      omega
    exfalso
    have first := g.pin_start.bar _ hi
    have cur := g.pin_start.bar _ hj
    have a := (first.contact cur less).2
    have b := (cur.contact bar gt).1
    obtain ⟨_,x,cx,px,run⟩ := cur
    rw [e] at run
    have c := inside fit cx run.toReads
    rw [px] at c
    have w := ix.width_lower hj
    unfold Span.contact Span.stop at a b
    unfold Span.stop at c after
    omega
  
  
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero

  rw [Incoming.zero_iff.mpr fixed] at lo
  simp only [site,Bool.false_eq_true,↓reduceIte,zero,h.period _ li] at lo
  have positive := (g.pin_start.bar _ hi).pos
  cases a
  · omega
  have left := best.left
  rw [Incoming.zero_iff.mpr fixed] at left
  obtain ⟨hj,small⟩ := h.allow_small li false left
  change On N (i-1) at hj
  change p (i-1) ≤ p i at small
  have bound := cap _ hj (by omega) small
  have lt : i-1 < i := by omega
  have sh := (g.pin_start.bar _ hj).smaller_contact (g.pin_start.bar _ hi)
    ((ix.strict hj hi lt).1)
  have step := g.next hj (x:=zero) rfl
  rw [g.start] at step
  have loss := step.side.loss_right g.rules.selected (g.pin_start.bar _ hi)
    ((g.valid _).bar _ hi) (Front.same (step.right i hi lt)) (by have := ix.width_lower hi;omega)
  have add := g.additive hi false
  unfold Cube.w at add
  rw [←Cube.updL hi false false false true,Cube.base_patch,g.start] at add
  cases b
  · rw [h.reading _ li] at lo
    unfold Cube.w at lo
    rw [←Cube.updL hi false false false true,Cube.base_patch] at lo
    omega
  rw [h.reading _ li] at lo
  rw [h.reading _ li false false true] at col
  unfold Cube.w at lo col
  omega
end Burnside253.Paths.Track
