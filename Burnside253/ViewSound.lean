-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewInner
import Burnside253.HiddenQuiet

/-! A silent edge at the right of a common table blocks the first
change, including at the penultimate position. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Burnside253.Step (withRoots)
open Descending (Chain State entry live site flat)
variable {m n k N M i j t d b r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a : Wd m} {O Y : Config m} {p q : ℕ → ℕ} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn M q Y}
    {x : State}

theorem Records.bound31 [st : Stable T] (h : Records g A) (on : On N i) :
    g.w (Incoming.solve A n) i + 31*p i ≤ n*p i + 2 := by
  have live := h.isOn.mpr on
  have eq := Sweep.output_width h.force_valid.toGood i live
  unfold Sweep.bound at eq
  simp only [h.length_at live,Descending.site,h.period _ live,↓reduceIte] at eq
  have lt := Nat.mul_le_mul_right (p i) st.lb
  unfold Cube.w
  rw [add_mul] at eq
  omega

theorem Contact.next_visible [Stable T] (c : Contact g f (Incoming.solve A n))
    (iy : Index (nextRoots T hn) M q Y) (dest : ∀ d, Forward iy d) (h : Records g A)
    (hj : On N j) (hk : On N (j+1)) (sound : ¬ Descending.silent A j true)
    (gap : ((g.v (Incoming.solve A n)).s j).stop ≤ ((g.v (Incoming.solve A n)).s (j+1)).start)
    (rich : Square.Rich (nextRoots T hn) (g.v (Incoming.solve A n)).w
      (p (j+1)) ((g.v (Incoming.solve A n)).s (j+1))) :
    ∃ t, MatchSites N M (g.v (Incoming.solve A n)) Y (j+1) t := by
  let x := Incoming.solve A (n:ℤ)
  have low : LightL (nextRoots T hn) (g.v x).w (p (j+1)) ((g.v x).s (j+1)) := by
    right
    intro r I bar ri lt
    have pre := (g.valid x).bar _ hj
    have pos := ((g.valid x).bar _ hk).pos
    by_cases between : ((g.v x).s j).start < I.start
    · have wide : WideGap (nextRoots T hn) (g.v x).w ((g.v x).s j) ((g.v x).s (j+1)) :=
        ⟨_,_,bar,between,lt,.inl ri.width⟩
      exact (sound (h.quiet_hidden Stable.mix hj hk (fun _ => h.bound31 hj)
        (fun _ => h.bound31 hk) wide).1).elim
    have limit : I.stop ≤ ((g.v x).s j).stop := by
      rcases (le_of_not_gt between).eq_or_lt with eq|lt
      · rw [(bar.inject pre eq).1]
      exact (bar.order pre lt).le
    have e : I.stop ≤ ((g.v x).s (j+1)).start := limit.trans gap
    unfold Span.contact
    omega
  rw [c.word] at low rich
  obtain ⟨t,on,e,_⟩ := (dest (((g.v x).s (j+1)).stop+1)).covers _ _ rich
    (Nat.lt_succ_self _) low
  exact ⟨t,hk,on,congrArg Span.start e.symm⟩

theorem Records.sound (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B N) (first : FirstTurn N (Incoming.solve A n) i)
    (lo : i ≤ j) (hi : j < N) : ¬ Descending.silent A j true := by
  intro silent
  have lj := first.1.1.trans_le lo
  have hj := u.liveA lj hi.le
  have pref : Incoming.PrefixMatch A B j :=
    ⟨hj,u.liveB lj hi.le,fun _ l _ => u.per _ l (by omega),fun _ l _ => u.eq _ l (by omega)⟩
  have quiet := (silent.resolve_left
    (not_not.mpr (u.liveA (Nat.succ_pos j) hi))).1
  have tie (l r s) : (entry A j).tie l r = (entry B j).tie l s := by
    rw [← u.read hi,tg _ hj]; rfl
  have off (t) (p : 0 < t) (t₁ : t ≤ j) : Incoming.step A n zero t = false :=
    (pref.flat_step h.force_valid v (by rw [u.read hi]) (by rw [u.paidAt hi]) quiet
      (fun l r s _ _ _ => tie l r s) p t₁).trans (fixed t (pref.liveB p t₁))
  have eq := Incoming.segment_zero hj off (.inl silent) first.1.1 lo
  exact Bool.noConfusion (eq.symm.trans first.2.1)

theorem Contact.sound (c : Contact g f x)
    (h : Records g A) (hf : Records f C)
    (m₁ : MatchSites N M (g.v x) Y j t) (m₂ : MatchSites N M (g.v x) Y (j+1) b)
    (active : ¬Descending.silent A j true) :
    b = t+1 ∧ ¬Descending.silent C t true := by
  have p := c.paired h hf
  have on := (p.places _ _ m₁).1
  have alive : ¬Descending.silent (Incoming.relabel A x) j true :=
    mt (((Incoming.relabel_mirror A x).silent_iff on true).mp) active
  have hit : MatchSites N M (g.v x) Y (j+1) (t+1) := by
    by_contra no
    exact alive (p.silent_gap (d:=true) c.order m₁ m₂ no)
  have eq := m₂.right_unique hit f.pin_start
  have prev : MatchSites N M (g.v x) Y (Descending.next (j+1) false)
      (Descending.next (t+1) false) := by simp [Descending.next,m₁]
  refine ⟨eq,?_⟩
  intro sil
  have a₁ := (p.places _ _ hit).2
  obtain ⟨l,r⟩ := sil.resolve_left (not_not.mpr a₁)
  exact alive (.inr ⟨(p.flat_iff (d:=true) m₁ hit).mpr l,
    (p.flat_iff (d:=false) hit prev).mpr r⟩)

theorem Contact.no_doors {l r : Wd m} (c : Contact g f x)
    (h : Records g A) (hf : Records f C)
    (m₁ : MatchSites N M (g.v x) Y j t) (m₂ : MatchSites N M (g.v x) Y (j+1) b)
    (active : ¬Descending.silent A j true)
    (eq : (g.v x).w = P++ten l++U++ten r++Q)
    (hl : Selection.Root T k l) (hr : Selection.Root T k r)
    (left : ((g.v x).s j).stop ≤ P.length)
    (right : (P++ten l++U++ten r).length ≤ ((g.v x).s (j+1)).start) : False := by
  obtain ⟨rfl,no⟩ := c.sound h hf m₁ m₂ active
  rw [m₁.span (g.valid _).toOrdered f.pin_start c.word] at left
  rw [m₂.2.2] at right
  exact no (hf.silent_pair m₁.2.1 m₂.2.1 (c.word.symm.trans eq) hl hr left right).1

end Burnside253.Paths.Track
