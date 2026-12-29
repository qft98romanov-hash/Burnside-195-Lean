-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeftLimit
import Burnside253.ViewBlock
import Burnside253.ViewWidth
import Burnside253.Carried
import Burnside253.ViewSound

/-! A first winning turn propagates through every site preceding a
mark whose first 42 periods lie in the common prefix. This applies
to an arbitrary interior mark, including one absent from the comparison
index. No hypothesis is made about the rest of the product. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Bar Span)
open Descending (Chain entry live site flat)
open Burnside253.Step (withRoots)
variable {m n k N M K u j i r t a b c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {L U Q : Wd m} {O O' Y : Config m} {p q v : ℕ → ℕ}
    {A B C : Chain} {g : Cube T (withRoots T) hn N p O}
    {f : Cube T (withRoots T) hn M q O'} {l : Cube T (withRoots T) hn K v Y}

theorem Records.sound_through (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (v : Incoming.Valid B n) (fixed : Incoming.ZeroTest B n)
    (u : Incoming.PrefixMatch A B r) (first : FirstTurn N (Incoming.solve A n) i)
    (lo : i ≤ j) (hi : j < r) : ¬ Descending.silent A j true := by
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

def Cube.Shown (g : Cube T (withRoots T) hn N p O) (x : Descending.State) (j : ℕ) : Prop :=
  g.Carried x j ∨ (g.mark x j 47 ∧
    ¬∀ l r, g.w (Cube.patch j l (x j) r) j ≤ 72*p j)

theorem Contact.hit_shown [Stable T] {x : Descending.State} (ct : Contact g l x)
    (il : Index (nextRoots T hn) K v Y) (on : On N j) (seen : g.Shown x j) :
    ∃ a, MatchSites N K (g.v x) Y j a := by
  rcases seen with taken|⟨mark,high⟩
  · exact ct.hit_rich il on taken
  by_contra! miss
  apply high
  intro a b
  exact (g.dropped_row Stable.mix on l il ct.word
    (fun t ht e => miss t ⟨on,ht,e.symm⟩) mark
    (Cube.patch j a (x j) b) (by simp [Cube.patch])).le

namespace Records
theorem Trimmed.wide {z : ℤ} (trim : Trimmed A B u) (v : Incoming.Valid A z)
    (w : Incoming.Valid B z) (fixed : Incoming.ZeroTest B z) (lb : 195 ≤ z)
    (seen : Incoming.Seen A B z u) (l b : Bool)
    (small : (entry A u).F l (Incoming.solve A z u) b ≤ 48*((entry A u).p:ℤ) ∨
      ∀ a r, (entry A u).F a (Incoming.solve A z u) r ≤ 72*((entry A u).p:ℤ))
    (bound : ∀ a r, (Incoming.paySite A u true).F a (Incoming.solve A z u) r <
      (Incoming.paySite A u true).F a (!Incoming.solve A z u) r) : False := by
  rcases seen with head|test
  · rw [head.1] at bound
    obtain ⟨x,y,best⟩ := w.best trim.pref.lastB
    have least := best.low x best.left y best.right (!Incoming.solve B z u)
    rw [Incoming.zero_iff.mpr fixed] at least
    have col (s : Bool) : (Incoming.paySite B u true).F x s y =
        (Incoming.paySite A u true).F x s false := by
      rw [trim.payCol]
      cases y
      · rfl
      exact (trim.payFlat x s).symm
    simp only [zero,Bool.not_false,col] at least
    exact (bound x false).not_ge least
  obtain ⟨k,s,c⟩ := trim.continues test
  rcases small with small|row
  swap
  · have key := v.force72 trim.pref.lastA (by omega) (d:=true) (s:=Incoming.solve A z u) row k s
    exact c ((key false).trans (key true).symm)
  have key := v.force92 trim.pref.lastA lb (d:=true) (l:=l) (s:=Incoming.solve A z u)
    (b:=b) small bound k s
  exact c ((key false).trans (key true).symm)

/-- The row test transfers directly to richness at the actual neighbours. -/
theorem rich_of_bound (h : Records g A) (on : On N j) (lb : 195 ≤ n)
    (width : ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 48*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
      (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False) :
    g.Shown (Incoming.solve A n) j := by
  let z := Incoming.solve A (n:ℤ)
  by_cases taken : g.Carried z j
  · exact .inl taken
  have low := h.untagged_carried on (x:=z) taken
  have cutoff := width (z (j-1)) (z (j+1))
  refine .inr ⟨?_,?_⟩
  swap
  · intro row
    apply cutoff (.inr ?_) (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))
    intro l b
    rw [h.reading _ (h.isOn.mpr on),h.period _ (h.isOn.mpr on)]
    exact_mod_cast row l b
  by_contra missing
  have small : g.w z j < 48*p j :=
    lt_of_not_ge (fun w => missing (Marked.of_long ((g.valid z).bar _ on) w))
  have a : Sweep.len A z j ≤ 48*(entry A j).p := by
    rw [h.period _ (h.isOn.mpr on),h.length_at (h.isOn.mpr on)]
    exact_mod_cast small.le
  exact cutoff (.inl a) (fun l r => h.paid_low h.force_valid (h.isOn.mpr on) lb (low l r))

variable (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p O) (iy : Index (nextRoots T hn) M q O')
    (ex : O.w = L++U) (ey : O'.w = L++Q)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
variable [Forward ix L.length] [Forward iy L.length]
include h hf ix iy ex ey tg tf


/-- Agreement through every earlier index, with no hypothesis about
the final column beyond that index. -/
theorem viewer_prefix (hu : On N u) (room : (O.s u).start+11*p u ≤ L.length)
    (lo : 0 < j) (hi : j < u) : Incoming.PrefixMatch A B j := by
  have on : On N j := ⟨lo,hi.le.trans hu.2⟩
  exact h.prefix_match hf ix iy ex ey on ((ix.viewer_earlier hu on hi).trans_le room) tg tf

variable (fixed : Incoming.ZeroTest B n) (first : FirstTurn N (Incoming.solve A n) i)
    (hu : On N u) (room : (O.s u).start+42*p u ≤ L.length)
include fixed first hu room

theorem viewer_width (lb : 195 ≤ n) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 48*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
  have pos := first.1.1.trans_le lo
  have common {z : ℕ} (prefixEq : Incoming.PrefixMatch A B z) (hz : j < z) :
      Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
        ∀ a b, ((entry A j).F a (Incoming.solve A n j) b ≤ 48*((entry A j).p:ℤ) ∨
          ∀ l r, (entry A j).F l (Incoming.solve A n j) r ≤ 72*((entry A j).p:ℤ)) →
        (∀ y z, (Incoming.paySite A j true).F y (Incoming.solve A n j) z <
          (Incoming.paySite A j true).F y (!Incoming.solve A n j) z) → False := by
    have seen := prefixEq.seen_all fixed first.1.1 (h.head first) lo hz
    refine ⟨seen,h.sound_through tg hf.force_valid fixed prefixEq first lo hz,
      ?_⟩
    intro a b small low
    rcases small with tiny|row
    · exact prefixEq.seen_bound h.force_valid hf.force_valid fixed (by omega) pos hz seen a b tiny low
    exact prefixEq.seen72 h.force_valid hf.force_valid fixed (by omega) pos hz seen row
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.1.ne'
  rcases h.viewer_tables hf ix iy ex ey tg tf hu (by omega) room with pref|trim
  · exact common pref hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · have seen := trim.seen h.linear hf.linear fixed first.1.1 (h.head first) lo
    exact ⟨seen,trim.sound h.force_valid hf.force_valid fixed (h.isOn.mpr hu) first.1.1
        first.2.1 lo, trim.wide h.force_valid hf.force_valid fixed (by omega) seen⟩
  exact common trim.pref lt

omit fixed first hu room in
theorem viewer (lb : 195 ≤ n) (fixed : Incoming.ZeroTest B n)
    (first : FirstTurn N (Incoming.solve A n) i) (hu : On N u)
    (room : (O.s u).start+42*p u ≤ L.length) (lo : i ≤ j) (hi : j < u) :
    Incoming.Seen A B n j ∧ ¬ Descending.silent A j true ∧
      g.Shown (Incoming.solve A n) j := by
  obtain ⟨seen,sound,width⟩ := h.viewer_width hf ix iy ex ey tg tf fixed first hu room lb lo hi
  exact ⟨seen,sound,h.rich_of_bound ⟨first.1.1.trans_le lo,hi.le.trans hu.2⟩ lb width⟩

end Records
end Burnside253.Paths.Track
