import Burnside253.Paired94
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.LyndonForce
import Burnside253.Gap89
import Burnside253.Drop49
import Burnside253.Price72

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open Descending (State Chain live entry site swap SetB)
open Incoming (readAt linearly relabel relabel_entry relabelEntry Pinned)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x : State} {A B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}


def Recognizes (F : Windows.Roots (Fin m × Bool)) (M : ℕ) (Y : Config m) : Prop :=
  ∀ {d I}, Marked F Y.w d I 50 → ∃ j, On M j ∧ (Y.s j).start = I.start

theorem Index.recognizes {F : Windows.Roots (Fin m × Bool)} (ix : Index F M q Y) :
    Recognizes F M Y := by
  intro d I full
  have rich : Square.Rich F Y.w d I := by
    obtain ⟨x,c,rfl,r,a,l,h,q⟩ := full
    exact ⟨x,c,rfl,r,a,l,by omega,q⟩
  obtain ⟨u,hu,per,e⟩ := rich.hit
  have h : Anchors.Full F Y.w u := by rw [Anchors.Full,per];rw [e] at full;exact full
  obtain ⟨j,on,hj,_⟩ := ix.locate hu (.inl h)
  exact ⟨j,on,by rw [e]; exact hj⟩

theorem Cube.index_mark (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O)
    (i : ℕ) (hi : On N i) : g.mark zero i 47 := by
  obtain ⟨a,mem,e,per⟩ := ix.label hi
  have good := Marks.mem_iff.mp mem
  have stop : (Square.span a).stop = a.stop := Nat.add_sub_of_le good.run.order
  unfold mark
  rw [g.start,e,per]
  exact ⟨a.line,good.current,rfl,by rw [stop];exact good.run,by rw [stop];exact good.rich⟩

theorem Recognizes.absent {F : Windows.Roots (Fin m × Bool)} (h : Recognizes F M Y) :
    Marked.Absent F M ∅ Y := by
  intro j r J gap mark
  simp only [adjacent,sideCount,Finset.notMem_empty,and_false,↓reduceIte] at mark
  obtain ⟨i,on,e⟩ := h mark
  rcases le_or_gt i j with le|gt
  · exact (gap.left _ on le).ne e
  · exact (gap.right _ on gt).ne e.symm

theorem Cube.absent (g : Cube T D hn N p O)
    (marks : Recognizes (nextRoots T hn) N O) (x : State) :
    Marked.Absent (nextRoots T hn) N (active N x) (g.v x) :=
  Marked.reach ((g.reach x).refined g.rules.selected) g.rules.selected marks.absent

theorem Contact.limited92 (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (j : ℕ) (hj : Missing N M (g.v x) Y j) (b : State)
    (off : ∀ t, Missing N M (g.v x) Y t → b t = false) :
    (f.w b j : ℤ) ≤ 88*q j := by
  have support (t) (ht : On M t) (on : b t = true) : ∃ i, MatchSites N M (g.v x) Y i t := by
    by_contra! bad
    rw [off t ⟨ht,bad⟩] at on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  obtain ⟨t,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  have bar := (f.valid b).bar j hj.1
  rw [←(c.after_iff ab).1] at bar
  suffices f.w b j < 88*q j by exact_mod_cast this.le
  by_contra! big
  apply g.no89 ix mix (renameBits x a) (r:=q j) gap
  exact Marked.of_long bar big

theorem Contact.limited_tag (c : Contact g f x) (ix : Index (nextRoots T hn) N p O)
    (mix : PairMix T) (j : ℕ) (hj : Missing N M (g.v x) Y j) (b : State)
    (off : ∀ t, Missing N M (g.v x) Y t → b t = false) :
    ¬f.mark b j 87 := by
  have support (t) (ht : On M t) (on : b t = true) : ∃ i, MatchSites N M (g.v x) Y i t := by
    by_contra! bad
    rw [off t ⟨ht,bad⟩] at on
    contradiction
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start support
  obtain ⟨t,gap,_⟩ := c.unmatched_gap ix hj.1 hj.2 ab
  intro mark
  unfold Cube.mark at mark
  rw [←(c.after_iff ab).1] at mark
  exact g.no89 ix mix (renameBits x a) gap mark

theorem Contact.pin_left208 (c : Contact g f x) (h : Records g A) (ga : Incoming.Valid A n)
    (iy : Index (nextRoots T hn) M q Y) (mix : PairMix T) (lb : 195 ≤ n) :
    Pinned (relabel A x) n (MatchSites N M (g.v x) Y) := by
  intro i hi miss
  have on := (h.renamed x).mp hi
  by_cases missing : g.mark x i 47
  · have avoid : ∀ j, On M j → (Y.s j).start ≠ ((g.v x).s i).start :=
      fun j hj eq => miss j ⟨on,hj,eq.symm⟩
    have small (l r : Bool) : (entry (relabel A x) i).F l false r ≤ 72*(entry (relabel A x) i).p := by
      have pos := on.1
      let y := Cube.patch i l false r
      have same : renameBits x y i = x i := by
        simp only [renameBits,y,Cube.patch,ite_true]
        cases x i <;> rfl
      have lt := g.dropped_row mix on f iy c.word avoid missing _ same
      have read : Incoming.readAt (relabel A x) y i = (entry (relabel A x) i).F l false r := by
        simp only [Incoming.readAt,y,Cube.patch,ite_true,ite_false,
          show i-1 ≠ i by omega,show i+1 ≠ i by omega,show i+1 ≠ i-1 by omega]
      rw [← read,h.read_shift on,relabel_entry hi]
      dsimp only [relabelEntry]
      rw [h.period i (h.isOn.mpr on)]
      exact_mod_cast lt.le
    obtain ⟨e,r⟩ := (ga.relabel x).forced72 hi (by omega) (s:=false) small
    exact ⟨e,fun d k b => by rw [r];cases b <;> rfl⟩
  have lt : g.w x i < 48*p i := by
    by_contra! big
    exact missing (Marked.of_long ((g.valid x).bar _ on) big)
  have small : readAt (relabel A x) zero i ≤ 48*(entry (relabel A x) i).p := by
    have nz : renameBits x zero = x := by
      funext j
      simp only [renameBits,zero]
      cases x j <;> rfl
    rw [h.read_shift on,nz,relabel_entry hi]
    dsimp only [relabelEntry]
    rw [h.period i (h.isOn.mpr on)]
    exact_mod_cast lt.le
  have bound : ∀ a r, (Incoming.paySite (relabel A x) i true).F a false r <
      (Incoming.paySite (relabel A x) i true).F a (!false) r := by
    intro a r
    have e : swap (x i) false = x i := by cases x i <;> rfl
    rw [(Incoming.relabel_mirror A x).pay_words hi,
      (Incoming.relabel_mirror A x).pay_words hi,Descending.swap_not,e]
    exact h.paid_low ga (h.isOn.mpr on) lb (h.untagged on missing _ _)
  obtain ⟨e,r⟩ := (ga.relabel x).forced92 hi (by omega)
    (l:=false) (s:=false) (b:=false) small bound
  exact ⟨e,fun d k b => by rw [r];cases b <;> rfl⟩

end Burnside253.Paths.Track
