-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.PairedAxis
import Burnside253.RelateReverse

/-! On simultaneous switches the correspondence is exact in both
directions. Hence even after arbitrarily many such switches every
unmatched reading still lies in a gap of the other cube. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State Chain live entry)
open Incoming (readAt)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
  {O Y : Config m} {p q : ℕ → ℕ} {hn : 1 ≤ n} {x y a b : State} {B : Chain}
  {g : Cube T D hn N p O} {f : Cube T D hn M q Y}

namespace MatchBits
variable {A C A' C' : Config m} {F : Roots (Fin m × Bool)}

theorem of_right (ord : Ordered F M q C)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M A C i j) :
    ∃ a, MatchBits N M A C a b := by
  classical
  let a : State := fun i => decide (∃ j, MatchSites N M A C i j ∧ b j = true)
  have criterion (i) : a i = true ↔ ∃ j, MatchSites N M A C i j ∧ b j = true :=
    decide_eq_true_iff
  refine ⟨a,?_,?_,bits⟩
  · intro i j hit
    apply Bool.eq_iff_iff.mpr
    rw [criterion]
    constructor
    · rintro ⟨t,h,e⟩
      rw [hit.right_unique h ord,e]
    exact fun e => ⟨_,hit,e⟩
  · intro i _ e
    obtain ⟨j,h,_⟩ := (criterion i).mp e
    exact ⟨j,h⟩

theorem lift (bits : MatchBits N M A C a b)
    (oa : Ordered F N p A') (oc : Ordered F M q C')
    (incl : ∀ i j, MatchSites N M A C i j → MatchSites N M A' C' i j) :
    MatchBits N M A' C' a b := by
  refine ⟨?_,fun i v e => (bits.2.1 i v e).imp (fun j => incl i j),
    fun j v e => (bits.2.2 j v e).imp (fun i => incl i j)⟩
  intro i j pair
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro act
    obtain ⟨t,h⟩ := bits.2.1 _ pair.1 act
    rw [pair.right_unique (incl _ _ h) oc,← bits.1 _ _ h,act]
  · intro act
    obtain ⟨t,h⟩ := bits.2.2 _ pair.2.1 act
    rw [pair.left_unique (incl _ _ h) oa,bits.1 _ _ h,act]

end MatchBits

theorem rename_twice (x a : State) : renameBits (renameBits x a) a = x := by
  funext i
  simp only [renameBits]
  cases x i <;> cases a i <;> rfl

/-- No new matching pair can appear, since any such pair would
survive the return through the same set of switches. -/
theorem Cube.relate_iff (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    (w : (g.v x).w = (f.v y).w) (bits : MatchBits N M (g.v x) (f.v y) a b) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
      ∀ i j, MatchSites N M (g.v x) (f.v y) i j ↔
        MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j := by
  obtain ⟨eq,fw⟩ := g.relate f w bits
  have ret := (g.relate f eq (bits.lift (g.valid _).toOrdered (f.valid _).toOrdered fw)).2
  rw [rename_twice,rename_twice] at ret
  exact ⟨eq,fun i j => ⟨fw i j,ret i j⟩⟩

namespace Contact
variable (c : Contact g f x)
include c

theorem after_iff (bits : MatchBits N M (g.v x) Y a b) :
    (g.v (renameBits x a)).w = (f.v b).w ∧
      ∀ i j, MatchSites N M (g.v x) Y i j ↔
        MatchSites N M (g.v (renameBits x a)) (f.v b) i j := by
  have eq : renameBits zero b = b := rfl
  simpa only [eq,f.start] using g.relate_iff f (x:=x) (y:=zero) (a:=a) (b:=b)
    (by rw [f.start]; exact c.word) (by rw [f.start]; exact bits)

/-- In the first cube the interval at j lies between two sites.
Only the active endpoints of this gap can raise the 52-period bound. -/
theorem unmatched_gap (ix : Index (nextRoots T hn) N p O) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : MatchBits N M (g.v x) Y a b) :
    ∃ t, Gap N (g.v (renameBits x a)) t ((f.v b).s j) ∧
      f.w b j ≤ (52+21*adjacent N (active N (renameBits x a)) t)*q j := by
  obtain ⟨w,sites⟩ := c.after_iff bits
  obtain ⟨t,gap⟩ := (g.valid (renameBits x a)).toOrdered.gap (M:=(f.v b).s j)
    (fun i hi e => miss i ((sites i j).mpr ⟨hi,hj,e⟩))
  have bar := (f.valid b).bar j hj
  rw [← w] at bar
  exact ⟨t,gap,((g.reach _).coverage g.rules.selected ix.coverage).limit bar gap⟩

theorem unmatched_bound (ix : Index (nextRoots T hn) N p O) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M (g.v x) Y i j) :
    f.w b j ≤ 95*q j := by
  obtain ⟨a,ab⟩ := MatchBits.of_right f.pin_start bits
  obtain ⟨t,_,bound⟩ := c.unmatched_gap ix hj miss ab
  have h : adjacent N (active N (renameBits x a)) t ≤ 2 := adjacent_le
  exact bound.trans (Nat.mul_le_mul_right _ (by omega))

theorem unmatched_read (ix : Index (nextRoots T hn) N p O) (hf : Records f B) (hj : On M j)
    (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j)
    (bits : ∀ j, On M j → b j = true → ∃ i, MatchSites N M (g.v x) Y i j) :
    readAt B b j ≤ 95*(entry B j).p := by
  rw [hf.read_at hj,hf.period _ (hf.isOn.mpr hj)]
  exact_mod_cast c.unmatched_bound ix hj miss bits

theorem unmatched_columns (ix : Index (nextRoots T hn) N p O) (hf : Records f B)
    (hj : On M j) (miss : ∀ i, ¬ MatchSites N M (g.v x) Y i j) (l r : Bool)
    (hl : l = true → ∃ i, MatchSites N M (g.v x) Y i (j-1))
    (hr : r = true → ∃ i, MatchSites N M (g.v x) Y i (j+1)) :
    (entry B j).F l false r ≤ 95*(entry B j).p := by
  rw [hf.reading _ (hf.isOn.mpr hj),hf.period _ (hf.isOn.mpr hj)]
  have bits : ∀ t, On M t → Cube.patch j l false r t = true →
      ∃ i, MatchSites N M (g.v x) Y i t := by
    intro t _ act
    unfold Cube.patch at act
    split at act
    · contradiction
    split at act
    · next e => rw [e]; exact hl act
    split at act
    · next e => rw [e]; exact hr act
    contradiction
  exact_mod_cast c.unmatched_bound ix hj miss bits

end Contact
end Burnside253.Paths.Track
