-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearSource

/-! A cut containing six translates, or two exterior cuts one
of which contains three, are the only possibilities. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


/-- A block of z+1 consecutive copies, all between two active positions. -/
structure AtCut (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (Y : Config m) (S : Finset ℕ) (q s j a d B z : ℕ) : Prop where
  pos : 0 < d
  wide : 22*d < B
  extra : z < 7 → 30*d < B
  step : B < s+d
  lo : q < a
  hi : a+z*s+B < q+10*s
  gap : Corridor Y S j a (a+z*s)
  clean : (∀ t, t ≤ z → Marked (nextRoots T one) Y.w d ⟨a+t*s,B⟩ 30) ∨
    ((∀ i ∈ S, i ≤ j → (Y.s i).stop ≤ a+d) ∧
     (∀ i ∈ S, j < i → a+z*s+B ≤ (Y.s i).start+d))
  bars : ∀ t, t ≤ z → Bar (nextRoots T one) Y.w d ⟨a+t*s,B⟩

structure CutLimits (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (O Y : Config m) (S : Finset ℕ) (U M : Wd m) (q s : ℕ) : Prop where
  six_left : ∀ {j a d B i}, AtCut T one Y S q s j a d B 5 →
    i ∈ S → j < i → (O.s i).start ≤ U.length+M.length → False
  six_right : ∀ {j a d B i}, AtCut T one Y S q s j a d B 5 →
    i ∈ S → i ≤ j → U.length ≤ (O.s i).stop → False
  three_left : ∀ {j a d B i}, AtCut T one Y S q s j a d B 2 →
    i ∈ S → j < i → (O.s i).start ≤ U.length → False
  three_right : ∀ {j a d B i}, AtCut T one Y S q s j a d B 2 →
    i ∈ S → i ≤ j → U.length+M.length ≤ (O.s i).stop → False

theorem EightRuns.portion {S : Finset ℕ} (run : EightRuns T one Y q s a d B)
    (big : 30*d < B) (mk : ∀ t, t < 8 → Marked (nextRoots T one) Y.w d ⟨a+t*s,B⟩ 30) (start len : ℕ) (fit : start+len < 8)
    (gap : Corridor Y S j (a+start*s) (a+(start+len)*s)) :
    AtCut T one Y S q s j (a+start*s) d B len := by
  have hi := (run.copies _ fit).2.1
  rw [Nat.add_mul,←Nat.add_assoc] at hi gap
  have all (t : ℕ) (ht : t ≤ len) : Marked (nextRoots T one) Y.w d ⟨a+start*s+t*s,B⟩ 30 := by
    have h := mk (start+t) (by omega)
    rw [Nat.add_mul,←Nat.add_assoc] at h
    exact h
  suffices bars : ∀ t, t ≤ len → Bar (nextRoots T one) Y.w d ⟨a+start*s+t*s,B⟩ by
    exact ⟨run.pos,by omega,fun _ => by omega,run.step,(run.copies start (by omega)).1,hi,gap,
       .inl all,bars⟩
  intro t le
  have bar := (run.copies (start+t) (by omega)).2.2
  rw [Nat.add_mul,←Nat.add_assoc] at bar
  exact bar

structure OuterPair (Y : Config m) (N : ℕ) (x : State) (i j a b : ℕ) : Prop where
  left : i ∈ active N x
  right : j ∈ active N x
  le : i ≤ j
  before : ∀ k ∈ active N x, k < i → (Y.s k).start < a
  after : ∀ k ∈ active N x, j < k → b < (Y.s k).start
  empty : ∀ k ∈ active N x, i < k → k < j → False

theorem EightRuns.outer (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y)
    (count : (innerTurns N Y x q s).card ≤ 2)
    (ne : (innerTurns N Y x q s).Nonempty) :
    ∃ i j, OuterPair Y N x i j a (a+7*s) ∧
      i ∈ innerTurns N Y x q s ∧ j ∈ innerTurns N Y x q s := by
  let S := innerTurns N Y x q s
  let i := S.min' ne
  let j := S.max' ne
  have li : i ∈ S := S.min'_mem ne
  have lj : j ∈ S := S.max'_mem ne
  obtain ⟨first,bi⟩ := mem_innerTurns.mp li
  obtain ⟨last,bj⟩ := mem_innerTurns.mp lj
  refine ⟨i,j,⟨mem_active.mpr ⟨first.1,bi⟩,mem_active.mpr ⟨last.1,bj⟩,
    S.min'_le _ lj,?_,?_,?_⟩,li,lj⟩
  · intro k act lt
    simpa using run.preceding ord first act lt (fun e => lt.not_ge (S.min'_le _ e))
  · intro k act lt
    exact run.beyond ord last act lt (fun e => lt.not_ge (S.le_max' _ e))
  intro k act lt gt
  obtain ⟨on,bit⟩ := mem_active.mp act
  have st := first.2.1.trans (ord.lt _ _ first.1 on lt)
  have en := ((ord.bar _ on).order (ord.bar _ last.1) (ord.lt _ _ on last.1 gt)).trans last.2.2
  have lk : k ∈ S := mem_innerTurns.mpr ⟨⟨on,st,en⟩,bit⟩

  have sub : ({i,k,j} : Finset ℕ) ⊆ S := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro li (And.intro lk lj)
  have mx := (Finset.card_le_card sub).trans count
  rw [Finset.card_insert_of_notMem (by simp [lt.ne,(lt.trans gt).ne]),
    Finset.card_insert_of_notMem (by simp [gt.ne]),Finset.card_singleton] at mx
  omega

end Burnside253.Paths.Track

