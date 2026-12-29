-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearTicks

/-! Among at most two internal turns there must be a reading of
thirty clean periods. The proof counts the available translated
positions directly against the neighbouring active images. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


namespace EightRuns
variable (run : EightRuns T one Y q s a d B)
    (ord : Ordered (nextRoots T one) N p Y)
include run ord

theorem beyond (src : InsideTen Y N q s i) (last : j ∈ active N x)
    (lt : i < j) (out : j ∉ innerTurns N Y x q s) :
    a+7*s < (Y.s j).start := by
  obtain ⟨hj,bit⟩ := mem_active.mp last
  obtain ⟨_,late,bar⟩ := run.copies 7 (by decide)
  have before := src.2.1.trans (ord.lt _ _ src.1 hj lt)
  have bound : q+10*s ≤ (Y.s j).stop := by
    by_contra! bad
    exact out (mem_innerTurns.mpr ⟨⟨hj,before,bad⟩,bit⟩)
  rcases lt_trichotomy (Y.s j).start (a+7*s) with low|eq|gt
  · have e : (Y.s j).stop < a+7*s+B := (ord.bar _ hj).order bar low
    omega
  · have e := ((ord.bar _ hj).inject bar eq).1
    rw [e] at bound
    exact (late.not_ge bound).elim
  exact gt

theorem preceding (src : InsideTen Y N q s i) (prev : j ∈ active N x)
    (lt : j < i) (out : j ∉ innerTurns N Y x q s) :
    (Y.s j).start < a+0*s := by
  obtain ⟨hj,bit⟩ := mem_active.mp prev
  have endp := ((ord.bar _ hj).order (ord.bar _ src.1)
    (ord.lt _ _ hj src.1 lt)).trans src.2.2
  by_contra! bad
  exact out (mem_innerTurns.mpr ⟨⟨hj,(run.copies 0 (by decide)).1.trans_le bad,endp⟩,bit⟩)

theorem no_single (mid : InsideTen Y N q s i)
    (prev : i-1 ∈ active N x) (nxt : i+1 ∈ active N x)
    (lp : i-1 ∉ innerTurns N Y x q s) (rp : i+1 ∉ innerTurns N Y x q s)
    (left : NoDoor T Y (i-1) i) (right : NoDoor T Y i (i+1)) : False := by
  have front := run.preceding ord mid prev (by have := mid.1.1;omega) lp
  have last := run.beyond ord mid nxt (by omega) rp
  have pos := run.space
  by_cases e : a+3*s < (Y.s i).start
  · exact run.four left (ord.bar _ (mem_active.mp prev).1) (ord.bar _ mid.1)
      (t:=0) (by decide) front e
  exact run.four right (ord.bar _ mid.1) (ord.bar _ (mem_active.mp nxt).1)
    (t:=4) (by decide) (by omega) last

theorem no_pair (first : InsideTen Y N q s i) (second : InsideTen Y N q s (i+1))
    (prev : i-1 ∈ active N x) (nxt : i+1+1 ∈ active N x)
    (lp : i-1 ∉ innerTurns N Y x q s) (rp : i+1+1 ∉ innerTurns N Y x q s)
    (left : NoDoor T Y (i-1) i) (mid : NoDoor T Y i (i+1))
    (right : NoDoor T Y (i+1) (i+1+1))
    (h₁ : p i ≤ d) (h₂ : p (i+1) ≤ d) (long : 18*d < B) : False := by
  have front := run.preceding ord first prev (by have := first.1.1;omega) lp
  have last := run.beyond ord second nxt (by omega) rp
  have pos := run.space
  by_cases e : a+2*s < (Y.s i).start
  · exact run.three left (ord.bar _ (mem_active.mp prev).1) (ord.bar _ first.1)
      (t:=0) (by decide) long front e
  by_cases f : (Y.s (i+1)).start < a+5*s
  · exact run.three right (ord.bar _ second.1) (ord.bar _ (mem_active.mp nxt).1)
      (t:=5) (by decide) long f last
  have := mid.short_pair (ord.bar _ first.1) (ord.bar _ second.1) h₁ h₂
    (run.copies 3 (by decide)).2.2 (by omega) (by omega)
  omega

end EightRuns

theorem Cube.inner_wide (g : Cube T D one N p O) (hw : Primitive W)
    (eq : (g.v x).w = F++ten W++G)
    (count : (innerTurns N (g.v x) x F.length W.length).card ≤ 2)
    (someTurn : (innerTurns N (g.v x) x F.length W.length).Nonempty) :
    ∃ j ∈ innerTurns N (g.v x) x F.length W.length, g.Broad x j := by
  by_contra! tiny
  let S := innerTurns N (g.v x) x F.length W.length
  let i := S.min' someTurn
  have hi : i ∈ S := S.min'_mem someTurn
  obtain ⟨first,bi⟩ := mem_innerTurns.mp hi
  have pos := first.1.1
  have lp : i-1 ∉ S := fun e => by have : i ≤ i-1 := S.min'_le _ e;omega
  have ord := (g.valid x).toOrdered
  have small := tiny i hi
  obtain ⟨prev,nxt⟩ := g.small_neighbors first.1 bi small
  obtain ⟨left,mid⟩ := g.tiny_door first.1 bi small
  obtain ⟨a,run⟩ := eight_runs hw eq (ord.bar _ first.1) first (g.turned_width first.1 bi)
  by_cases hj : i+1 ∈ S
  swap
  · exact run.no_single ord first prev nxt lp hj left mid

  have rp : i+1+1 ∉ S := by
    intro e
    have sub : ({i,i+1,i+1+1} : Finset ℕ) ⊆ S := by
      simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hi (And.intro hj e)
    have max := (Finset.card_le_card sub).trans count
    rw [Finset.card_insert_of_notMem (by simp <;> omega),Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton] at max
    omega
  obtain ⟨second,bj⟩ := mem_innerTurns.mp hj
  have short := tiny (i+1) hj
  have last := (g.small_neighbors second.1 bj short).2
  have right := (g.tiny_door second.1 bj short).2
  rcases le_total (p (i+1)) (p i) with le|le
  · have long := g.near_lower first.1 second.1 (.inl rfl) le bi bj
    exact run.no_pair ord first second prev last lp rp left mid right le_rfl le long
  have long := g.near_lower second.1 first.1 (.inr rfl) le bj bi
  obtain ⟨a',run'⟩ := eight_runs hw eq (ord.bar _ second.1) second (g.turned_width second.1 bj)
  exact run'.no_pair ord first second prev last lp rp left mid right le le_rfl long

end Burnside253.Paths.Track

