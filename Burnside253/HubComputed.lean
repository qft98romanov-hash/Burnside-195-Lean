-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HubDisjoint
import Burnside253.TrackAll
import Burnside253.CorePick
import Burnside253.FlexDomain
import Burnside253.ExtraIndependent


/-! The rule on the actual ordered list of all marks. Its witness
remembers the cube, complete indexing and the independently computed
priority at each site. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Track
open Descending (Chain State live entry)
open Burnside253.Step (withRoots)
variable {m n k N : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {X Y Z : Wd m}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}

class Stable (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop where
  mix : PairMix T
  lb : 195 ≤ n
  ho : n % 2 = 1
  hs : Selection.UpTo T k
  hk : 0 < k

inductive Computed (T : TowerFull m n 10 0 (k : ℕ∞)) : Wd m → Wd m → Prop
  | make {N : ℕ} {p : ℕ → ℕ} {O : Config m} {hn : 1 ≤ n} {A : Chain}
      (g : Cube T (withRoots T) hn N p O)
      (ix : Index (nextRoots T hn) N p O) (h : Records g A)
      (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i) :
      Computed T O.w (g.v (Incoming.solve A n)).w

namespace Computed

theorem exists_of_index (v : Valid T hn N p ∅ O) (ix : Index (nextRoots T hn) N p O) :
    ∃ Z, Computed T O.w Z := by
  let g := Cube.make (rules (D:=withRoots T) rfl) v
  obtain ⟨_,h,tg⟩ := g.frames ix (g.priority listCode)
  exact ⟨_,.make g ix h tg⟩

theorem exists_of_band {q : ℕ} (hn : q+144 ≤ n) (hx : Strip T (withRoots T) q X) :
    ∃ Z, Computed T X Z := by
  obtain ⟨N,p,O,rfl,v,_,ix⟩ := Track.initial_band (by omega) rfl hx
  refine exists_of_index (valid_empty (by omega) v.toOrdered v.can (fun _ hi => ix.rich hi) ix.safe ?_) ix
  intro j hj _
  obtain ⟨u,hu,per,st⟩ := (ix.rich hj).hit
  have fit : Fits (nextRoots T (by omega)).set (n+q) O.w := by
    rw [nextRoots_eq T (withRoots T) (by omega) rfl]
    exact hx.2
  have w := Marks.mark_fit fit hu
  rw [per,Nat.add_mul] at w
  have h := Nat.mul_le_mul_right (p j) hn
  rw [Nat.add_mul] at h
  rw [st];dsimp only
  omega

theorem input (c : Computed T X Z) (lb : 144 ≤ n) :
    Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  obtain ⟨g,ix,_,_⟩ := c
  have v := g.valid zero
  rw [g.start,active_zero] at v
  refine ⟨v.can,?_⟩
  intro q I bar big
  obtain ⟨u,hit,pu,su⟩ := bar.hit big
  obtain ⟨t,ht,st,_⟩ := ix.locate hit (.inl (by
    rw [Anchors.Full,pu]
    change I = Square.span u at su
    rw [←su]
    exact Marked.of_long bar (by omega)))
  obtain ⟨rfl,rfl⟩ := bar.inject (v.bar _ ht) (by rw [su]; exact st.symm)
  exact v.origin rfl t ht

theorem domain (lb : 144 ≤ n) : (∃ Z, Computed T X Z) ↔ Flexible T (Nat.le_trans (by decide : 1 ≤ 144) lb) X := by
  refine ⟨fun ⟨_,c⟩ => c.input lb,?_⟩
  intro hx
  obtain ⟨_,_,_,rfl,v,ix⟩ := initial_flexible lb hx
  exact exists_of_index v ix

theorem of_strip (lb : 144 ≤ n) (s : Strip T (withRoots T) (n-144) X) :
    ∃ Z, Computed T X Z :=
  (domain lb).mpr (Flexible.of_strip lb s)

theorem functional [st : Stable T] {X' : Wd m} (c : Computed T X Y) (d : Computed T X' Z)
    (word : X = X') : Y = Z := by
  obtain ⟨g,ix,h,tg⟩ := c
  obtain ⟨f,iy,h',tf⟩ := d
  exact h.independent208 (x:=zero) st.mix h' st.lb ix iy (by rw [g.start,word])
    listCode_injective st.ho st.hs st.hk tg tf

#print axioms functional
end Computed
end Burnside253.Paths.Hub
