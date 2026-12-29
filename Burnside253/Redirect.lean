-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SideGrid
import Burnside253.SideFaceStrong
import Burnside253.ExtraEdge

/-! Registration of a guarded copy with one prescribed direction.
A left comparison uses all markers with a light left edge.  The
opposite comparison can use another chart: the assigned word, the
position of the copy and all active spans are preserved. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain State entry live)
open Square (Span)
open Incoming (solve)
variable {m n k N K j c w s : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n} {O Y : Config m} {p q : ℕ → ℕ}
    {g : Cube T (withRoots T) hn N p O} {f : Cube T (withRoots T) hn K q Y}
    {A B : Chain} {x y : State}

private theorem restrict_pair (bits : MatchBits N K O Y x y)
    (u v : ℕ → Bool)
    (ord : ∀ i l, MatchSites N K O Y i l → x i = true → u i = v l) :
    MatchBits N K O Y (fun i => if u i then x i else false)
      (fun i => if v i then y i else false) := by
  refine ⟨?_,?_,?_⟩
  · intro i l hit
    dsimp only
    rw [← bits.1 _ _ hit]
    cases e : x i
    · simp
    rw [ord _ _ hit e]
  · intro i hi yes
    exact bits.2.1 _ hi (by dsimp only at yes;split at yes <;> simp_all)
  intro l hl yes
  exact bits.2.2 _ hl (by dsimp only at yes;split at yes <;> simp_all)

private theorem recut (iy : Index (nextRoots T hn) K q Y) (s : ℕ) :
    ∃ r, r ≤ K ∧ ∀ l, On K l → (l ≤ r ↔ (Y.s l).start < s) := by
  classical
  let ok i := On K i ∧ (Y.s i).start < s
  let r := Nat.findGreatest ok K
  have atR : 0 < r → ok r := fun pos =>
    Nat.findGreatest_of_ne_zero (P:=ok) (n:=K) rfl pos.ne'
  refine ⟨r,?_,?_⟩
  · by_cases pos : 0 < r
    · exact (atR pos).1.2
    omega
  intro l hl
  constructor
  · intro le
    have last := atR (hl.1.trans_le le)
    rcases le.lt_or_eq with lt|rfl
    · exact (iy.lt _ _ hl last.1 lt).trans last.2
    exact last.2
  intro early
  by_contra! bad
  exact Nat.findGreatest_is_greatest (P:=ok) bad hl.2 ⟨hl,early⟩

private theorem change_copy (cp : StrongCopy g x j c w s) (iy : Index (nextRoots T hn) K q Y)
    (word : Y.w = O.w) (bits : MatchBits N K (g.v zero) Y x y) :
    ∃ r, r ≤ K ∧ (f.v y).w = (g.v x).w ∧ StrongCopy f y r c w s ∧
      ∀ l ∈ active K y, ∃ i ∈ active N x,
        (i ≤ j ↔ l ≤ r) ∧ ((g.v x).s i = (f.v y).s l) := by
  have z : Contact g f zero := ⟨by rw [g.start,word]⟩
  obtain ⟨r,bound,cut⟩ := recut iy s
  have classify (i l) (hit : MatchSites N K (g.v zero) Y i l) (pos : x i = true) :
      i ≤ j ↔ l ≤ r := by
    have active := mem_active.mpr ⟨hit.1,pos⟩
    rw [cut _ hit.2.1,← hit.2.2,g.start]
    constructor
    · intro le
      have := cp.left _ active le
      unfold Span.stop at this;omega
    intro early
    by_contra! late
    have := cp.right _ active late
    omega
  have before : MatchBits N K (g.v zero) Y (beforeIndex x j) (beforeIndex y r) := by
    have h := restrict_pair bits (fun i => decide (i ≤ j)) (fun l => decide (l ≤ r))
      (fun i l hit pos => by simp [classify i l hit pos])
    simp only [decide_eq_true_eq] at h
    exact h
  have later : MatchBits N K (g.v zero) Y (fromIndex x (j+1)) (fromIndex y (r+1)) := by
    have h := restrict_pair bits (fun i => decide (j+1 ≤ i)) (fun l => decide (r+1 ≤ l))
      (fun i l hit pos => by have := classify i l hit pos; simp only [decide_eq_decide];omega)
    simp only [decide_eq_true_eq] at h
    exact h
  have after := z.after_iff bits
  have out : (f.v y).w = (g.v x).w := after.1.symm
  have out₁ : (f.v (beforeIndex y r)).w = (g.v (beforeIndex x j)).w :=
    (z.after_iff before).1.symm
  have out₂ : (f.v (fromIndex y (r+1))).w = (g.v (fromIndex x (j+1))).w :=
    (z.after_iff later).1.symm
  have lift (l) (hl : l ∈ active K y) :
      ∃ i ∈ active N x, (i ≤ j ↔ l ≤ r) ∧ O.s i = Y.s l ∧ (g.v x).s i = (f.v y).s l := by
    obtain ⟨on,bit⟩ := mem_active.mp hl
    obtain ⟨i,hit⟩ := bits.2.2 _ on bit
    have fresh : MatchSites N K (g.v x) (f.v y) i l := (after.2 _ _).mp hit
    have win := (bits.1 _ _ hit).trans bit
    refine ⟨i,mem_active.mpr ⟨hit.1,win⟩,classify _ _ hit win,?_,
      (fresh.span_period (g.valid _).toOrdered (f.valid _).toOrdered out.symm).1⟩
    rw [g.start] at hit
    exact (hit.span_period g.pin_start f.pin_start word.symm).1
  have prior (i) (hi : i ∈ active N x) : ∃ l ∈ active K y, (i ≤ j ↔ l ≤ r) := by
    obtain ⟨on,bit⟩ := mem_active.mp hi
    obtain ⟨l,hit⟩ := bits.2.1 _ on bit
    exact ⟨l,mem_active.mpr ⟨hit.2.1,(bits.1 _ _ hit).symm.trans bit⟩,classify _ _ hit bit⟩
  have noneL (h : ∀ l ∈ active K y, r < l) : ∀ i ∈ active N x, j < i := by
    intro i hi
    obtain ⟨l,hl,co⟩ := prior i hi
    exact lt_of_not_ge (fun a => (h l hl).not_ge (co.mp a))
  have noneR (h : ∀ l ∈ active K y, l ≤ r) : ∀ i ∈ active N x, i ≤ j := by
    intro i hi
    obtain ⟨l,hl,co⟩ := prior i hi
    exact co.mpr (h l hl)
  refine ⟨r,bound,out,⟨⟨cp.pos,cp.oldPos,?_,?_,?_,?_,?_,fun a => cp.first (noneL a),
    ?_,?_,?_⟩,?_,?_⟩,?_⟩
  · rw [out];exact cp.bound
  · rw [word];exact cp.oldBound
  · rw [out,word];exact cp.letter
  · intro l hl le
    obtain ⟨i,hi,co,eq,_⟩ := lift l hl
    rw [←eq]
    exact cp.left i hi (co.mpr le)
  · intro l hl lt
    obtain ⟨i,hi,co,eq,_⟩ := lift l hl
    rw [←eq]
    exact cp.right i hi (by omega)
  · rw [out,word];exact fun a => cp.last (noneR a)
  · rw [out,word];exact fun a => cp.prefix_same (noneL a)
  · rw [out,word];exact fun a => cp.suffix_same (noneR a)
  · rw [out₁,word];exact cp.shiftL
  · rw [out,out₂];exact cp.shiftR
  intro l hl
  obtain ⟨i,hi,co,_,eq⟩ := lift l hl
  exact ⟨i,hi,co,eq⟩

theorem Records.redirect [st : Stable T] (h : Records g A)
    (ix : Index (nextRoots T hn) N p O)
    (tg : ∀ i, live A i → (entry A i).tie = g.priority listCode i)
    (cp : StrongCopy g (solve A n) j c w s) :
    ∃ (K : ℕ) (q : ℕ → ℕ) (Y : Config m) (B : Chain)
      (f : Cube T (withRoots T) hn K q Y) (iy : Index (nextRoots T hn) K q Y),
      Y.w = O.w ∧ Records f B ∧
      (∀ i, live B i → (entry B i).tie = f.priority listCode i) ∧ Directed iy ∧
      ∃ r, r ≤ K ∧ (f.v (solve B n)).w = (g.v (solve A n)).w ∧
        StrongCopy f (solve B n) r c w s ∧
        ∀ l ∈ active K (solve B n), ∃ i ∈ active N (solve A n),
          (i ≤ j ↔ l ≤ r) ∧ ((g.v (solve A n)).s i = (f.v (solve B n)).s l) := by
  have band := (Computed.make g ix h tg).input (by have := st.lb;omega)
  obtain ⟨K,q,Y,B,f,iy,word,hf,tf,front⟩ := flex_front (hn:=hn) (by have := st.lb;omega) band
  refine ⟨K,q,Y,B,f,iy,word,hf,tf,⟨front⟩,change_copy cp iy word ?_⟩
  have z : Contact g f zero := ⟨by rw [g.start];exact word.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := z.pin_left208 h ga iy st.mix st.lb
  have pin' := z.edge_right208 st.mix ix hf st.lb
  have same := z.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  refine ⟨?_,?_,?_⟩
  · intro i l hit
    have eq := same.solve_eq (ga.relabel zero) gb hit
    rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
    exact eq
  · intro i hi active
    by_contra! miss
    have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) miss).1
    rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
    exact Bool.noConfusion (active.symm.trans e)
  intro l hl active
  by_contra! miss
  rw [(pin' l (hf.isOn.mpr hl) miss).1] at active
  contradiction

#print axioms Records.redirect
end Burnside253.Paths.Track
