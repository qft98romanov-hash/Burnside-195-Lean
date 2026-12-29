-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.CoreReturn
import Burnside253.NextCost

/-! Equal periods improve the one-sided loss to 11 periods minus two letters. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Bar Span)
open Descending (State)

variable {m n k N M i j t u v : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m}
    {g : Cube T D hn N p O} {f : Cube T D hn M q Y} {x : State}



namespace Contact
variable (c : Contact g f x) (iy : Index (nextRoots T hn) M q Y)
include c iy

theorem restore_choices (hit : MatchSites N M (g.v x) Y i t)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start) :
    ((MatchSites N M (g.v x) Y (i-1) (t-1) ∧ p i = p (i-1)) ∨
       g.w (Function.update x (i-1) false) i = g.w x i) ∧
    ((MatchSites N M (g.v x) Y (i+1) (t+1) ∧ p i = p (i+1)) ∨
       g.w (Function.update x (i+1) false) i = g.w x i) := by
  have hi := hit.1
  have pos := hi.1
  have ord := (g.valid x).toOrdered
  have pt := hit.period ord f.pin_start c.word
  have l : (MatchSites N M (g.v x) Y (i-1) (t-1) ∧ p i = p (i-1)) ∨
      g.w (Function.update x (i-1) false) i = g.w x i := by
    by_cases act : On N (i-1) ∧ x (i-1) = true
    swap
    · right
      unfold Cube.w
      rw [show g.v (Function.update x (i-1) false) = g.v x by
        apply g.agree
        intro d hd
        by_cases h : d = i-1
        · subst d
          rw [Function.update_self]
          exact (Bool.eq_false_iff.mpr (fun b => act ⟨hd,b⟩)).symm
        rw [Function.update_of_ne h]]
    rcases (left act.1 act.2).eq_or_lt with e|lt
    · have h : MatchSites N M (g.v x) Y (i-1) (t-1) := ⟨act.1,hl,e⟩
      exact .inl ⟨h,pt.trans (pl.trans (h.period ord f.pin_start c.word).symm)⟩
    right
    have site : InCut N M (g.v x) Y (i-1) (t-1) := by
      refine ⟨hl,by have := hi.2; omega,?_,?_⟩
      · intro a ha le
        rcases le.eq_or_lt with rfl|h
        · exact lt
        exact (ord.lt _ _ ha act.1 h).trans lt
      · intro a ha gt
        have first := (iy.strict hl hit.2.1 (by have := hit.2.1.1;omega)).1.trans_eq hit.2.2.symm
        rcases (show i ≤ a by omega).eq_or_lt with rfl|h
        · exact first
        exact first.trans (ord.lt _ _ hi ha h)
    have bar := f.pin_start.bar _ hl
    rw [←c.word] at bar
    have eq := congrArg Span.width (g.gap_back bar site.2
        (by have := iy.width_lower hl;omega) (by rwa [Nat.sub_add_cancel pos]))
    simp only [Span.width_reflect,Nat.sub_add_cancel pos] at eq
    exact eq
  have r : (MatchSites N M (g.v x) Y (i+1) (t+1) ∧ p i = p (i+1)) ∨
      g.w (Function.update x (i+1) false) i = g.w x i := by
    by_cases act : On N (i+1) ∧ x (i+1) = true
    swap
    · right
      unfold Cube.w
      rw [show g.v (Function.update x (i+1) false) = g.v x by
        apply g.agree
        intro d hd
        by_cases h : d = i+1
        · subst d
          rw [Function.update_self]
          exact (Bool.eq_false_iff.mpr (fun b => act ⟨hd,b⟩)).symm
        rw [Function.update_of_ne h]]
    rcases (right act.1 act.2).eq_or_lt with e|lt
    · have h : MatchSites N M (g.v x) Y (i+1) (t+1) := ⟨act.1,hr,e.symm⟩
      exact .inl ⟨h,pt.trans (pr.trans (h.period ord f.pin_start c.word).symm)⟩
    right
    have site : InCut N M (g.v x) Y i (t+1) := by
      refine ⟨hr,hi.2,?_,?_⟩
      · intro a ha le
        have first := hit.2.2.trans_lt (iy.strict hit.2.1 hr (by omega)).1
        rcases le.eq_or_lt with rfl|h
        · exact first
        exact (ord.lt _ _ ha hi h).trans first
      · intro a ha gt
        rcases (show i+1 ≤ a by omega).eq_or_lt with rfl|h
        · exact lt
        exact lt.trans (ord.lt _ _ act.1 ha h)
    have bar := f.pin_start.bar _ hr
    rw [←c.word] at bar
    exact congrArg Span.width (g.gap_front bar site.2 (by have := iy.width_lower hr;omega) hi)
  exact ⟨l,r⟩

/-- If one adjacent output is missing, the loss of eleven periods
requires an actual input neighbour of equal period on the other side. -/
theorem restore_one_equal (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start) :
    (Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) →
    g.w (Cube.patch i false true false) i + 2 ≤ (Y.s t).width + 11*p i := by
  have hi := hit.1
  have pos := hi.1
  have ord := (g.valid x).toOrdered
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  have lo := g.restore_loss hi (.inr (show i-1+1=i by omega))
    (fun _ _ => l.imp_left (fun ⟨_,e⟩ => e))
  have up := g.restore_loss hi (.inl (show i+1=i+1 by rfl))
    (fun _ _ => r.imp_left (fun ⟨_,e⟩ => e))
  have eq := g.restore_identity hi x
  rw [bit] at eq
  rw [←hit.width ord f.pin_start c.word]
  intro missing
  change g.w (Cube.patch i false true false) i + 2 ≤ g.w x i + 11*p i
  rcases missing with a|a
  · have left := l.resolve_left (fun ⟨q,_⟩ => a.2 _ q)
    omega
  · have right := r.resolve_left (fun ⟨q,_⟩ => a.2 _ q)
    omega


open Descending (entry swap Chain)
variable {A B : Chain}

/-- Every restored pin is one actual reading in the matched table, provided
one adjacent site is missing and the exterior neighbor has not intruded. -/
theorem restore_cell (h : Records g A) (hf : Records f B) (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start)
    (missing : Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) :
    ∃ a b, (g.w (Cube.patch i false true false) i:ℤ) = (entry B t).F a false b := by
  have pair := c.paired h hf
  have pos := hit.1.1
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  have init (z : Bool) : swap z false = z := by cases z <;> rfl
  have restore := g.restore_identity hit.1 x
  rw [bit] at restore
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  rcases l with ⟨m,_⟩ | l
  · have void := missing.resolve_left (fun v => v.2 _ m)
    have same := r.resolve_left (fun z => void.2 _ z.1)
    refine ⟨x (i-1),false,?_⟩
    rw [←pair.table hit _ _ _ (fun no => (no m).elim) (fun _ => rfl),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i-1),Function.update_of_ne (by omega : i+1 ≠ i-1),bit] at restore
    omega
  rcases r with ⟨m,_⟩ | r
  · refine ⟨false,x (i+1),?_⟩
    rw [←pair.table hit _ _ _ (fun _ => rfl) (fun no => (no m).elim),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at restore
    omega
  refine ⟨false,false,?_⟩
  rw [←pair.table hit _ _ _ (fun _ => rfl) (fun _ => rfl),
    Incoming.relabel_entry (pair.places _ _ hit).1]
  simp only [Incoming.relabelEntry,init,bit,h.reading _ (h.isOn.mpr hit.1)]
  have val := g.reduce hit.1 x
  rw [bit] at val
  omega

theorem directed_cell (h : Records g A) (hf : Records f B) (hit : MatchSites N M (g.v x) Y i t) (bit : x i = true)
    (hl : On M (t-1)) (hr : On M (t+1))
    (pl : q t = q (t-1)) (pr : q t = q (t+1))
    (left : On N (i-1) → x (i-1) = true →
      ((g.v x).s (i-1)).start ≤ (Y.s (t-1)).start)
    (right : On N (i+1) → x (i+1) = true →
      (Y.s (t+1)).start ≤ ((g.v x).s (i+1)).start)
    (missing : Missing N M (g.v x) Y (t-1) ∨ Missing N M (g.v x) Y (t+1)) :
    ∃ a b, (Missing N M (g.v x) Y (t-1) → a=false) ∧
      (Missing N M (g.v x) Y (t+1) → b=false) ∧ (g.w (Cube.patch i false true false) i:ℤ) = (entry B t).F a false b := by
  have pair := c.paired h hf
  have pos := hit.1.1
  have off (z : Bool) : swap z z = false := by cases z <;> rfl
  have init (z : Bool) : swap z false = z := by cases z <;> rfl
  have restore := g.restore_identity hit.1 x
  rw [bit] at restore
  obtain ⟨l,r⟩ := c.restore_choices iy hit hl hr pl pr left right
  rcases l with ⟨m,_⟩ | l
  · have void := missing.resolve_left (fun v => v.2 _ m)
    have same := r.resolve_left (fun z => void.2 _ z.1)
    refine ⟨x (i-1),false,fun z => (z.2 _ m).elim,fun _ => rfl,?_⟩
    rw [←pair.table hit _ _ _ (fun no => (no m).elim) (fun _ => rfl),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i-1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i-1),Function.update_of_ne (by omega : i+1 ≠ i-1),bit] at restore
    omega
  rcases r with ⟨m,_⟩ | r
  · refine ⟨false,x (i+1),fun _ => rfl,fun z => (z.2 _ m).elim,?_⟩
    rw [←pair.table hit _ _ _ (fun _ => rfl) (fun no => (no m).elim),
      Incoming.relabel_entry (pair.places _ _ hit).1]
    simp only [Incoming.relabelEntry,off,init,bit,h.reading _ (h.isOn.mpr hit.1)]
    rw [g.reduce hit.1 (Function.update x (i+1) false),Function.update_self,
      Function.update_of_ne (by omega : i ≠ i+1),Function.update_of_ne (by omega : i-1 ≠ i+1),bit] at restore
    omega
  refine ⟨false,false,fun _ => rfl,fun _ => rfl,?_⟩
  rw [←pair.table hit _ _ _ (fun _ => rfl) (fun _ => rfl),
    Incoming.relabel_entry (pair.places _ _ hit).1]
  simp only [Incoming.relabelEntry,init,bit,h.reading _ (h.isOn.mpr hit.1)]
  have val := g.reduce hit.1 x
  rw [bit] at val
  omega

#print axioms directed_cell
end Contact
end Burnside253.Paths.Track
