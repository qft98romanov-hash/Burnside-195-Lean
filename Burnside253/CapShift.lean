-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.UnitReject
import Burnside253.LineAnchor

/-! Periodicity in either of two independently chosen complete
charts of the final word and its inverse. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
variable {m n k N t u i j e r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {L R a : Wd m} {X : Config m} {p : ℕ → ℕ} {A : Chain}
    {g : Cube T (withRoots T) hn N p X} {F : Roots (Fin m × Bool)}

open FreeGroup (invRev)

def InsideLong (X : Config m) (N l v i : ℕ) : Prop :=
  On N i ∧ l < (X.s i).start ∧ (X.s i).stop < l+113*v

structure LongShift (X : Config m) (p : ℕ → ℕ) (N l v t u r : ℕ) : Prop where
  first : InsideLong X N l v t
  last : InsideLong X N l v u
  range : ∀ j, t ≤ j ∧ j ≤ u → InsideLong X N l v j
  pos : 0 < r
  move : ∀ j, t ≤ j → j+r ≤ u → (X.s (j+r)).start = (X.s j).start+v ∧
    (X.s (j+r)).width = (X.s j).width ∧ p (j+r) = p j

theorem Records.period_long_range (h : Records g A) (ex : X.w = L++(List.replicate 113 a).flatten++R)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ht : 0 < t) (hr : 0 < r)
    (inside : ∀ j, t ≤ j → j ≤ u → InsideLong X N L.length a.length j)
    (move : ∀ j, t ≤ j → j+r ≤ u →
      (X.s (j+r)).start = (X.s j).start+a.length ∧ p (j+r) = p j) :
    Incoming.Repeated A t u r := by
  refine ⟨ht,hr,?_,?_⟩
  · intro j lo hi
    rw [h.period _ (h.isOn.mpr (inside _ (by omega) hi).1),
      h.period _ (h.isOn.mpr (inside j lo (by omega)).1),(move j lo hi).2]
  · intro j lo hi
    have eq : j-1+1 = j := by omega
    symm
    rw [← eq]
    apply h.three_entry (q:=113) ex _ tg
    intro b hb
    have m := inside (j-1+b) (by omega) (by omega)
    have v := inside (j-1+b+r) (by omega) (by omega)
    have mov := move (j-1+b) (by omega) (by omega)
    exact ⟨m.1,v.1,m.2.1,v.2.2,mov.1,mov.2.symm⟩

namespace LongShift
variable (s : LongShift X p N L.length a.length t u r)
    (ex : X.w = L++(List.replicate 113 a).flatten++R)
include s ex

theorem block (h : Records g A)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.Repeated A t u r :=
  h.period_long_range ex tg s.first.1.1 s.pos (fun j l d => (s.range j) ⟨l,d⟩)
    (fun j l d => ⟨(s.move j l d).1,(s.move j l d).2.2⟩)

variable {Y : Config m} {q : ℕ → ℕ} {f : Cube T (withRoots T) hn N q Y}


theorem mirror_inside (base : Reflected N p q X Y)
    (lo : N+1-u ≤ j) (hi : j ≤ N+1-t) :
    InsideLong Y N (invRev R).length (invRev a).length j := by
  have st := s.first.1.1
  have en := s.last.1.2
  have v := (s.range (N+1-j)) ⟨by omega,by omega⟩
  have len : X.w.length = L.length+113*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,length_flatten_replicate]
  have l := v.2.1
  have d := v.2.2
  have b := base.start v.1
  have c := base.stop v.1 (by omega)
  rw [show N+1-(N+1-j)=j by omega] at b c
  unfold InsideLong On
  rw [b,c,FreeGroup.invRev_length,FreeGroup.invRev_length]
  unfold Span.stop at d ⊢
  omega

theorem mirror_block (base : Reflected N p q X Y) (hf : Records f A)
    (tf : ∀ j, live A j → (entry A j).tie = f.priority listCode j) :
    Incoming.Repeated A (N+1-u) (N+1-t) r := by
  have eq : Y.w = invRev R++(List.replicate 113 (invRev a)).flatten++invRev L := by
    simp only [base.word,ex,FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  have st := s.first.1.1
  have en := s.last.1.2
  apply hf.period_long_range eq tf (by omega) s.pos (fun _ => s.mirror_inside ex base)
  intro j lo hi
  let b := N+1-(j+r)
  have l : t ≤ b := by unfold b;omega
  have d : b+r ≤ u := by unfold b;omega
  obtain ⟨start,width,per⟩ := s.move b l d
  have v := (s.range b) ⟨l,by omega⟩
  have w := (s.range (b+r)) ⟨by omega,d⟩
  have right := v.2.2
  have bound := w.2.2
  have len : X.w.length = L.length+113*a.length+R.length := by
    rw [ex,List.length_append,List.length_append,length_flatten_replicate]
  have br : N+1-b = j+r := by unfold b;omega
  have bj : N+1-(b+r) = j := by unfold b;omega
  have l₁ := base.start v.1
  have l₂ := base.start w.1
  have p₁ := base.period _ v.1
  have p₂ := base.period _ w.1
  rw [br] at l₁ p₁
  rw [bj] at l₂ p₂
  rw [l₁,l₂,p₁,p₂,FreeGroup.invRev_length,per]
  unfold Span.stop at right bound ⊢
  exact ⟨by omega,rfl⟩

end LongShift
end Burnside253.Paths.Track

