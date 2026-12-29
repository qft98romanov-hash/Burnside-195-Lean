-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BridgeLift
import Burnside253.Mirror49

/-! Reflection and passage to a core vertex shared by every panel
containing the chosen word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry
open Descending (State)
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k N M i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {D : RankData m} {hn : 1 ≤ n} {A B C E O Y : Config m} {p q : ℕ → ℕ}

namespace Cube227
variable (g : Cube227 T D hn N p O)

theorem reflect_from (f : Cube227 T D hn N q Y)
    (base : Reflected N p q O Y) {x y : State}
    (bits : ∀ i, On N i → y (N+1-i) = x i) :
    Reflected N p q (g.v x) (f.v y) := by
  by_cases h : ∃ i, i ∈ active N x
  · obtain ⟨i,mem⟩ := h
    obtain ⟨hi,xi⟩ := mem_active.mp mem
    have yi := (bits i hi).trans xi
    have eq : ∀ j, On N j →
        Function.update y (N+1-i) false (N+1-j) = Function.update x i false j := by
      intro j hj
      by_cases e : j = i
      · subst j; simp
      have ne : N+1-j ≠ N+1-i := by have := hi.2;have := hj.2;omega
      rw [Function.update_of_ne ne,Function.update_of_ne e,bits _ hj]
    have small := reflect_from f base eq
    have u := g.pair hi x
    have v := f.pair hi.reverse y
    rw [← xi,Function.update_eq_self] at u
    rw [← yi,Function.update_eq_self] at v
    exact small.step g.rules.selected (g.valid _).toOrdered (g.valid _).toOrdered
      (f.valid _).toOrdered hi u v
  · have a : ∀ i, On N i → x i = false := by
      intro i hi
      cases e : x i
      · rfl
      exact (h ⟨i,mem_active.mpr ⟨hi,e⟩⟩).elim
    have b : ∀ j, On N j → y j = false := by
      intro j hj
      have z := (bits _ hj.reverse).trans (a _ hj.reverse)
      rw [show N+1-(N+1-j) = j by have := hj.2;omega] at z
      exact z
    rw [g.agree (y:=zero) a,f.agree (y:=zero) b,g.start,f.start]
    exact base
termination_by (active N x).card
decreasing_by
  rw [active_minus]
  exact Finset.card_erase_lt_of_mem mem

end Cube227

theorem Reach227.value {s : Finset ℕ} (sel : D.Rel = Selection.nextRel T k)
    (h : Reach227 T D hn N p O s A) : (setData T D).toTower.cls (k+1) A.w = (setData T D).toTower.cls (k+1) O.w := by
  induction h with
  | base => rfl
  | turn _ _ _ _ e ih =>
    obtain ⟨L,V,R,b,S,X,G,Y,h,f,_,u,v,_⟩ := e.side
    exact (insert_class sel (forget (c:=n)
      ⟨L,V,R,b,S,u,h.root,h.maximal,h.eq,by simp,f.result.trans v.symm⟩)).trans ih

end Burnside253.Paths.Track

namespace Burnside253.Paths.Bridge
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Track Action
open Descending (Chain State live site next flat entry)
open Sweep (Width len bound Flip Guard mix)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {X Y Z U V : Wd m} {x y : State}

def Together (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m) (X Y : Wd m) : Prop :=
  ∃ (P : Panel T D) (x y : State), P.w x = X ∧ P.w y = Y

namespace Panel
variable (P : Panel T D)

theorem value (x : State) : (setData T D).toTower.cls (k+1) (P.w x) =
    (setData T D).toTower.cls (k+1) P.O.w :=
  (P.g.reach x).value P.g.rules.selected

theorem empties (x y : State) (z : P.w x = []) : P.w y = [] := by
  have off : ∀ i, ¬ live P.A i := by
    intro i h
    obtain ⟨_,a,hc,_,run⟩ := P.mark x h
    rw [z] at run
    have o := run.bound
    rw [List.length_nil] at o
    have := (P.mark x h).1
    have := (P.mark x h).pos
    unfold Square.Span.stop at o
    omega
  exact (P.sheet.same _ _ (fun i hi => (off i hi).elim)).trans z

theorem mirror (x y : State) : Together T D (invRev (P.w x)) (invRev (P.w y)) := by
  have hn := P.lb
  obtain ⟨q,Y,base,iy,ord⟩ := P.ix.mirrored
  have inv := P.initial.inv (by omega) P.g.rules.selected
  rw [←base.word] at inv
  obtain ⟨L,V,R,eq,fl,fv,fr⟩ := inv.2
  have v := initial_ends_of hn P.g.rules.selected inv.1.1 eq fl fv fr iy ord
  let f := Cube227.make (rules227 P.g.rules.selected) v
  obtain ⟨B,hf,_⟩ := f.frames iy (fun _ _ _ => false)
  let Q : Panel T D := ⟨hn,P.N,q,Y,f,iy,B,hf,inv⟩
  let rev := fun (x : State) (j : ℕ) => x (P.N+1-j)
  have ok (u : State) (i : ℕ) (hi : On P.N i) : rev u (P.N+1-i) = u i := by
    unfold rev;rw [show P.N+1-(P.N+1-i) = i by have := hi.2;omega]
  exact ⟨Q,rev x,rev y,(P.g.reflect_from f base (ok x)).word,(P.g.reflect_from f base (ok y)).word⟩

/-- A reading can be followed at any vertex if its width exceeds
95 periods. At the origin 52 already suffices. -/
theorem follow (hx : Strip T D 103 (P.w x)) {L M R a S : Wd m}
    (eq : P.w x = L++M++R) (rt : Selection.Root T k a)
    (occ : ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L M R)
    (pow : M++S = (List.replicate n a).flatten)
    (big : 95*a.length < M.length ∨ x = zero ∧ 52*a.length ≤ M.length)
    (result : T.can k (L++invRev S++R) = Y) : ∃ y, P.w y = Y := by
  have hn := P.lb
  obtain ⟨z,⟨hit,l,r,p⟩,_⟩ := Marks.of_maxOcc (nextRoots_ctx T D (by omega) P.g.rules.selected)
    eq occ ((at_root P.g.rules.selected (by omega)).mpr rt)
    ⟨n,(show M <+: _ from ⟨S,pow⟩).isInfix⟩ (by omega)
  have wd : z.width = M.length := by unfold Marks.Mark.width;omega
  have sup : ∃ i, live P.A i ∧ P.s x i = z.start ∧ len P.A x i = (z.width:ℤ) := by
    rcases big with b|⟨rfl,b⟩
    · obtain ⟨i,hi,st,_,le⟩ := P.sheet.cover x z hit (by omega)
      exact ⟨_,hi,st,le⟩
    · obtain ⟨i,hi,st,_⟩ := P.find (Square.marked_bar hit) (by
        change 52*z.line.p ≤ z.width;omega)
      exact ⟨i,hi,by unfold s;rw [st];rfl,by
        rw [P.h.length_at hi];change ((P.b zero i).width:ℤ) = _;rw [st];rfl⟩
  obtain ⟨i,hi,st,le⟩ := sup
  obtain ⟨L',U',R',a',S',eq',st',_,le',rt',_,pow',out'⟩ :=
    P.sheet.turn_at ((P.sheet.reads.width hx).mono (by omega)) hi
  have same := eq.symm.trans eq'
  rw [List.append_assoc,List.append_assoc] at same
  obtain ⟨rfl,tail⟩ := List.append_inj same (by omega)
  obtain ⟨rfl,rfl⟩ := List.append_inj tail (by omega)
  have ra := coincident rt rt' ⟨S,pow⟩ ⟨S',pow'⟩ (by omega)
  subst a'
  have rs := List.append_cancel_left (pow.trans pow'.symm)
  subst S'
  exact ⟨_,out'.symm.trans result⟩

end Panel
end Burnside253.Paths.Bridge
