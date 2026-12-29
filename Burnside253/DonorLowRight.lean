-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.DonorLowMargin
import Burnside253.NextOneEdgeRight

/-! Reflection of the one-phase strict block and its short margin. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span)
open Descending (State Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N K t i j u : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p v v' : ℕ → ℕ} {O Y Y' : Config m} {A C C' : Chain}
    {g : Cube T (withRoots T) one N p O} {l : Cube T (withRoots T) one K v Y}
    {l' : Cube T (withRoots T) one K v' Y'}
    {F G W X L : Wd m}

theorem Records.cover_margin_right32 [Burnside253.Paths.Hub.Stable T] (h : Records g A)
    (ix : Index (nextRoots T one) N p O) [back : Backward ix L.length]
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (ct : Contact g l (Incoming.solve A n)) (il : Index (nextRoots T one) K v Y)
    (il' : Index (nextRoots T one) K v' Y') (hl' : Records l' C')
    (tl' : ∀ j, live C' j → (entry C' j).tie = l'.priority listCode j)
    (final : Reflected K v v' Y Y') (lb : 195 ≤ n)
    (fixed : invRev X ∈ Decided.fixedWords T) (right : L <:+ X) (suf : L <:+ O.w)
    (miss : ¬ReachesRight Y.w L G) (eq : Y.w = F++ten W++G)
    (ss : StrictShift Y v K F.length W.length t u 1)
    (prior : On K (K+1-u-1) → ¬Descending.silent C' (K+1-u-1) true →
      (Y'.s (K+1-u-1)).start ≤ (invRev G).length) (enough : t+4 ≤ u)
    (last : MatchSites N K (g.v (Incoming.solve A n)) Y i j) (early : j+3 ≤ u)
    (nxt : On N (i+1)) (equal : p (i+1) = p i)
    (room : O.w.length - (O.s i).stop + 32*p i ≤ L.length) :
    j+3 = u ∧ F.length+10*W.length-(Y.s u).stop < (W.length-(Y.s t).width)+marginSize (Y.s t).width W.length (v t) := by
  have rev := final.word
  obtain ⟨q,Q,B,f,base,iz,hf,tf⟩ := g.reversed_chart ix (by omega)
  have old := base.word
  haveI : Forward iz (invRev L).length := by
    rw [FreeGroup.invRev_length]
    exact back.mirror base iz
  have out := h.reflect_output hf base tg tf
  have contact : Contact f l' (Incoming.solve B n) :=
    ⟨by rw [out.word,ct.word,rev]⟩
  have ht := ss.first.1.1
  have hu := ss.last.1.2
  have edge : MatchSites N K (f.v (Incoming.solve B n)) Y' (N+1-i) (K+1-j) := by
    refine ⟨last.1.reverse,last.2.1.reverse,?_⟩
    rw [out.start last.1,final.start last.2.1,last.span (g.valid _).toOrdered l.pin_start ct.word,
      ct.word]
  have absent : ¬ReachesLeft Y'.w (invRev L) (invRev G) := by
    rw [rev]
    rintro ⟨V,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact miss ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  have eq' : Y'.w = invRev G ++ ten (invRev W) ++ invRev F := by
    simp only [rev,eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have bound := hf.cover_margin32 iz tf contact il' hl' tl' lb fixed (prefix_invRev_of_suffix right)
    (by rw [old];exact prefix_invRev_of_suffix suf) absent eq'
    (ss.mirror_one eq final l.pin_start) prior (by omega) edge (by omega)
    (by rw [show N+1-i-1=N+1-(i+1) by omega,base.period _ nxt,base.period _ last.1,equal])
    (by rw [base.start last.1,base.period _ last.1,FreeGroup.invRev_length];exact room)
  obtain ⟨_,w,p'⟩ := ss.same_phase (j:=u) (by omega) le_rfl
  rw [final.start ss.last.1,final.width ss.last.1,final.period _ ss.last.1,
    FreeGroup.invRev_length,FreeGroup.invRev_length,w,p',eq,List.length_append,
    List.length_append,ten,length_flatten_replicate] at bound
  omega


end Burnside253.Paths.Track
