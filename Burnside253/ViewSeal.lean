import Burnside253.GlueFlat
import Burnside253.HubRecognition
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TailChartSeven
import Burnside253.TailRotation
import Burnside253.GlueHidden

/-! A periodic window after the final mark in the old prefix chart
can force every decision in that chart to be zero. Four common copies
suffice when each contains a full selected tenth power. -/
namespace Burnside253.Paths.Hub.TailChart
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Track
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
variable {m n k N d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {P Q L U V F G a b Z : Wd m} {O : Config m} {p : ℕ → ℕ}
    {g : Cube T (withRoots T) hn N p O} {A : Chain}

variable (t : TailChart T P L U V) (mem : P++Q ∈ Decided.fixedWords T)
    (ix : Index (nextRoots T hn) N p O) (h : Records g A)
    (ex : O.w = T.can k P)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (last : On N N)
include t mem ix h ex tg last

/-- The first two common copies supply two separators. A mark of
the fixed word beginning before the end of these copies would end
strictly inside the shared four copies and survive in the prefix chart. -/
theorem seal_four [Burnside253.Paths.Hub.Stable T] (front : ∀ d, Forward ix d) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hb : Selection.Root T k b) (part : ten b <:+: a)
    (e : L = F++(List.replicate 4 a).flatten++G)
    (after : (O.s N).stop ≤ F.length) : Incoming.solve A n = zero := by
  obtain ⟨M,q,Y',B,f,iy,word,hf,tf,dest,fixed⟩ := front_fixed hn mem
  letI := front (F++(List.replicate 4 a).flatten).length
  letI := dest (F++(List.replicate 4 a).flatten).length
  have x : O.w = F++(List.replicate 4 a).flatten++(G++V) := by
    rw [ex,t.target,e,List.append_assoc (F++_)]
  have y : Y'.w = F++(List.replicate 4 a).flatten++(G++U++Q) := by
    simp only [word,t.source,e,List.append_assoc]
  have early : (O.s N).stop < (F++(List.replicate 4 a).flatten).length := by
    have pos := ha.1.length_pos
    rw [List.length_append,length_flatten_replicate]
    omega
  have ab := h.prefix_match hf ix iy x y last early tg tf
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ N) :=
    (ix.prefix_sites iy x y last early j ⟨lo,hi⟩ hi).2
  have later (j : On M (N+1)) : F.length+2*a.length < (Y'.s (N+1)).start := by
    by_contra! bad
    have bound := iy.stop_in_power ha old sub y j bad (by omega)
    have no := (iy.prefix_site ix y x j (by
      rw [List.length_append,length_flatten_replicate];omega)).1.2
    omega
  obtain ⟨H,K,dec⟩ := part
  have cut : F++(List.replicate 4 a).flatten =
      F++H++ten b++(K++H)++ten b++(K++a++a) := by
    rw [← dec]
    simp only [List.replicate_succ,List.flatten_cons,List.replicate_zero,List.flatten_nil,
      List.append_nil,List.append_assoc]
  have ends : (F++H++ten b++(K++H)++ten b).length ≤ F.length+2*a.length := by
    rw [← dec]
    simp only [List.length_append]
    omega
  rw [cut,List.append_assoc (F++H++ten b++(K++H)++ten b)] at x y
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf last (hf.isOn.mp ab.lastB) x y hb hb
    (by rw [List.length_append];omega) (fun j => by have := j.2;omega)
    (fun j => ends.trans (later j).le) mks tg tf
  apply Incoming.zero_iff.mpr
  intro i hi
  have j := h.isOn.mp hi
  have eq := ab.flat_step h.force_valid hf.force_valid (by rw [same]) (ab.paid_flat same flat) flat
    (fun l r v _ _ _ => tie l r v) j.1 j.2
  exact eq.trans (fixed i (ab.liveB j.1 j.2))

/-- A fifth copy in the old normal form forces the first four
into the unchanged prefix, since V cannot absorb the separator. -/
theorem seal_five [Burnside253.Paths.Hub.Stable T] (front : ∀ d, Forward ix d) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hb : Selection.Root T k b) (part : ten b <:+: a)
    (e : O.w = F++(List.replicate d a).flatten++G)
    (after : (O.s N).stop ≤ F.length) (hd : 5 ≤ d) : Incoming.solve A n = zero := by
  let W := F++(List.replicate 4 a).flatten
  let R := (List.replicate (d-5) a).flatten++G
  have full : O.w = W++(a++R) := by
    rw [e,show d=4+((d-5)+1) by omega,flatten_replicate_add]
    simp only [W,R,List.replicate_succ,List.flatten_cons,List.append_assoc]
  have total := ex.trans t.target
  have len : W.length ≤ L.length := by
    by_contra! bad
    have s : a++R <:+ O.w := ⟨W,full.symm⟩
    have o : V <:+ O.w := ⟨L,total.symm⟩
    have cmp := congrArg List.length (total.symm.trans full)
    rw [List.length_append,List.length_append] at cmp
    have tail := List.suffix_of_suffix_length_le s o (by omega)
    exact t.triangle.2.2.1.2 b hb.prim (fun i _ hi => hb.fresh i hi)
      (part.trans ((List.prefix_append _ _).isInfix.trans tail.isInfix))
  obtain ⟨K,pre⟩ := List.prefix_of_prefix_length_le
    (show W <+: O.w from ⟨_,full.symm⟩) (show L <+: O.w from ⟨V,total.symm⟩) len
  exact t.seal_four mem ix h ex tg last front ha old sub hb part pre.symm after

end Burnside253.Paths.Hub.TailChart
