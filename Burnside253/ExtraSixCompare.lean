-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraSixBlocks

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Square (Span)
variable {m n k i N M H : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X Y J : Config m}
    {p q w : ℕ → ℕ} {L U W V Z a : Wd m} {A B C : Chain}
    {g : Cube T (withRoots T) hn N p X} {f : Cube T (withRoots T) hn M q Y}
    {e : Cube T (withRoots T) hn H w J}

theorem Records.extended_six (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (lb : 195 ≤ n) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  rcases h.complete_or_hidden hf ix iy front dest ha old sub ex ey head room tg tf with done|reg
  · exact done
  by_cases edge : (X.s i).start ≤ L.length
  swap
  · have cap : (X.s i).stop < L.length+4*a.length := by
      have : (X.s i).start ≤ L.length+3*a.length := by unfold Span.stop at room;omega
      have := ix.stop_in_power (z:=(X.s i).start-L.length) ha old sub ex head (by omega) (by omega)
      omega
    exact (h.central_six hf ix iy ex ey reg head (by omega) room cap lb ha.1.length_pos tg tf).same
  by_cases early : ∃ j, On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length
  · obtain ⟨j,hj,lo,first,stop⟩ := early
    exact (h.early_six hf ix iy ex ey reg head edge hj lo first stop ha.1.length_pos tg tf).same
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  exact h.six_gap hf ix iy ha old sub ex' ey reg head edge early tg tf

theorem Records.compare_six (h : Records g A) (hf : Records f B) (he : Records e C)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (iz : Index (nextRoots T hn) H w J) (aux : ∀ d, Forward iz d)
    (front : ∀ d, Forward ix d) (dest : ∀ d, Forward iy d)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    (ez : J.w = L++(List.replicate 10 a).flatten++V)
    (head : On N i) (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (lb : 195 ≤ n) (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (te : ∀ j, live C j → (entry C j).tie = e.priority listCode j) :
    Incoming.step A n zero i = Incoming.step B n zero i ∧ live B i := by
  letI := front (L++(List.replicate 6 a).flatten).length
  letI := dest (L++(List.replicate 6 a).flatten).length
  letI := aux (L++(List.replicate 6 a).flatten).length
  have short : (X.s i).stop < (L++(List.replicate 6 a).flatten).length := by
    rw [List.length_append,length_flatten_replicate]
    by_cases edge : (X.s i).start ≤ L.length
    · have := ha.1.length_pos
      have := ix.stop_in_power (z:=0) ha old sub ex head (by omega) (by omega)
      omega
    omega
  have ez' : J.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++V) := by
    rw [ez,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  obtain ⟨on,same,_⟩ := ix.prefix_site iz ex ez' head short
  rw [same] at room
  exact ⟨(he.extended_six h iz ix aux front ez ex on room lb ha old sub te tg).symm.trans
    (he.extended_six hf iz iy aux dest ez ey on room lb ha old sub te tf),
    hf.isOn.mpr (ix.prefix_site iy ex ey head short).1⟩

end Burnside253.Paths.Track
