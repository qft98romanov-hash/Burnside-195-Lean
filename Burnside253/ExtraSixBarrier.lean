-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ExtraSixDoors
import Burnside253.ExtraSixTrim

/-! No internal marks on the six-copy window. The pair of separators
is chosen jointly for both words. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}

theorem Index.first_mark {v d} {I : Square.Span}
    (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (start : d ≤ L.length)
    (band : ix.ReadyBand d (L.length+7*a.length))
    (rich : Square.Rich (nextRoots T hn) X.w v I)
    (later : L.length < I.start) (early : I.stop < L.length+6*a.length) :
    ∃ j, On N j ∧ L.length < (X.s j).start ∧ (X.s j).start ≤ L.length+a.length ∧
      (X.s j).stop < L.length+3*a.length := by
  rcases le_or_gt I.start (L.length+a.length) with left|right
  · have b := raw_stop ha old sub ex rich left (by omega)
    obtain ⟨j,on,s,_⟩ := band v I rich (by omega) (by omega)
    exact ⟨j,on,by rw [s];omega,by rw [s];omega,by rw [s];omega⟩
  have pa := ha.1.length_pos
  let J : Square.Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Square.Span.stop;omega
  have bl := Index.block_shift ex (by decide)
  have hit : Square.Rich (nextRoots T hn) X.w v J :=
    bl.symm.rich rich (by omega) (by omega) (by omega) jw.symm
  exact ix.first_mark ha old sub ex start band hit (by omega) (by omega)
termination_by I.start
decreasing_by omega

theorem Records.six_gap (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (start : (X.s i).start ≤ L.length)
    (no : ¬∃ j, On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority code j) :
    Incoming.step A n zero i = Incoming.step B n zero i := by
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X head start
  have pa := ha.1.length_pos
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using front) (by omega)
  have last : (X.s t).stop < (L++(List.replicate 6 a).flatten).length := by
    rw [List.length_append,length_flatten_replicate];omega
  obtain ⟨ot',st,_⟩ := ix.prefix_site iy ex ey ot last
  have matchAB := h.prefix_match hf ix iy ex ey ot last tg tf
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ t) :=
    (ix.prefix_sites iy ex ey ot last j ⟨lo,hi.trans ot.2⟩ hi).2
  have ends (u : On N (t+1)) : L.length+6*a.length ≤ (X.s (t+1)).stop := by
    by_contra! bad
    exact no (ix.first_mark ha old sub ex start reg (ix.rich u) (back u) bad)
  have ends' (u : On M (t+1)) : L.length+6*a.length ≤ (Y.s (t+1)).stop := by
    by_contra! bad
    obtain ⟨v,s,_⟩ := iy.prefix_site ix ey ex u (by
      rw [List.length_append,length_flatten_replicate];omega)
    rw [s] at bad
    exact (ends v).not_gt bad
  obtain ⟨b,hb,hit,_⟩ := ha.hidden_root hn old sub
  obtain ⟨P,Q,V,e,lo,len,tail⟩ := double_cyclic pa hit
  have le := congrArg List.length e
  simp only [List.length_append,length_flatten_replicate] at le
  have size := len
  rw [List.length_append] at size
  have off : ∃ z : ℕ, (z=1 ∨ z=2) ∧ (X.s t).stop ≤ L.length+z*a.length+P.length ∧
      (On N (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (X.s (t+1)).start) ∧
      (On M (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (Y.s (t+1)).start) := by
    by_cases small : (X.s t).stop ≤ L.length+a.length+P.length
    · refine ⟨1,.inl rfl,by omega,?_,?_⟩
      · intro u
        by_contra! bad
        have := ix.stop_in_power (z:=4*a.length) ha old sub ex u (by omega) (by omega)
        have := ends u
        omega
      · intro u
        by_contra! bad
        have := iy.stop_in_power (z:=4*a.length) ha old sub ey u (by omega) (by omega)
        have := ends' u
        omega
    refine ⟨2,.inr rfl,by omega,?_,?_⟩
    · intro u
      have := ix.split_six ha.1 ex hb e len ot u front (ends u) (by omega)
      omega
    · intro u
      have := iy.split_six ha.1 ey hb e len ot' u (by rw [←st];exact front) (ends' u)
        (by rw [←st];omega)
      omega
  obtain ⟨z,early,before,after,after'⟩ := off
  let H := L++(List.replicate z a).flatten++P
  have cut : L++(List.replicate 6 a).flatten =
      H++ten b++Q++ten b++(V++(List.replicate (6-(z+3)) a).flatten) := by
    conv => lhs;arg 2;rw [show 6=z+3+(6-(z+3)) by omega,flatten_replicate_add,flatten_replicate_add,e]
    simp only [H,List.append_assoc]
  have hl : H.length = L.length+z*a.length+P.length := by
    simp only [H,List.length_append,length_flatten_replicate]
  rw [cut,List.append_assoc (H++ten b++Q++ten b)] at ex ey
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf ot ot' ex ey hb hb
    (by omega) (fun j => by simp only [List.length_append];have := after j;omega)
    (fun j => by simp only [List.length_append];have := after' j;omega) mks tg tf
  exact matchAB.flat_step h.force_valid hf.force_valid (by rw [same]) (matchAB.paid_flat same flat) flat
    (fun l r v _ _ _ => tie l r v) head.1 it

end Burnside253.Paths.Track
