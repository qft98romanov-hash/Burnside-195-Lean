-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastMix
import Burnside253.NearQuiet

/-! Six common copies in the actual chart suffice for the entire
descending solution, assuming ten copies occur somewhere in the old
language. The location of the drop is at most one period beyond
the first strict mark. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
open Decided (fixedWords)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Config m} {p : ℕ → ℕ} {L U W Z a : Wd m} {A : Chain}
    {g : Cube T (withRoots T) hn N p X}

theorem Index.early_raw {v} {I : Square.Span}
    (ix : Index (nextRoots T hn) N p X)
    (ha : NewFree T a) (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (rich : Square.Rich (nextRoots T hn) X.w v I)
    (later : L.length < I.start) (early : I.stop < L.length+6*a.length) :
    ∃ J : Square.Span, Square.Rich (nextRoots T hn) X.w v J ∧ L.length < J.start ∧ J.start ≤ L.length+a.length ∧
      J.stop < L.length+3*a.length := by
  rcases le_or_gt I.start (L.length+a.length) with left|right
  · have b := raw_stop ha old sub ex rich left (by omega)
    exact ⟨I,rich,later,left,by omega⟩
  have pa := ha.1.length_pos
  let J : Square.Span := ⟨I.start-a.length,I.width⟩
  have js : J.start+a.length = I.start := by simp only [J];omega
  have jw : J.width = I.width := rfl
  have je : J.stop+a.length = I.stop := by unfold Square.Span.stop;omega
  have bl := Index.block_shift ex (by decide)
  have hit : Square.Rich (nextRoots T hn) X.w v J :=
    bl.symm.rich rich (by omega) (by omega) (by omega) jw.symm
  exact ix.early_raw ha old sub ex hit (by omega) (by omega)
termination_by I.start
decreasing_by omega

theorem Records.solve_old_six [Stable T] (h : Records g A)
    (mix : Splice6 T) (lb : 195 ≤ n) (ix : Index (nextRoots T hn) N p X)
    (frontier : ∀ d, Forward ix d) (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (other : joinAt a 6 L W ∈ fixedWords T)
    (head : On N i) (bound : (X.s i).start ≤ L.length+a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j) :
    Incoming.solve A n i = false := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  have pa := ha.1.length_pos
  have earlier {t : ℕ} (ht : On N t) (first : (X.s t).start ≤ L.length+2*a.length)
      (last : (X.s t).stop < L.length+4*a.length) :
      Incoming.step A n zero t = false :=
    mix_left mix h ix frontier tg lb ha fixed sub other ex ht (by omega)
  have present {d} {I : Square.Span} (raw : Square.Rich (nextRoots T hn) X.w d I)
      (lo : (X.s i).start < I.start) (fst : I.start ≤ L.length+2*a.length)
      (stop : I.stop < L.length+4*a.length) :
      Incoming.solve A n i = false ∨ ∃ j, On N j ∧ X.s j=I ∧ p j=d := by
    by_cases hit : ∃ j, On N j ∧ X.s j=I ∧ p j=d
    · exact .inr hit
    left
    obtain ⟨t,it,ot,first,late⟩ := Index.final_before X (u:=I.start-1) head (by omega)
    have bar := LetterBlock.bar raw
    have order : (X.s t).start < I.start := by omega
    have endt := (ix.bar ot).order bar order
    apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
    · intro v lv vt
      have hv : On N v := ⟨lv,vt.trans ot.2⟩
      have := (ix.le_start hv ot).mp vt
      exact earlier hv (by omega) ((ix.le_stop hv ot vt).trans_lt (by omega))
    left
    by_cases nxt : On N (t+1)
    swap
    · exact .inl (fun e => nxt (h.isOn.mp e))
    have after : I.start < (X.s (t+1)).start := by
      have := late nxt
      by_contra! bad
      obtain ⟨eq,pq⟩ := (ix.bar nxt).inject bar (by omega)
      exact hit ⟨_,nxt,eq,pq⟩
    obtain ⟨D,c,e,R,hc,he,split,lh,le⟩ := hidden_two_tens bar raw.width
    have h₁ := ((ix.bar ot).contact bar order).2
    have h₂ := (bar.contact (ix.bar nxt) after).1
    exact (h.silent_pair ot nxt split hc he (by unfold Square.Span.contact at h₁;omega)
      (by have := raw.width; unfold Square.Span.contact Square.Span.stop at h₂;omega)).1
  by_cases no : ∃ j, i ≤ j ∧ On N j ∧ L.length < (X.s j).start ∧
      (X.s j).start ≤ L.length+a.length ∧ (X.s j).stop < L.length+3*a.length
  · obtain ⟨j,ij,hj,lo,fst,stop⟩ := no
    let J : Square.Span := ⟨(X.s j).start+a.length,(X.s j).width⟩
    have js : J.start=(X.s j).start+a.length := rfl
    have je : J.stop=(X.s j).stop+a.length := by unfold Square.Span.stop;simp [J];omega
    have rich : Square.Rich (nextRoots T hn) X.w (p j) J :=
      (Index.block_shift ex (by decide)).rich (ix.rich hj) (by omega) (by omega) (by omega) rfl
    rcases present rich (by omega) (by omega) (by omega) with done|⟨u,hu,st,per⟩
    · exact done
    rw [←st] at js je
    have lt : j < u := lt_of_not_ge (fun bad => by
      have := (ix.le_start hu hj).mp bad
      omega)
    obtain ⟨t,jt,tu,drop⟩ := Incoming.drop_between lt per
    have it := ij.trans jt
    have on : On N t := ⟨head.1.trans_le it,tu.le.trans hu.2⟩
    have endu : (X.s u).stop < L.length+4*a.length := by omega
    apply Incoming.segment_zero (h.isOn.mpr on) _ _ head.1 it
    · intro v lv vt
      have hv : On N v := ⟨lv,vt.trans on.2⟩
      have := (ix.le_start hv hu).mp (vt.trans tu.le)
      exact earlier hv (by omega) ((ix.le_stop hv hu (by omega)).trans_lt endu)
    · right
      have on' : On N (t+1) := ⟨by omega,Nat.le_trans tu hu.2⟩
      rwa [h.period _ (h.isOn.mpr on'),h.period _ (h.isOn.mpr on)]
  have start : (X.s i).start ≤ L.length := by
    by_contra! bad
    have en := ix.stop_in_power (z:=a.length) ha old sub ex head bound (by omega)
    exact no ⟨i,le_rfl,head,bad,bound,by omega⟩
  have ends {u} (on : On N u) (late : L.length < (X.s u).start) :
      Incoming.solve A n i = false ∨ L.length+6*a.length ≤ (X.s u).stop := by
    by_cases bad : L.length+6*a.length ≤ (X.s u).stop
    · exact .inr bad
    obtain ⟨J,rich,l,r,s⟩ := ix.early_raw ha old sub ex (ix.rich on) late (by omega)
    rcases present rich (by omega) (by omega) (by omega) with done|⟨j,hj,sj,pj⟩
    · exact .inl done
    rw [←sj] at l r s
    exact (no ⟨j,(ix.le_start head hj).mpr (by omega),hj,l,r,s⟩).elim
  obtain ⟨t,it,ot,front,back⟩ := Index.final_before X head start
  by_cases early : Incoming.solve A n i=false
  · exact early
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using front) (by omega)
  apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
  · intro v lv vt
    have hv : On N v := ⟨lv,vt.trans ot.2⟩
    have := (ix.le_start hv ot).mp vt
    exact earlier hv (by omega) ((ix.le_stop hv ot vt).trans_lt (by omega))
  left
  by_cases nxt : On N (t+1)
  swap
  · exact .inl (fun e => nxt (h.isOn.mp e))
  have ends (u : On N (t+1)) : L.length+6*a.length ≤ (X.s (t+1)).stop :=
    (ends u (back u)).resolve_left early
  obtain ⟨b,hb,hit,_⟩ := ha.hidden_root hn old sub
  obtain ⟨P,Q,V,e,lo,len,tail⟩ := double_cyclic pa hit
  have le := congrArg List.length e
  simp only [List.length_append,length_flatten_replicate] at le
  have size := len
  rw [List.length_append] at size
  have off : ∃ z : ℕ, (z=1 ∨ z=2) ∧ (X.s t).stop ≤ L.length+z*a.length+P.length ∧
      (On N (t+1) → L.length+z*a.length+P.length+a.length+(ten b).length ≤ (X.s (t+1)).start)  := by
    by_cases small : (X.s t).stop ≤ L.length+a.length+P.length
    · refine ⟨1,.inl rfl,by omega,?_⟩
      · intro u
        by_contra! bad
        have := ix.stop_in_power (z:=4*a.length) ha old sub ex u (by omega) (by omega)
        have := ends u
        omega
    refine ⟨2,.inr rfl,by omega,?_⟩
    · intro u
      have := ix.split_six ha.1 ex hb e len ot u front (ends u) (by omega)
      omega
  obtain ⟨z,early,before,after⟩ := off
  let H := L++(List.replicate z a).flatten++P
  have cut : L++(List.replicate 6 a).flatten =
      H++ten b++Q++ten b++(V++(List.replicate (6-(z+3)) a).flatten) := by
    conv => lhs;arg 2;rw [show 6=z+3+(6-(z+3)) by omega,flatten_replicate_add,flatten_replicate_add,e]
    simp only [H,List.append_assoc]
  have hl : H.length = L.length+z*a.length+P.length := by
    simp only [H,List.length_append,length_flatten_replicate]
  rw [cut,List.append_assoc (H++ten b++Q++ten b)] at ex
  exact (h.silent_pair ot nxt ex hb hb (by omega) (by
    have := after nxt
    simp only [List.length_append]
    omega)).1

#print axioms Records.solve_old_six
end Burnside253.Paths.Track
