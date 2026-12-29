-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearKeep
import Burnside253.NearCount
import Burnside253.FastMix
import Burnside253.TailChartSeven
import Burnside253.ViewFinish
import Burnside253.ShiftLast
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Burnside253.Step (withRoots)
open Descending (Chain entry live)
open Decided (fixedWords)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {X : Config m} {p : ℕ → ℕ} {L U W Z a b H : Wd m} {A : Chain}
    {g : Cube T (withRoots T) hn N p X}

def QuietPowers (T : TowerFull m n 10 0 (k : ℕ∞)) (a : Wd m) (d : ℕ) : Prop :=
  ∀ ⦃b⦄, b ∈ roots (withRoots T) n → ∀ ⦃V⦄, FracPower a V → FracPower b V → V.length < d*b.length

theorem QuietPowers.rotate {d : ℕ} (h : QuietPowers T a d) (j : ℕ) : QuietPowers T (a.rotate j) d :=
  fun _ hb _ fr => h hb (S44b.frac_of_rotate j fr)

theorem QuietPowers.outside (h : QuietPowers T a 37)
    (ix : Index (nextRoots T hn) N p X) (ex : X.w=L++(List.replicate 6 a).flatten++U)
    (hi : On N i) (st : L.length ≤ (X.s i).start) (en : (X.s i).stop ≤ L.length+6*a.length) :
    False := by
  obtain ⟨u,hit,s,_⟩ := ix.label hi
  have good := Marks.mem_iff.mp hit
  have start : (X.s i).start = u.start := by rw [s];rfl
  have stop : (X.s i).stop=u.stop := by rw [s];exact Nat.add_sub_of_le good.run.order
  obtain ⟨z,hz,r,line⟩ := good.current
  let A := (List.replicate 6 a).flatten
  let V := (A.drop (u.start-L.length)).take (u.stop-u.start)
  have len : V.length = u.stop-u.start := by
    unfold V A
    rw [List.length_take,List.length_drop,length_flatten_replicate]
    omega
  have fa : FracPower a V :=
    ⟨6,(List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
  have fb : FracPower z V := by
    apply fracPower_of_letters ((nextRoots T hn).primitive _ hz).length_pos (ρ:=r+u.start)
    intro t ht
    rw [len] at ht
    have bound : u.start-L.length+t < A.length := by unfold A;rw [length_flatten_replicate];omega
    unfold V
    rw [List.getElem?_take_of_lt ht,List.getElem?_drop,←at_middle L A U bound]
    have rd := good.run
    rw [ex,line] at rd
    unfold A
    rw [show L.length+(u.start-L.length+t)=u.start+t by omega,rd.at_pos _ (by omega) (by omega),lineOf_pw]
    simp only [Nat.add_assoc]
  rw [nextRoots_eq T (withRoots T) hn rfl] at hz
  have long := good.long
  rw [line] at long
  have small := h hz fa fb
  rw [len] at small
  change u.start+47*z.length ≤ u.stop at long
  omega

theorem Records.quiet_six [Stable T] (h : Records g A)
    (mix : Splice6 T) (lb : 195 ≤ n) (ix : Index (nextRoots T hn) N p X)
    (front : ∀ d, Forward ix d)
    (ha : NewFree T a) (fixed : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (ex : X.w = L++(List.replicate 6 a).flatten++U)
    (other : joinAt a 6 L W ∈ fixedWords T)
    (head : On N i) (bound : (X.s i).start ≤ L.length+4*a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (quiet : QuietPowers T a 37) (hb : Selection.Root T k b) (phase : a=ten b++H) :
    Incoming.solve A n i = false := by
  have old := (TailChart.fixed_strip (by omega) fixed).1
  have edge {j : ℕ} (hj : On N j) (start : (X.s j).start ≤ L.length+4*a.length) :
      (X.s j).start < L.length := by
    by_contra! bad
    have en := ix.stop_in_power (z:=4*a.length) ha old sub ex hj start (by omega)
    exact quiet.outside ix ex hj bad (by omega)
  obtain ⟨t,it,ot,first,last⟩ := Index.final_before X head (edge head (by omega)).le
  have en := ix.stop_in_power (z:=0) ha old sub ex ot (by simpa using first) (by omega)
  apply Incoming.segment_zero (h.isOn.mpr ot) _ _ head.1 it
  · intro v lv vt
    have hv : On N v := ⟨lv,vt.trans ot.2⟩
    have := (ix.le_start hv ot).mp vt
    have := ix.le_stop hv ot vt
    exact mix_left mix h ix front tg lb ha fixed sub other ex hv (by omega)
  left
  by_cases nxt : On N (t+1)
  swap
  · exact .inl (fun e => nxt (h.isOn.mp e))
  have far : L.length+4*a.length < (X.s (t+1)).start := by
    by_contra! bad
    have := edge nxt bad
    have := last nxt
    omega
  let P := L++a++a
  have split : X.w = P++ten b++H++ten b++(H++a++a++U) := by
    simp only [ex,P,phase,List.replicate_succ,List.flatten_cons,List.replicate_zero,
      List.flatten_nil,List.append_nil,List.append_assoc]
  have size := congrArg List.length phase
  rw [List.length_append] at size
  exact (h.silent_pair ot nxt split hb hb (by unfold P;rw [List.length_append,List.length_append];omega)
    (by simp only [P,List.length_append];omega)).1

#print axioms Records.quiet_six
end Burnside253.Paths.Track
