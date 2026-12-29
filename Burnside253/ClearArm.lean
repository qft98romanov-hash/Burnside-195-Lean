import Burnside253.ExtraIndependent
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NextLeft
import Burnside253.WindowBridge
import Burnside253.GlueInverse

/-! Two separators in a common prefix. If neither of the two initial
markings meets their interval, the entire list to their left is off. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N M j i s t l : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p q : ℕ → ℕ} {O Y : Config m} {A B : Chain}
    {g : Cube T (withRoots T) one N p O} {f : Cube T (withRoots T) one M q Y}
    {P Q U V X a b : Wd m}

private theorem marked_at {D : Roots (Fin m × Bool)} (ix : Index D N p O)
    (on : On N i) : Marks.marked D.family O.w (O.s i).start (O.s i).stop := by
  obtain ⟨u,hit,h,_⟩ := ix.label on
  rw [h]
  exact ⟨u,hit,rfl,(Nat.add_sub_of_le (Marks.mem_iff.mp hit).run.order).symm⟩

namespace Records

theorem clear_prefix (h : Records g A) (hf : Records f B)
    (ix : Index (nextRoots T one) N p O) (iy : Index (nextRoots T one) M q Y)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (fixed : Incoming.ZeroTest B n)
    [Forward ix (P++ten a++Q++ten b).length] [Forward iy (P++ten a++Q++ten b).length]
    (ex : O.w = P++ten a++Q++ten b++U) (ey : Y.w = P++ten a++Q++ten b++V)
    (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (clear : ∀ j, On N j → (O.s j).start < (P++ten a++Q++ten b).length →
      (O.s j).stop ≤ P.length)
    (clear' : ∀ j, On M j → (Y.s j).start < (P++ten a++Q++ten b).length →
      (Y.s j).stop ≤ P.length)
    (on : On N i) (before : (O.s i).start < (P++ten a++Q++ten b).length) :
    Incoming.solve A n i = false := by
  classical
  let H := P++ten a++Q++ten b
  have sep : P.length < H.length := by
    have := ha.prim.length_pos
    simp only [H,List.length_append,ten,length_flatten_replicate]
    omega
  let ok j := On N j ∧ (O.s j).start < H.length
  let u := Nat.findGreatest ok N
  have le : i ≤ u := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=ok) bad on.2 ⟨on,before⟩
  have last : ok u := Nat.findGreatest_of_ne_zero (P:=ok) (n:=N) rfl
    (on.1.trans_le le).ne'
  have cut := clear u last.1 last.2
  have endp := cut.trans_lt sep
  have after : On N (u+1) → H.length ≤ (O.s (u+1)).start := by
    intro yes
    by_contra! bad
    exact Nat.findGreatest_is_greatest (P:=ok) (Nat.lt_succ_self u) yes.2 ⟨yes,bad⟩
  have after' : On M (u+1) → H.length ≤ (Y.s (u+1)).start := by
    intro yes
    by_contra! bad
    have stop := (clear' _ yes bad).trans_lt sep
    obtain ⟨yes',same,_⟩ := iy.prefix_site ix ey ex yes stop
    exact bad.not_ge (by rw [same];exact after yes')
  have mks (j : ℕ) (lo : 0 < j) (hi : j ≤ u) :=
    ix.prefix_sites iy ex ey last.1 endp j ⟨lo,hi.trans last.1.2⟩ hi
  have pref := h.prefix_match hf ix iy ex ey last.1 endp tg tf
  obtain ⟨same,flat,tie⟩ := h.barrier_entry hf last.1 (mks u last.1.1 le_rfl).1 ex ey
    ha hb cut after after' (fun j lo hi => (mks j lo hi).2) tg tf
  have quiet : Descending.silent A u true := by
    by_cases yes : On N (u+1)
    · exact (h.silent_pair last.1 yes ex ha hb cut (after yes)).1
    exact .inl fun z => yes (h.isOn.mp z)
  apply Incoming.segment_zero pref.lastA _ (.inl quiet) on.1 le
  intro j lo hi
  exact (pref.flat_step h.force_valid hf.force_valid (by rw [same]) (pref.paid_flat same flat) flat
    (fun a b c _ _ _ => tie a b c) lo hi).trans (fixed _ (pref.liveB lo hi))

end Records


private theorem split_at_ten {y : Line (Fin m × Bool)}
    (hy : (nextRoots T one).family.current y) (rd : Reads X y s (s+10*y.p)) :
    ∃ a, Selection.Root T k a ∧ a.length = y.p ∧
      X.take (s+10*y.p) = X.take s ++ ten a := by
  obtain ⟨a,h,r,rfl⟩ := hy
  change Selection.Root T k a at h
  change Reads X _ s (s+10*a.length) at rd
  let R := Transport.part X s (s+10*a.length)
  have size : R.length = 10*a.length := by
    unfold R
    rw [Transport.size rd.bound,Nat.add_sub_cancel_left]
  have fr : FracPower a R := by
    apply fracPower_of_letters h.prim.length_pos (ρ:=r+s)
    intro i hi
    rw [size] at hi
    unfold R
    rw [Transport.part,Nat.add_sub_cancel_left,List.getElem?_take_of_lt hi,List.getElem?_drop,
      rd.at_pos _ (by omega) (by omega),lineOf_pw,Nat.add_assoc]
  obtain ⟨j,e⟩ := Sec72.eq_rotate_pow_of_frac fr size
  refine ⟨_,h.rotate one le_rfl j,List.length_rotate a j,?_⟩
  change X.take (s+10*a.length) = X.take s ++ (List.replicate 10 (a.rotate j)).flatten
  rw [← e,Transport.take_eq X (Nat.le_add_right s (10*a.length)) le_rfl,
    Nat.add_sub_cancel_left]
  change X.take s ++ R.take (10*a.length) = X.take s ++ R
  rw [← size,List.take_length]


def eitherMark {α : Type} (D : Roots α) (O X : List α) (a b : ℕ) : Prop :=
  Marks.marked D.family O a b ∨ Marks.marked D.family X a b

theorem Records.active_copy [st : Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (hf : Records f B) (iy : Index (nextRoots T one) M q Y)
    (tf : ∀ j, live B j → (entry B j).tie = f.priority listCode j)
    (w : Y.w = O.w) (on : i ∈ active N (Incoming.solve A n)) :
    ∃ j, j ∈ active M (Incoming.solve B n) ∧ O.s i = Y.s j ∧ p i = q j := by
  have c : Contact g f zero := ⟨by rw [g.start];exact w.symm⟩
  have ga := h.force_valid
  have gb := hf.force_valid
  have pin := c.pin_left208 h ga iy st.mix (by have := st.lb;omega)
  have pin' := c.edge_right208 st.mix ix hf st.lb
  have same := c.edge_sync h hf pin pin' listCode_injective st.ho st.hs st.hk tg tf
  obtain ⟨hi,bit⟩ := mem_active.mp on
  by_cases hmatch : ∃ j, MatchSites N M (g.v zero) Y i j
  · obtain ⟨j,hit⟩ := hmatch
    have eq := same.solve_eq (ga.relabel zero) gb hit
    rw [ga.relabel_solve zero (h.isOn.mpr hit.1)] at eq
    refine ⟨j,mem_active.mpr ⟨hit.2.1,eq.symm.trans bit⟩,?_⟩
    have e := hit.span_period (g.valid _).toOrdered f.pin_start c.word
    rwa [g.start] at e
  push Not at hmatch
  have e := (pin i (((Incoming.relabel_mirror A zero).places i).mpr (h.isOn.mpr hi)) hmatch).1
  rw [ga.relabel_solve zero (h.isOn.mpr hi)] at e
  exact Bool.noConfusion (bit.symm.trans e)

theorem Records.clear_left [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (fixed : X ∈ Decided.fixedWords T) (pre : U <+: X) (src : U <+: O.w)
    (on : i ∈ active N (Incoming.solve A n)) (early : (O.s i).start ≤ l) :
    PairClear (nextRoots T one) O.w l U.length (eitherMark (nextRoots T one) O.w X) := by
  have band := (Computed.make g ix h tg).input (by have := Stable.lb (T:=T);omega)
  obtain ⟨N',p',O',A',g',ix',word,h',tg',front⟩ := flex_front (hn:=one) (by have := Stable.lb (T:=T);omega) band
  obtain ⟨i',on',span,per⟩ := h.active_copy ix tg h' ix' tg' word on
  obtain ⟨M,q,Y,B,f,iy,word',hf,tf,forward,test⟩ := front_fixed one fixed
  rw [←word'] at pre ⊢
  rw [←word] at src ⊢
  rw [span] at early
  intro y z a b cy cz lo mid hi r₁ r₂
  obtain ⟨v,hv,pv,e₁⟩ := split_at_ten cy r₁
  obtain ⟨w,hw,pw,e₂⟩ := split_at_ten cz r₂
  let P := O'.w.take a
  let Q := (Transport.part O'.w (a+10*y.p) b).take (b-(a+10*y.p))
  let H := P++ten v++Q++ten w
  have text : O'.w.take (b+10*z.p) = H := by
    rw [e₂,Transport.take_eq O'.w mid le_rfl,e₁]
  have st : P.length = a := by
    have := r₂.bound
    rw [show P = O'.w.take a from rfl,List.length_take,Nat.min_eq_left (by omega)]
  have en : H.length = b+10*z.p := by
    rw [← text,List.length_take,Nat.min_eq_left r₂.bound]
  have inside : H <+: U := by
    apply List.prefix_iff_eq_take.mpr
    rw [List.prefix_iff_eq_take.mp src,en,List.take_take,Nat.min_eq_left hi,text]
  obtain ⟨R,ex⟩ := inside.trans src
  obtain ⟨S,ey⟩ := inside.trans pre
  obtain ⟨here,bit⟩ := mem_active.mp on'
  by_contra miss
  have off : Incoming.solve A' n i' = false := by
    haveI := front H.length
    haveI := forward H.length
    apply h'.clear_prefix hf ix' iy tg' tf test (P:=P) (Q:=Q) ex.symm ey.symm hv hw _ _ here
    · exact lt_of_le_of_lt early (show l < H.length by have := z.pos;omega)
    · intro j hj lt
      by_contra! bad
      exact miss ⟨_,_,.inl (marked_at ix' hj),lt.trans_eq en,st ▸ bad⟩
    · intro j hj lt
      by_contra! bad
      exact miss ⟨_,_,.inr (marked_at iy hj),lt.trans_eq en,st ▸ bad⟩
  exact Bool.noConfusion (off.symm.trans bit)

end Burnside253.Paths.Track

