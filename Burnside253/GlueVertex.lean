-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TagLink
import Burnside253.TransportBar

/-! Local tables and priorities on corresponding triples of marked
sites, with a separate two-site argument for the beginning of a word. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows
open Descending (State)
open Cube (patch)
open Square (Span Bar)
variable {m n k N N' i i' j d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {D D' : RankData m} {hn : 1 ≤ n} {p p' : ℕ → ℕ} {x y : State}
  {O O' A B : Config m}
local notation "cv" => T.toTower.cls k
local notation "G" => FreeGroup (Fin m) ⧸ T.toTower.N k

private theorem shorter {W V : Wd m} {a b : ℕ}
    (same : W.take a = V.take a) (le : b ≤ a) : W.take b = V.take b := by
  simpa only [List.take_take,Nat.min_eq_left le] using congrArg (List.take b) same

/-- Equal old classes of two cuts with a shared period imply
literal equality through the end of the gate. -/
theorem Linked.prefix (h : Linked T A B i i' d 1)
    (u : A.w ∈ T.Can k) (v : B.w ∈ T.Can k)
    (ba : Bar (nextRoots T hn) A.w d (A.s i)) (bb : Bar (nextRoots T hn) B.w d (B.s i')) :
    ∃ a, (A.s i).start ≤ a ∧ a+d ≤ (A.s i).stop ∧
      (B.s i').start ≤ a ∧ a+d ≤ (B.s i').stop ∧
      A.w.take (a+d) = B.w.take (a+d) := by
  obtain ⟨C,P,Q,rt,len,pu,pv,e,lo,hi,lo',hi'⟩ := h
  rw [one_mul] at e
  obtain rfl := Bridge.one_prefix u v ba bb rt len pu pv lo hi lo' hi' e.symm
  obtain ⟨X,ex⟩ := pu
  obtain ⟨Y,ey⟩ := pv
  refine ⟨_,lo,hi,lo',hi',?_⟩
  rw [ex,ey,← len,← List.length_append,List.take_left,List.take_left]

/-- There is no preceding site at the beginning of the word.
The first gate determines a common point in the two bars, and the
second determines a literal prefix containing both entire bars. -/
theorem Bridge.first_pair (u : Ordered (nextRoots T hn) N p A) (v : Ordered (nextRoots T hn) N' p' B)
    (can : A.w ∈ T.Can k) (can' : B.w ∈ T.Can k)
    (li : On N 1) (ri : On N 2) (li' : On N' 1) (ri' : On N' 2)
    (l : p 1 = p' 1) (r : p 2 = p' 2)
    (fc : Linked T A B 1 1 (p 1) 1) (nc : Linked T A B 2 2 (p 2) 1) :
    A.s 1 = B.s 1 ∧ A.pre 1 = B.pre 1 := by
  obtain ⟨C,P,P',ga,len,pu,pv,e,la,ra,lb,rb⟩ := fc
  obtain ⟨D,Q,Q',gb,len',qu,qv,h,lq,rq,lq',rq'⟩ := nc
  have u1 := u.bar _ li
  have v1 := v.bar _ li'
  have v2 := v.bar _ ri'
  rw [← l] at v1
  rw [← r] at v2
  have same : P=P' := Bridge.one_prefix can can' u1 v1 ga len pu pv la ra lb rb
    (by rw [e,one_mul])
  subst P'
  have tail := (Bridge.one_align can can' ga gb pu pv qu qv e h u1 v1 (u.bar _ ri) v2
    (u.lt _ _ li ri (by decide)) (v.lt _ _ li' ri' (by decide))
    la (by omega) lb (by omega) lq (by omega) lq' (by omega) (by omega) (by omega)).1
  have cp := Bridge.anchor pu pv (show p 1 ≤ C.length by omega)
  have eq : A.w.take P.length=B.w.take P.length := by
    obtain ⟨X,ex⟩ := pu
    obtain ⟨Y,ey⟩ := pv
    rw [ex,ey,List.append_assoc,List.append_assoc,List.take_left,List.take_left]
  have seen (i : ℕ) (lt : i<P.length) : A.w[i]?=B.w[i]? := by
    rw [←List.getElem?_take_of_lt (l:=A.w) lt,eq,List.getElem?_take_of_lt lt]
  have ustart := cp.start_le u1 v1 la (by omega) lb (by omega) (by
    intro i j eq _ _ lt; rw [show j=i by omega];exact seen _ lt) (by omega)
  have vstart := cp.symm.start_le v1 u1 lb (by omega) la (by omega) (by
    intro i j eq _ _ lt; rw [show j=i by omega];exact (seen _ lt).symm) (by omega)
  have same : A.s 1 = B.s 1 := by
    unfold Span.stop at ra rb tail
    exact Span.eq (by omega) (by omega)
  refine ⟨same,?_⟩
  rw [Config.pre,Config.pre,← same]
  exact shorter eq la

namespace Cube
variable (g : Cube T D hn N p O) (f : Cube T D' hn N' p' O')

theorem first_pair (l : On N 1) (r : On N 2) (l' : On N' 1) (r' : On N' 2)
    (hl : O.phase p 1 = O'.phase p' 1) (hr : O.phase p 2 = O'.phase p' 2)
    (el : cv (O'.pre 1) = cv (O.pre 1)) (er : cv (O'.pre 2) = cv (O.pre 2))
    (bl : x 1 = y 1) (br : x 2 = y 2) :
    (g.v x).s 1 = (f.v y).s 1 ∧ g.coord x 1 = f.coord y 1 := by
  have cl : cv (O'.pre 1) = 1 * cv (O.pre 1) := by rw [one_mul,el]
  have cr : cv (O'.pre 2) = 1 * cv (O.pre 2) := by rw [one_mul,er]
  have left := g.link f l l' hl bl cl
  have right := g.link f r r' hr br cr
  have step := g.link_step f l l' hl bl cl
  rw [step] at right
  simp only [corr_first,mul_one,inv_one] at left right
  have lp : p 1 = p' 1 := by rw [← g.phase_length l,← f.phase_length l',hl]
  have rp : p 2 = p' 2 := by rw [← g.phase_length r,← f.phase_length r',hr]
  obtain ⟨same,pre⟩ := Bridge.first_pair (g.valid x).toOrdered (f.valid y).toOrdered
    (g.valid x).can (f.valid y).can l r l' r' lp rp left right
  have eq := congrArg cv pre
  rw [g.pre_walk l,f.pre_walk l',g.corr_first,f.corr_first,← hl,el] at eq
  exact ⟨same,Priority.walk_injective T (g.phase_root l) (mul_left_cancel eq)⟩


/-- Translation of three initial prefix classes and phases transports
the full table and the priority, with no bound on the input strips. -/
theorem three_data {z : G}
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      O.phase p (i+t) = O'.phase p' (i'+t) ∧
      cv (O'.pre (i'+t)) = z*cv (O.pre (i+t))) (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch (i+1) l b r) (i+1) = f.w (patch (i'+1) l b r) (i'+1)) ∧
    g.priority code (i+1) = f.priority code (i'+1) ∧
    ∀ l b r, g.mark (patch (i+1) l b r) (i+1) 87 ↔ f.mark (patch (i'+1) l b r) (i'+1) 87 := by
  refine ⟨g.three_table f data,?_⟩
  obtain ⟨l,l',hl,el⟩ := data 0 (by decide)
  obtain ⟨r,r',hr,er⟩ := data 1 (by decide)
  have same (b : Bool) : g.leftAt (i+1) b = f.leftAt (i'+1) b := by
    funext t
    apply g.consecutive f l r l' r' hl hr _ _ el er
    · simp [patch]
    · simp [patch]
  have per : p (i+1) = p' (i'+1) := by
    rw [← g.phase_length r,← f.phase_length r',hr]
  refine ⟨?_,g.mark_equal f r r' hr same (g.three_table f data)⟩
  funext L R
  unfold priority center
  rw [per,hr,same false,same true]

/-- A common sequence of old prefix classes and phases suffices.
At the first site the multiplier of these classes must be the identity. -/
theorem prefix_vertices (hi : On N i)
    (data : ∀ j, 0 < j → j ≤ i+1 → On N j ∧ On N' j ∧
      O.phase p j = O'.phase p' j ∧ cv (O'.pre j) = cv (O.pre j)) (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch i l b r) i = f.w (patch i l b r) i) ∧
    g.priority code i = f.priority code i ∧
    ∀ l b r, g.mark (patch i l b r) i 87 ↔ f.mark (patch i l b r) i 87 := by
  have pos := hi.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  by_cases eq : i = 0
  · subst i
    obtain ⟨l,l',hl,el⟩ := data 1 (by decide) (by decide)
    obtain ⟨r,r',hr,er⟩ := data 2 (by decide) (by decide)
    have both (x : State) := g.first_pair f (x:=x) (y:=x) l r l' r' hl hr el er rfl rfl
    have same (b : Bool) : g.leftAt 1 b = f.leftAt 1 b :=
      funext fun u => (both (patch 1 u b false)).2
    have per : p 1 = p' 1 := by rw [← g.phase_length l,← f.phase_length l',hl]
    have wd : ∀ a b c, g.w (patch 1 a b c) 1 = f.w (patch 1 a b c) 1 :=
      fun a b c => congrArg Span.width (both (patch 1 a b c)).1
    refine ⟨wd,?_,g.mark_equal f l l' hl same wd⟩
    funext L R
    change g.priority code 1 L R = f.priority code 1 L R
    unfold priority center
    rw [per,hl,same false,same true]
  apply g.three_data f (z:=1) _ code
  intro t ht
  rw [one_mul]
  exact data _ (by omega) (by omega)

theorem prefix_data (hi : On N i) (hnx : On N (i+1)) (hnx' : On N' (i+1))
    (same : O.w.take (O.s (i+1)).stop = O'.w.take (O.s (i+1)).stop)
    (marks : ∀ j, 0 < j → j ≤ i+1 → O.s j = O'.s j ∧ p j = p' j)
    (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch i l b r) i = f.w (patch i l b r) i) ∧
    g.priority code i = f.priority code i ∧
    ∀ l b r, g.mark (patch i l b r) i 87 ↔ f.mark (patch i l b r) i 87 := by
  apply g.prefix_vertices f hi _ code
  intro j pos le
  obtain ⟨span,per⟩ := marks j pos le
  have on : On N j := ⟨pos,le.trans hnx.2⟩
  have on' : On N' j := ⟨pos,le.trans hnx'.2⟩
  have ord := (g.valid zero).toOrdered
  rw [g.start] at ord
  have stop : (O.s j).stop ≤ (O.s (i+1)).stop := by
    rcases lt_or_eq_of_le le with lt|rfl
    · exact ((ord.bar _ on).order (ord.bar _ hnx) (ord.lt _ _ on hnx lt)).le
    · exact le_rfl
  have long := (ord.bar j on).1
  unfold Span.stop at stop
  refine ⟨on,on',?_,?_⟩
  · rw [Config.phase,Config.phase,← span,← per,List.take_drop,List.take_drop,
      shorter same (by omega : (O.s j).start+p j ≤ (O.s (i+1)).start+(O.s (i+1)).width)]
  · rw [Config.pre,Config.pre,← span,
      shorter same (by omega : (O.s j).start ≤ (O.s (i+1)).start+(O.s (i+1)).width)]


/-- Positions of the two copies are measured from the beginning of
the common text. Only the first period of each site needs to fit in it. -/
theorem block_data {L L' U U' W : Wd m}
    (e : O.w = L++W++U) (e' : O'.w = L'++W++U')
    (data : ∀ t : ℕ, t ≤ 2 → On N (i+t) ∧ On N' (i'+t) ∧
      p (i+t) = p' (i'+t) ∧ ∃ s, (O.s (i+t)).start = L.length+s ∧
        (O'.s (i'+t)).start = L'.length+s ∧ s+p (i+t) ≤ W.length)
    (code : Wd m → ℕ) :
    (∀ l b r, g.w (patch (i+1) l b r) (i+1) = f.w (patch (i'+1) l b r) (i'+1)) ∧
    g.priority code (i+1) = f.priority code (i'+1) ∧
    ∀ l b r, g.mark (patch (i+1) l b r) (i+1) 87 ↔ f.mark (patch (i'+1) l b r) (i'+1) 87 := by
  apply g.three_data f (z:=cv L'*(cv L)⁻¹) _ code
  intro t ht
  obtain ⟨h,h',per,s,left,right,room⟩ := data t ht
  refine ⟨h,h',?_,?_⟩
  · rw [Config.phase,Config.phase,e,e',left,right,← per,List.append_assoc,
      List.append_assoc,List.drop_length_add_append,List.drop_length_add_append,
      List.take_drop,List.take_drop,List.take_append_of_le_length room,
      List.take_append_of_le_length room]
  · have le : s ≤ W.length := by omega
    rw [Config.pre,Config.pre,e,e',left,right,List.append_assoc,List.append_assoc,
      List.take_length_add_append,List.take_length_add_append,
      List.take_append_of_le_length le,List.take_append_of_le_length le,
      Tower.cls_append,Tower.cls_append]
    group

end Cube

namespace Records
open Descending (Chain entry live)
variable {g : Cube T D hn N p O} {f : Cube T D' hn N' p' O'}
    {R S : Chain} {code : Wd m → ℕ}

theorem entry_of_data (h : Records g R) (hf : Records f S)
    (hi : On N i) (hi' : On N' i') (per : p i = p' i')
    (data : (∀ l b r, g.w (patch i l b r) i = f.w (patch i' l b r) i') ∧
      g.priority code i = f.priority code i' ∧
      ∀ l b r, g.mark (patch i l b r) i 87 ↔ f.mark (patch i' l b r) i' 87)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i' := by
  have a := h.isOn.mpr hi
  have b := hf.isOn.mpr hi'
  have e₁ := (h.period _ a).trans (per.trans (hf.period _ b).symm)
  have e₂ : (entry R i).F = (entry S i').F := by
    funext l s r
    rw [h.reading _ a,hf.reading _ b,data.1]
  have e₃ := (tg _ a).trans (data.2.1.trans (tf _ b).symm)
  have e₄ : (entry R i).tag = (entry S i').tag := by
    funext l s r
    apply Bool.eq_iff_iff.mpr
    rw [h.tags _ a,hf.tags _ b]
    exact data.2.2 l s r
  have e₅ := (h.boost _ a).trans (hf.boost _ b).symm
  cases left : entry R i
  cases right : entry S i'
  simp only [left,right] at e₁ e₂ e₃ e₄ e₅
  congr

theorem prefix_entry (h : Records g R) (hf : Records f S)
    (hi : On N i) (hnx : On N (i+1)) (hnx' : On N' (i+1))
    (same : O.w.take (O.s (i+1)).stop = O'.w.take (O.s (i+1)).stop)
    (marks : ∀ j, 0 < j → j ≤ i+1 → O.s j = O'.s j ∧ p j = p' j)
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j)
    (tf : ∀ j, live S j → (entry S j).tie = f.priority code j) :
    entry R i = entry S i :=
  h.entry_of_data hf hi ⟨hi.1,(Nat.le_succ i).trans hnx'.2⟩
    (marks i hi.1 (Nat.le_succ i)).2 (g.prefix_data f hi hnx hnx' same marks code) tg tf


/-- Three consecutive sites translated by one copy of a repeated
word determine identical entries, including the tie on all sets.
The two spans need not have equal widths as a hypothesis. -/
theorem three_entry {L a U : Wd m} {j r q : ℕ} (h : Records g R)
    (e : O.w = L++(List.replicate q a).flatten++U)
    (geom : ∀ u : ℕ, u ≤ 2 → On N (j+u) ∧ On N (j+u+r) ∧
      L.length < (O.s (j+u)).start ∧ (O.s (j+u+r)).stop < L.length+q*a.length ∧
      (O.s (j+u+r)).start = (O.s (j+u)).start+a.length ∧ p (j+u) = p (j+u+r))
    (tg : ∀ j, live R j → (entry R j).tie = g.priority code j) :
    entry R (j+1) = entry R (j+1+r) := by
  obtain ⟨a₁,a₂,_,_,_,per⟩ := geom 1 (by decide)
  apply h.entry_of_data h a₁ a₂ per _ tg tg
  have result := g.three_data g (i:=j) (i':=j+r)
    (z:=cv (L++a++FreeGroup.invRev L))
  rw [show j+r+1 = j+1+r by omega] at result
  apply result _ code
  intro u hu
  obtain ⟨live₁,live₂,first,last,shift,pair⟩ := geom u hu
  rw [show j+r+u = j+u+r by omega]
  refine ⟨live₁,live₂,?_⟩
  have ord := g.valid zero
  rw [g.start] at ord
  have big := (ord.bar _ live₂).1
  unfold Span.stop at last
  let z := (O.s (j+u)).start - L.length
  exact O.vertex_period T (j:=j+u) (r:=r) (z:=z) e
    (by unfold z;omega) (by unfold z;omega) pair (by unfold z;omega)

end Records
end Burnside253.Paths.Track

