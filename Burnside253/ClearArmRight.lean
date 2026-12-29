import Burnside253.NextReflect
-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearArmThree
import Burnside253.NextReflect

/-! The right-hand clear arm, using the reflected bit solution of the
original full chart. No matching assumption at the other end is used. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Square (Span Bar)
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k N j i s l r c w a d B e f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {p : ℕ → ℕ} {O Y : Config m} {A : Chain}
    {g : Cube T (withRoots T) one N p O}
    {F G U W X Z : Wd m}

theorem Hub.Stream53.rev_arm (st : Stream53 T one W) : Stream53 T one (invRev W) := by
  refine ⟨?_,?_⟩
  swap
  · intro Y A B e q mq lo hi
    have eq' : invRev Y = invRev B ++ ten W ++ invRev A := by
      simp only [e,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc,FreeGroup.invRev_invRev]
    have len : Y.length = A.length+10*W.length+B.length := by
      rw [e,List.length_append,List.length_append,ten,length_flatten_replicate,FreeGroup.invRev_length]
    obtain ⟨v,mv,l1,l2,_⟩ := Marks.exists_mirror (nextRoots_ctx T (withRoots T) one rfl) (Marks.next_closed T one) mq
    rw [FreeGroup.invRev_length] at hi
    exact st.2 eq' v mv (by rw [FreeGroup.invRev_length];omega) (by rw [FreeGroup.invRev_length];omega)
  intro b root P pw pa
  have sel : Selection.Root T k b := root
  have rev := fracPower_invRev pw
  rw [FreeGroup.invRev_invRev] at rev
  have short := st.1 (sel.inverse le_rfl) rev (fracPower_invRev pa)
  rwa [FreeGroup.invRev_length,FreeGroup.invRev_length] at short

namespace Track

theorem ClearCopy.reverse_at {S : Finset ℕ} (cp : ClearCopy O Y S j c w s)
    (t : ℕ) (ht : t < w) :
    (invRev Y.w)[Y.w.length-(c+w)+t]? = (invRev O.w)[O.w.length-(s+w)+t]? := by
  have bound := cp.bound
  have old := cp.oldBound
  have e := cp.at_pos (w-1-t) (by omega)
  unfold invRev
  rw [List.getElem?_reverse (by rw [List.length_map];omega),
    List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.getElem?_map,
    List.length_map,List.length_map,
    show Y.w.length-1-(Y.w.length-(c+w)+t)=c+(w-1-t) by omega,
    show O.w.length-1-(O.w.length-(s+w)+t)=s+(w-1-t) by omega,e]

theorem Records.reverse_active (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (on : i ∈ active N (Incoming.solve A n)) :
    ∃ (q : ℕ → ℕ) (H : Config m) (C : Chain) (f : Cube T (withRoots T) one N q H),
      Index (nextRoots T one) N q H ∧ Records f C ∧
      (∀ j, live C j → (entry C j).tie = f.priority listCode j) ∧
      Reflected N p q O H ∧ N+1-i ∈ active N (Incoming.solve C n) := by
  obtain ⟨q,H,C,f,base,iy,hf,tf⟩ := g.reversed_chart ix lb
  obtain ⟨hi,bit⟩ := mem_active.mp on
  have bits := h.reflect_solve hf (fun _ hj => g.reflected_at f base hj) tg tf
  exact ⟨q,H,C,f,iy,hf,tf,base,mem_active.mpr ⟨hi.reverse,(bits i hi).trans bit⟩⟩


theorem Records.clear_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : U <:+ X) (src : U <:+ O.w)
    (on : i ∈ active N (Incoming.solve A n)) (late : O.w.length-(O.s i).stop ≤ l) :
    PairClear (nextRoots T one) (invRev O.w) l U.length
      (eitherMark (nextRoots T one) (invRev O.w) (invRev X)) := by
  obtain ⟨q,H,C,f',iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have cl := hf.clear_left (l:=l) iy tf (fixed_rev146 lb fixed) (prefix_invRev_of_suffix suf)
    (by rw [base.word];exact prefix_invRev_of_suffix src) on'
    (by rw [base.start (mem_active.mp on).1];exact late)
  rwa [base.word,FreeGroup.invRev_length] at cl


theorem Records.three_right [Burnside253.Paths.Hub.Stable T] (h : Records g A) (ix : Index (nextRoots T one) N p O)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (lb : 144 ≤ n) (fixed : X ∈ Decided.fixedWords T) (suf : U <:+ X) (src : U <:+ O.w)
    (stream : Stream53 T one W) (eq : Y.w = F++ten W++G)
    (cp : ClearCopy O Y (active N (Incoming.solve A n)) j c w s)
    (on : i ∈ active N (Incoming.solve A n)) (after : j < i)
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (middle : Bar (nextRoots T one) Y.w d ⟨a+W.length,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨a+2*W.length,B⟩)
    (lo : F.length < a) (hi : a+2*W.length+B < F.length+10*W.length)
    (left : e ≤ 21*d) (rightSize : f ≤ 21*d)
    (front : NoSpill (nextRoots T one) Y.w a B e)
    (back : NoSpill (nextRoots T one) (invRev Y.w) (Y.w.length-(a+2*W.length+B)) B f)
    (big : 22*d < B) (gap : B < W.length+d) (wide : 2*W.length+B-(e+f) ≤ w)
    (edge : c+w = a+2*W.length+B-f) :
    s+w < (O.w.length-U.length)+(2*W.length+B-(e+f)) := by
  obtain ⟨q,H,C,f',iy,hf,tf,base,on'⟩ := h.reverse_active ix tg lb on
  have old := cp.oldBound
  have right := cp.right _ on after
  have late : (H.s (N+1-i)).start ≤ O.w.length-(s+w) := by
    rw [base.start (mem_active.mp on).1]
    unfold Span.stop
    omega
  have eq' : invRev Y.w = invRev G ++ ten (invRev W) ++ invRev F := by
    simp only [eq,FreeGroup.invRev_append,ten,S41.invRev_pow,List.append_assoc]
  have len : Y.w.length = F.length+10*W.length+G.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  let a' := Y.w.length-(a+2*W.length+B)
  have mid : Bar (nextRoots T one) (invRev Y.w) d ⟨a'+(invRev W).length,B⟩ := by
    rw [FreeGroup.invRev_length,show a'+W.length=Y.w.length-(a+W.length+B) by unfold a';omega]
    exact middle.mirror (D:=withRoots T) rfl
  have en : Bar (nextRoots T one) (invRev Y.w) d ⟨a'+2*(invRev W).length,B⟩ := by
    rw [FreeGroup.invRev_length,show a'+2*W.length=Y.w.length-(a+B) by unfold a';omega]
    exact first.mirror (D:=withRoots T) rfl
  have st : Bar (nextRoots T one) (invRev Y.w) d ⟨a',B⟩ :=
    last.mirror (D:=withRoots T) rfl
  have same (t : ℕ) (ht : t < 2*(invRev W).length+B-(e+f)) :
      (invRev Y.w)[a'+f+t]? = H.w[O.w.length-(s+w)+t]? := by
    rw [FreeGroup.invRev_length] at ht
    rw [base.word,show a'+f=Y.w.length-(c+w) by unfold a';omega]
    exact cp.reverse_at t (by omega)
  have result := hf.three_bound iy tf (fixed_rev146 lb fixed) (prefix_invRev_of_suffix suf)
    (by rw [base.word];exact prefix_invRev_of_suffix src) stream.rev_arm eq' on' late st mid en
    (by rw [FreeGroup.invRev_length];unfold a';omega)
    (by rw [FreeGroup.invRev_length,FreeGroup.invRev_length];unfold a';omega)
    rightSize left back (by
      rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length,FreeGroup.invRev_length,
        show Y.w.length-(a'+2*W.length+B)=a by unfold a';omega]
      exact front)
    big (by rwa [FreeGroup.invRev_length]) (fun t ht => same t (by omega))
  rw [FreeGroup.invRev_length,FreeGroup.invRev_length] at result
  omega

end Track
end Burnside253.Paths

