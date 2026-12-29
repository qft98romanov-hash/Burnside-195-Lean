-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearKeepBase
import Burnside253.ViewRight

/-! A guard is a ten-period portion of the output. It has no maximality
requirement. One letter at its far end survives cancellation of a turn. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Bar Span)
variable {m n k d a t c : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {A B P Q b : Wd m} {F : Roots (Fin m × Bool)} {I J : Span}

def ClearGate (F : Roots (Fin m × Bool)) (W : Wd m) (a t : ℕ) : Prop :=
  ∃ x, F.family.current x ∧ t = a+10*x.p ∧ Reads W x a t

namespace ClearGate
theorem bounds (h : ClearGate F B a t) : a < t ∧ t ≤ B.length := by
  obtain ⟨x,_,_,h⟩ := h
  have := x.pos
  exact ⟨by omega,h.bound⟩

theorem part (h : Bar F B d I) (left : I.start ≤ a) (right : a+10*d ≤ I.stop) :
    ClearGate F B a (a+10*d) := by
  obtain ⟨_,x,cx,rfl,run⟩ := h
  exact ⟨x,cx,rfl,run.restrict left (by omega) right⟩

theorem copy (h : ClearGate F B a t) (keep : SamePrefix B A c)
    (le : t ≤ c) (bound : c ≤ A.length) : ClearGate F A a t := by
  obtain ⟨x,cx,e,rd⟩ := h
  exact ⟨x,cx,e,rd.copy keep le bound⟩

theorem ten_block (hb : Selection.Root T k b) (eq : B = P++ten b++Q) :
    ClearGate (nextRoots T hn) B P.length (P++ten b).length := by
  obtain ⟨u,h⟩ := (frac_iff hb.prim P (ten b) Q).mp ⟨10,List.infix_refl _⟩
  rw [←eq] at h
  rw [List.length_append]
  exact ⟨_,⟨b,hb,u,rfl⟩,by rw [ten,length_flatten_replicate];rfl,h⟩

theorem mirror (h : ClearGate (nextRoots T hn) B a t) :
    ClearGate (nextRoots T hn) (invRev B) (B.length-t) (B.length-a) := by
  obtain ⟨x,⟨b,hb,r,rfl⟩,len,rd⟩ := h
  change t = a+10*b.length at len
  have bound := rd.bound
  let L := B.take a
  let M := (B.drop a).take (t-a)
  let R := (B.drop a).drop (t-a)
  have eq : B = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have ll : L.length = a := by unfold L;rw [List.length_take];omega
  have lm : M.length = t-a := by unfold M;rw [List.length_take,List.length_drop];omega
  have lr : R.length = B.length-t := by unfold R;rw [List.length_drop,List.length_drop];omega
  have fr : FracPower b M := by
    apply (frac_iff hb.prim L M R).mpr
    rw [←eq,ll,lm,Nat.add_sub_of_le (by omega : a ≤ t)]
    exact ⟨r,rd⟩
  have ib := hb.inverse le_rfl
  obtain ⟨u,read⟩ := (frac_iff ib.prim (invRev R) (invRev M) (invRev L)).mp
    (fracPower_invRev fr)
  have rev : invRev B = invRev R++invRev M++invRev L := by
    rw [eq,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  rw [←rev,FreeGroup.invRev_length,FreeGroup.invRev_length,lr,lm,
    show B.length-t+(t-a)=B.length-a by omega] at read
  refine ⟨_,⟨_,ib,u,rfl⟩,?_,read⟩
  change B.length-a = B.length-t+10*(invRev b).length
  rw [FreeGroup.invRev_length];omega
end ClearGate

theorem Square.Side.clear_gate (ed : Square.Side T D d A B I J)
    (sel : D.Rel = Selection.nextRel T k) (gate : ClearGate (nextRoots T hn) B a t)
    (le : t ≤ J.start) :
    SamePrefix B A (a+1) ∧ a < I.start := by
  obtain ⟨L,W,R,b,S,X,G,Y,w,f,_,rfl,rfl,st,st',_⟩ := ed
  obtain ⟨_,_,l,_,_,_,ch,_,lo,_⟩ := w.left_change_plus sel f
  obtain ⟨x,cx,sz,rd⟩ := gate
  have cut : a < l := by
    by_contra! bad
    rw [st'] at le
    have impossible := ch.newSide.bound cx rd bad (le.trans lo)
    omega
  exact ⟨fun i hi => (ch.same i (by omega)).symm,by rw [st];exact cut.trans_le ch.oldCut⟩
end Burnside253.Paths
