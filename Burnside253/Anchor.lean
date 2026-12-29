-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SpanRun
import Burnside253.First.Vertices

/-! A fixed block in the inverse image. Its initial vertex is determined
by the old prefix and the phase alone. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {a L U R S X G Y : Wd m}

def ten (a : Wd m) := (List.replicate 10 a).flatten

theorem ten_size (a : Wd m) : (ten (invRev a)).length = 10*a.length := by
  rw [ten,length_flatten_replicate,FreeGroup.invRev_length]

theorem Ready.anchor (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y) :
    ∃ P Q, X++G++Y = P++ten (invRev a)++Q ∧ X.length ≤ P.length ∧
      P.length+10*a.length ≤ X.length+G.length ∧
      T.can k P = T.can k (L++ten (invRev a)) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,lf,lh,lv,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 20*a.length ≤ d₂.length+V.length := by
    have := h.room
    have := h.root.prim.length_pos
    omega
  have long : 20 ≤ n := by
    by_contra! hn
    have := Nat.mul_le_mul_right a.length (show n ≤ 19 by omega)
    have := h.root.prim.length_pos
    omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := ten (invRev a)
  have lb : b.length = 10*a.length := ten_size a
  have twice : b++b <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++b = (List.replicate (10+10) (invRev a)).flatten by rw [flatten_replicate_add];rfl]
    exact S41.pow_prefix_pow _ long
  have pre : b++b <+: d₂++V :=
    List.prefix_of_prefix_length_le twice base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ b).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++b++E = V := by
    have aux : d₂++(C++b++E) = d₂++V := calc
      _ = (d₂++C)++b++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lengths := congrArg List.length hv
  have lens := congrArg List.length hp
  simp only [List.length_append,lb] at lengths lens
  refine ⟨L'++d₃++C,E++H++Y,?_,?_,?_,?_⟩
  · change _ = _ ++ b ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · change _ = T.can k (L++b)
    rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
    apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
    have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
    simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
end Burnside253.Paths
