-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TransportChange

namespace Burnside253.Paths.Track.Cube
open BurnsideOdd BurnsideOdd.Ind Geometry Windows LocalGeometry
open Descending (State Chain swap live)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {O Y : Config m} {p p' : ℕ → ℕ} {hn : 1 ≤ n} {x : State}
    (g : Cube T D hn N p O) (f : Cube T D hn N p' Y)

theorem leftAt_zero (hi : On N i) : g.leftAt i false false = 0 := by
  obtain ⟨L,U,R,a,S,X,G,Z,h,_,per,old,_,st,_,wd,_⟩ := (g.next (x:=zero) hi rfl).side
  have size := ((g.valid zero).before_seed hi (by rw [active_zero];simp)).1
  obtain ⟨e,b⟩ := Config.at_ready h old st per
  rw [g.start] at e b
  rw [wd,per] at size
  have pos := h.root.prim.length_pos
  have long : 21 ≤ n := by
    by_contra! bad
    have len := congrArg List.length h.eq
    rw [List.length_append,length_flatten_replicate] at len
    have := Nat.mul_le_mul_right a.length (show n ≤ 20 by omega)
    omega
  let P := (List.replicate 21 a).flatten
  have len : P.length = 21*a.length := length_flatten_replicate ..
  have pre : P <+: U := List.prefix_of_prefix_length_le (S41.pow_prefix_pow _ long)
    ⟨S,h.eq⟩ (by omega)
  have cut : L++P <+: (g.v zero).w := by
    obtain ⟨V,hv⟩ := pre
    rw [old,← hv]
    exact ⟨V++R,by simp only [List.append_assoc]⟩
  have eq : fromIndex zero i = zero := by ext j;simp [fromIndex,zero]
  have d := g.depth_eq hi cut (by
    rw [corr,eq,mul_inv_cancel,one_mul,e,b,Tower.cls_append];rfl)
  rw [leftAt,base_patch,coord,d,st,List.length_append,len,per]
  simp [zero]

/-- Only one displacement remains at every interior site. -/
theorem change_of_turn {S : Chain} (hf : Records f S)
    (base : g.v x = Y) (hi : live S i) (pos : 1 < i)
    (turn : f.leftAt i true false =
      g.leftAt i true (x (i-1)) - g.leftAt i false (x (i-1))) :
    g.changeAt f i (x i) (Descending.Mirror.mask S x i false) (g.coord x i) := by
  have on := hf.isOn.mp hi
  apply g.change_of_two f hf base hi
  intro b
  rw [g.actual_left on pos,show swap (x (i-1)) false = x (i-1) by cases x (i-1) <;> rfl]
  cases b <;> cases x i <;> simp [axis,swap,turn,f.leftAt_zero on]

end Burnside253.Paths.Track.Cube

