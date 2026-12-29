-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SoftRawShield
import Burnside253.SideSoftSeam
import Burnside253.SideGridReadersAll

/-! A visible inherited arm followed by a complete mark. The source
coordinates are s through s+(d-c). If the far endpoint is not protected,
three complete marks in the visible middle suffice. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)

variable {m n k i j c d s : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {O Y : Config m}
    {X Z W F G P Q U M V a x y E L R b D J K : Wd m}

def OneWindow (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (U M V : Wd m) : Prop :=
  ∃ (O Y : Config m) (c s d : ℕ) (F W G a P Q : Wd m) (i : ℕ)
    (mark : CyclicMark T one W a P Q i),
      GridSlice O.w Y.w c s d ∧ O.w=U++M++V ∧ Y.w=F++ten W++G ∧
      Primitive W ∧ Stream12 T one W ∧ F.length ≤ c ∧ d ≤ F.length+10*W.length ∧
      s ≤ U.length ∧ s+(d-c) ≤ U.length+M.length ∧
      1 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d ∧
      (Far T one O.w (s+(d-c)) ∨ 3 ≤ (mark.sheet F.length).whole (c+(U.length-s)) d)

theorem OneWindow.nonfree (h : OneWindow T one U M V) :
    ¬ Sec72.Free (nextRoots T one).set 10 M := by
  obtain ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,sl,word,eq,_,_,_,_,start,stop,num,_⟩ := h
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  change 1 ≤ H.whole z d at num
  unfold Grid.whole at num
  obtain ⟨ok,early,late⟩ := (H.contains_iff (a:=z) (b:=d) (i:=H.starts z)).mpr ⟨le_rfl,by omega⟩
  intro free
  have endp := sl.free_piece mark eq word free ok ((Nat.le_add_right _ _).trans early) late
    (show U.length ≤ s+(H.lo (H.starts z)-c) by unfold z at early ⊢; omega)
  change U.length+M.length < s+(H.hi (H.starts z)-c) at endp
  omega

/-- If the periodic middle has not ended at the far endpoint then
three marks rule out the unguarded case. The first mark leaves the
near free side, the other two would lie on the same periodic line. -/
theorem OneWindow.periodic (h : OneWindow T one U M V)
    (mid : M = D++J++K) (free : Sec72.Free (nextRoots T one).set 10 D)
    (root : Selection.Root T k b) (fr : FracPower b J) :
    J.length < 33*b.length := by
  obtain ⟨O,Y,c,s,d,F,W,G,a,P,Q,i,mark,sl,word,eq,hw,st,lo,hi,start,_,num,edge⟩ := h
  let H := mark.sheet F.length
  let z := c+(U.length-s)
  let t := H.starts z
  change 1 ≤ H.whole z d at num
  have many : t < H.ends d := by unfold t;unfold Grid.whole at num;omega
  have le : z ≤ H.lo t := ((H.contains_iff (a:=z) (b:=d) (i:=t)).mpr ⟨le_rfl,many⟩).2.1
  have cz : c ≤ z := Nat.le_add_right _ _
  have wd : O.w = U++D++(J++K++V) := by simp only [word,mid,List.append_assoc]
  have first := sl.free_piece mark eq wd free (H.ends_spec.mp many).1 (cz.trans le)
    (H.ends_spec.mp many).2 (show U.length ≤ s+(H.lo t-c) by unfold z at le;omega)
  change U.length+D.length < s+(H.hi t-c) at first
  have wj : O.w = (U++D)++J++(K++V) := by simp only [word,mid,List.append_assoc]
  obtain ⟨v,rd⟩ := (frac_iff root.prim (U++D) J (K++V)).mp fr
  rw [←wj,List.length_append] at rd
  have cx : (nextRoots T one).family.current (lineOf b root.prim v) := ⟨_,root,v,rfl⟩
  have visible : U.length+D.length < s+(d-c) := by
    have := (H.ends_spec.mp many).2
    omega
  by_cases full : U.length+D.length+J.length ≤ s+(d-c)
  · obtain ⟨l,cl,per,read⟩ := sl.transfer cx rd (by omega) full
    have order := sl.order
    have short := stream_short (c:=12) st.short eq cl read (by omega) (by omega)
    change l.p = b.length at per
    have := root.prim.length_pos
    omega
  rcases edge with far|three
  · have stop := sl.raw_bound st eq lo hi far cx rd (by omega) visible
    change U.length+D.length+J.length < U.length+D.length+33*b.length at stop
    omega
  change 3 ≤ H.whole z d at three
  have room : t+2 < H.ends d := by unfold t;unfold Grid.whole at three;omega
  have nxt := next_cell H t
  have len : H.lo t ≤ H.hi t := Nat.le_add_right _ _
  have cp := (H.ends_spec.mp room).2
  exact (sl.soft_blocked (j:=t+1) mark hw eq hi ((cz.trans le).trans (len.trans nxt)) cp
    cx rd (by change U.length+D.length ≤ s+(H.lo (t+1)-c); omega)
    (by change s+(H.hi (t+2)-c) ≤ _;omega)).elim

end Burnside253.Paths.Track
