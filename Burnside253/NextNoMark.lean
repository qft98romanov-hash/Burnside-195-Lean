-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Products227
import Burnside253.NextWindow
import Burnside253.NextNoLong

/-! Any fresh tenth power that contains a complete strict mark is
inherited. No minimality or choice of enumeration is required. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords)

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {D L E R U M V F G X Z W : Wd m}

def NoStrict (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (D F W : Wd m) : Prop :=
  ∀ q ∈ Marks.all (nextRoots T one).family D,
    F.length < q.start → q.stop < F.length+10*W.length → False

theorem copy_inside {α : Type} {B : Roots α} {P Q : List α} {a b l r s : ℕ}
    (mk : Marks.marked B.family P a b)
    (lt : l < a) (gt : b < r) (fits : s+(r-l) ≤ Q.length)
    (same : ∀ j, j < r-l → P[l+j]? = Q[s+j]?) :
    Marks.marked B.family Q (s+(a-l)) (s+(b-l)) := by
  obtain ⟨u,h,rfl,rfl⟩ := mk
  have good := Marks.mem_iff.mp h
  have ord := good.run.order
  obtain ⟨y,cy,py,az⟩ := B.translate good.current l s
  have matchQ (i : ℕ) (li : s ≤ i) (hi : i < s+(r-l)) :
      Q[i]? = some (y.letter i) ↔ P[l+(i-s)]? = some (u.line.letter (l+(i-s))) := by
    have e := same (i-s) (by omega)
    have f := az (i-s)
    rw [Nat.add_sub_of_le li] at e f
    rw [e,f]
  refine ⟨⟨y,s+(u.start-l),s+(u.stop-l)⟩,Marks.mem_iff.mpr ⟨cy,?_,?_⟩,rfl,rfl⟩
  · change Run Q y (s+(u.start-l)) (s+(u.stop-l))
    refine ⟨⟨by omega,by omega,?_⟩,?_,?_⟩
    · intro i li hi
      exact (matchQ _ (by omega) (by omega)).mpr (good.run.at_pos _ (by omega) (by omega))
    · intro i eq bad
      exact good.run.left (l+(i-s)) (by omega) ((matchQ i (by omega) (by omega)).mp bad)
    · intro bad
      have h' := (matchQ (s+(u.stop-l)) (by omega) (by omega)).mp bad
      rw [show l+(s+(u.stop-l)-s)=u.stop by omega] at h'
      exact good.run.right h'
  · change y.rich (s+(u.start-l)) (s+(u.stop-l))
    refine (Line.rich_transfer (x:=y) (y:=u.line) (s:=s+(u.start-l)) (t:=u.start) (a:=s+(u.stop-l)) (b:=u.stop) py ?_ (by omega)).mpr good.rich
    intro i
    rw [Nat.add_assoc,az,show l+(u.start-l+i)=u.start+i by omega]


theorem NoStrict.transfer (none : NoStrict T one D F W) (eq : D = F++ten W++G)
    {Y A B : Wd m} (eq' : Y = A++ten W++B) : NoStrict T one Y A W := by
  intro q mq lo hi
  have bd : F.length + 10*W.length ≤ D.length := by
    rw [eq,List.length_append,List.length_append,ten,length_flatten_replicate];omega
  have ord := (Marks.mem_iff.mp mq).run.order
  have out := copy_inside (B:=nextRoots T one) (s:=F.length) (l:=A.length) (r:=A.length+10*W.length)
    (P:=Y) (Q:=D) (a:=q.start) (b:=q.stop) ⟨q,mq,rfl,rfl⟩ lo hi (by omega) (by
      intro i h
      rw [eq,eq',at_middle A _ B (by rw [ten,length_flatten_replicate];omega),
        at_middle F _ G (by rw [ten,length_flatten_replicate];omega)])
  obtain ⟨z,mz,hz,tz⟩ := out
  exact none z mz (by omega) (by omega)

/-- Every reading of a current line on the entire periodic word is short. -/
def Stream53 (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n) (W : Wd m) : Prop :=
  (∀ {a : Wd m}, a ∈ (nextRoots T one).set → ∀ {P : Wd m},
    FracPower W P → FracPower a P → P.length < 52*a.length) ∧
  ∀ {Y A B : Wd m}, Y = A++ten W++B → NoStrict T one Y A W

theorem NoStrict.stream [st : Stable T] (none : NoStrict T one D F W)
    (fixed : D ∈ fixedWords T) (hw : NewFree T W) (eq : D = F++ten W++G) :
    Stream53 T one W := by
  refine ⟨?_,fun eq2 => none.transfer eq eq2⟩
  have fl := (show Computed T D D from fixed).input (by have := st.lb; omega)
  obtain ⟨K,v,Y,ey,val,il,core⟩ := initial_core (by have := st.lb; omega) fl
  rw [← ey] at none eq
  have old := val.can
  intro a root P pw pa
  refine il.no_long core hw old eq ?_ root pw pa
  rintro i ⟨hi,lo,up⟩
  obtain ⟨q,mq,sq,_⟩ := il.label hi
  rw [sq] at lo up
  have endpt : (Square.span q).stop = q.stop := Nat.add_sub_of_le (Marks.mem_iff.mp mq).run.order
  rw [endpt] at up
  exact none q mq lo up

end Burnside253.Paths.Hub

