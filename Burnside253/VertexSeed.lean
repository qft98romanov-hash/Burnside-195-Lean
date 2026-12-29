-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.TrackCube

/-! A single full period in the marked span before any of the earlier
positions is turned. Its old vertex is anchored at the *original*
prefix. In both orientations we leave room for a loss of 21 periods
on the left. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry
open FreeGroup (invRev)
open Descending (State)
variable {m n k N i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {x : State}

namespace Track
variable {A B O : Config m} {s : Finset ℕ}

def Config.pre (A : Config m) (i : ℕ) := A.w.take (A.s i).start

def Config.phase (A : Config m) (p : ℕ → ℕ) (i : ℕ) :=
  (A.w.drop (A.s i).start).take (p i)

def signedRoot (b : Wd m) (s : Bool) : Wd m := if s then invRev b else b

def offset (b : Wd m) (s : Bool) : Wd m :=
  (List.replicate (if s then 31 else 21) (signedRoot b s)).flatten

theorem Reach.past11 (h : Reach T D hn N p O s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    (O.s i).start = (A.s i).start ∧
    O.w.take ((O.s i).start+10*p i) = A.w.take ((A.s i).start+10*p i) := by
  induction h with
  | base _ => exact ⟨rfl,rfl⟩
  | @turn s A B j prev hj fresh _ move ih =>
    have lt := past j (Finset.mem_insert_self j s)
    have keep := move.left i hi lt
    obtain ⟨st,pref⟩ := ih (fun j h => past _ (Finset.mem_insert_of_mem h))
    exact ⟨st.trans keep.same,pref.trans (keep.take11 (prev.valid.leftRoom hi fresh lt))⟩

theorem Cube.past11 (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i < j) :
    (O.s i).start = ((g.v x).s i).start ∧
    O.w.take ((O.s i).start+10*p i) = (g.v x).w.take (((g.v x).s i).start+10*p i) :=
  (g.reach x).past11 hi past

theorem Cube.past_phase (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i < j) :
    O.pre i = (g.v x).pre i ∧ O.phase p i = (g.v x).phase p i := by
  obtain ⟨st,pref⟩ := g.past11 hi past
  rw [← st] at pref
  unfold Config.pre Config.phase
  rw [← st]
  have shorter (r : ℕ) (hr : r ≤ (O.s i).start + 10*p i) :
      O.w.take r = (g.v x).w.take r := by
    have e := congrArg (List.take r) pref
    simp only [List.take_take,Nat.min_eq_left hr] at e
    exact e
  refine ⟨shorter _ (by omega),?_⟩
  rw [List.take_drop,List.take_drop,shorter _ (by omega)]

theorem Config.at_ready {L U R a S : Wd m}
    (ready : Ready T D L U R a S) (eq : A.w = L++U++R)
    (st : (A.s i).start = L.length) (per : p i = a.length) :
    A.pre i = L ∧ A.phase p i = a := by
  have first := S41.pow_prefix_pow a (show 1 ≤ n from ready.pos)
  rw [S41.pow_one] at first
  have big := ready.large
  have sub : a <+: U :=
    List.prefix_of_prefix_length_le first ⟨S,ready.eq⟩ (by omega)
  unfold Config.pre Config.phase
  rw [eq,st,per,List.append_assoc,List.take_left,List.drop_left,
    List.take_append_of_le_length (by omega)]
  exact ⟨rfl,(List.prefix_iff_eq_take.mp sub).symm⟩

theorem Step.phase (h : Step T D hn N p i A B) :
    Selection.Root T k (A.phase p i) ∧ (A.phase p i).length = p i := by
  obtain ⟨L,U,R,a,S,_,_,_,ready,_,per,eq,_,st,_⟩ := h.side
  rw [(Config.at_ready ready eq st per).2]
  exact ⟨ready.root,per.symm⟩

theorem Cube.phase_root (g : Cube T D hn N p O) (hi : On N i) :
    Selection.Root T k (O.phase p i) := by
  rw [← g.start]
  exact (g.next (x:=zero) hi rfl).phase.1

theorem Cube.phase_length (g : Cube T D hn N p O) (hi : On N i) :
    (O.phase p i).length = p i := by
  rw [← g.start]
  exact (g.next (x:=zero) hi rfl).phase.2

theorem Cube.signed_root (g : Cube T D hn N p O) (hi : On N i) (s : Bool) :
    Selection.Root T k (signedRoot (O.phase p i) s) := by
  cases s
  · exact g.phase_root hi
  · exact (g.phase_root hi).inverse le_rfl

end Track

variable {L U R a S X G Y : Wd m}

def eleven (a : Wd m) := (List.replicate 11 a).flatten



/-- Unturned orientation. Even when the right neighbour has already
turned, 22 periods remain and the cut at 21 has room for the block. -/
theorem Ready.seed21 (h : Ready T D L U R a S) (lower : 22*a.length ≤ U.length) :
    ∃ Q, Pair.Cut (L++U++R) (a) Q ∧
      L.length+21*a.length ≤ Q.length ∧ Q.length+a.length ≤ L.length+U.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a false) := by
  let b := (List.replicate 21 a).flatten
  have lb : b.length = 21*a.length := length_flatten_replicate _ _
  have len := congrArg List.length h.eq
  rw [List.length_append,length_flatten_replicate] at len
  have large : 21+1 ≤ n := by
    by_contra! small
    have := Nat.mul_le_mul_right a.length (show n ≤ 21 by omega)
    have := h.root.prim.length_pos
    omega
  have both : b++a <+: (List.replicate n a).flatten := by
    rw [show b++a = (List.replicate (21+1) a).flatten by rw [flatten_replicate_add,S41.pow_one]]
    exact S41.pow_prefix_pow _ large
  have strip : b++a <+: U :=
    List.prefix_of_prefix_length_le both ⟨S,h.eq⟩ (by rw [List.length_append,lb];omega)
  obtain ⟨V,hV⟩ := strip
  refine ⟨L++b,⟨V++R,?_⟩,by rw [List.length_append,lb],
    by rw [List.length_append,lb];omega,T.toTower.cls_append _ _ _⟩
  rw [← hV]
  simp only [List.append_assoc]

/-- In the complementary orientation, 31 refers to the *uncut*
complement. Moving past the first cut loses fewer than ten periods.
The second cut still leaves one whole period. -/
theorem Ready.seed31 (h : Ready T D L U R a S)
    (sel : D.Rel = Selection.nextRel T k) (g : Corresponds T D L R S X G Y)
    (upper : U.length+41*a.length+a.length ≤ n*a.length) :
    ∃ Q, Pair.Cut (X++G++Y) ((invRev a)) Q ∧
      X.length+21*a.length ≤ Q.length ∧ Q.length+a.length ≤ X.length+G.length ∧
      T.toTower.cls k Q = T.toTower.cls k L * T.toTower.cls k (Track.offset a true) := by
  obtain ⟨hm,L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',F,H,cut,hp,hq,rfl⟩ := g
  obtain ⟨hd,he,_,_,_,_⟩ := h.margins sel cut hp hq hm
  have size := congrArg List.length h.eq
  have invsize := congrArg List.length cut.hv
  simp only [List.length_append,length_flatten_replicate,FreeGroup.invRev_length] at size invsize
  have len : 31*a.length+a.length ≤ d₂.length+V.length := by omega
  have long : 31+1 ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ h.root.prim.length_pos
    rw [Nat.add_mul];omega
  have base : (d₂++V) <+: (List.replicate n (invRev a)).flatten := by
    rw [← S41.invRev_pow,← h.eq,FreeGroup.invRev_append,cut.hv]
    exact ⟨e₁++invRev U,by simp only [List.append_assoc]⟩
  let b := (List.replicate 31 (invRev a)).flatten
  let t := (invRev a)
  have lb : b.length = 31*a.length := by
    unfold b;rw [length_flatten_replicate,FreeGroup.invRev_length]
  have lt : t.length = a.length := FreeGroup.invRev_length
  have both : b++t <+: (List.replicate n (invRev a)).flatten := by
    rw [show b++t = (List.replicate (31+1) (invRev a)).flatten by rw [flatten_replicate_add,S41.pow_one]]
    exact S41.pow_prefix_pow _ long
  have pre : b++t <+: d₂++V :=
    List.prefix_of_prefix_length_le both base (by simp only [List.length_append,lb];omega)
  have init : d₂ <+: b := List.prefix_of_prefix_length_le
    (List.prefix_append _ V) ((List.prefix_append _ t).trans pre) (by omega)
  obtain ⟨C,hC⟩ := init
  obtain ⟨E,hE⟩ := pre
  have hv : C++t++E = V := by
    have aux : d₂++(C++t++E) = d₂++V := calc
      _ = (d₂++C)++t++E := by simp only [List.append_assoc]
      _ = _ := by rw [hC,hE]
    exact List.append_cancel_left aux
  have lengths := congrArg List.length hv
  have lens := congrArg List.length hp
  have shift := congrArg List.length hC
  simp only [List.length_append,lb,lt] at lengths lens shift
  refine ⟨L'++d₃++C,⟨E++H++Y,?_⟩,?_,?_,?_⟩
  · change _ = _ ++ t ++ _
    rw [← hv,← List.append_assoc X,← List.append_assoc X,← hp]
    simp only [List.append_assoc]
  · simp only [List.length_append];omega
  · simp only [List.length_append];omega
  · have eq : T.can k (L'++d₃++C) = T.can k (L++b) := by
      rw [cut.hL,← hC,← setData_can_of_le T D le_rfl]
      apply ((setData T D).toTower.cls_eq_iff le_rfl).mp
      have tr := (setData T D).toTower.triAt_cls (i:=k) cut.triD
      simp only [(setData T D).toTower.cls_append,← tr,mul_assoc]
    exact ((T.toTower.cls_eq_iff le_rfl).mpr eq).trans (T.toTower.cls_append _ _ _)


namespace Track
variable {O A : Config m} {s : Finset ℕ}

theorem Valid.before_seed (h : Valid T hn N p s A) (hi : On N i)
    (past : ∀ j ∈ s, i < j) :
    22*p i ≤ (A.s i).width ∧ (A.s i).width+41*p i+p i ≤ n*p i := by
  have ni : i ∉ s := fun h => Nat.lt_irrefl _ (past _ h)
  have ne : i-1 ∉ s := by intro mem;have := past _ mem;omega
  have low := h.reserve.low i hi
  simp only [ite_eq_right (show i ∉ s from fun z => (lt_irrefl i) (past _ z))] at low
  simp only [debt,ite_eq_right ne,Nat.zero_add] at low
  constructor
  · split at low <;> omega
  have high := h.high i hi ni
  simp only [debt,ite_eq_right ne,Nat.zero_add] at high
  split at high <;> omega

/-- The vertex in either orientation is measured from the unedited
prefix of the original word. Only the turns strictly to the left are
excluded. All turns to the right may have been performed already. -/
theorem Cube.seed (g : Cube T D hn N p O) (hi : On N i)
    (past : ∀ j ∈ active N x, i ≤ j) :
    ∃ Q, Pair.Cut (g.v x).w (signedRoot (O.phase p i) (x i)) Q ∧
      ((g.v x).s i).start + 21*p i ≤ Q.length ∧ Q.length+p i ≤ ((g.v x).s i).stop ∧
      T.toTower.cls k Q = T.toTower.cls k (O.pre i) *
        T.toTower.cls k (offset (O.phase p i) (x i)) := by
  have before : ∀ j ∈ active N (Function.update x i false), i < j := by
    rw [active_minus]
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (past _ mem) (Ne.symm ne)
  obtain ⟨P,B⟩ := g.past_phase hi before
  obtain ⟨low,high⟩ := (g.valid _).before_seed hi before
  obtain ⟨L,U,R,a,S,X,G,Y,r,w,per,old,out,st,st',wd,wd'⟩ := (g.pair hi x).side
  obtain ⟨e,f⟩ := Config.at_ready r old st per
  rw [P,B,e,f]
  rw [wd,per] at low high
  cases branch : x i
  · rw [← branch,Function.update_eq_self] at old st wd
    rw [old,Square.Span.stop,st,wd,per]
    exact r.seed21 low
  · rw [← branch,Function.update_eq_self] at out st' wd'
    rw [out,Square.Span.stop,st',wd',per]
    exact r.seed31 g.rules.selected w high

end Track
end Burnside253.Paths
