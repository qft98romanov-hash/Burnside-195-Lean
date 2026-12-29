-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastDonor

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

structure FastFault (T : TowerFull m n 10 0 (k : ℕ∞)) (lb : 195 ≤ n) where
  X : Wd m
  Z : Wd m
  left : X ∈ fixedWords T
  right : Z ∈ fixedWords T
  change : T.can k (X++Z) ∉ fixedWords T
  W : Wd m
  hw : NewFree T W
  minimal : MinimalTen T W
  short : Stream32 T (by omega) W
  F : Wd m
  G : Wd m
  U : Wd m
  M : Wd m
  V : Wd m
  pre : U <+: X
  suf : V <:+ Z
  N : ℕ
  p : ℕ → ℕ
  O : Config m
  A : Chain
  g : Cube T (withRoots T) (by omega) N p O
  ix : Index (nextRoots T (by omega)) N p O
  h : Records g A
  tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j
  word : O.w = U++M++V
  out : rule227 (by omega) T (X++Z) = (g.v (Incoming.solve A n)).w
  prep : Prepared T (by omega) (T.dec k X Z).A' (T.dec k X Z).D₃ (T.dec k X Z).B'
    U M V (g.v (Incoming.solve A n)).w
  eq : (g.v (Incoming.solve A n)).w = F++ten W++G
  missL : ¬ReachesLeft (g.v (Incoming.solve A n)).w ((T.dec k X Z).A'++(T.dec k X Z).D₁) F
  missR : ¬ReachesRight (g.v (Incoming.solve A n)).w ((T.dec k X Z).D₂++(T.dec k X Z).B') G

  cleared : innerTurns N (g.v (Incoming.solve A n)) (Incoming.solve A n)
      F.length W.length = ∅
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 195 ≤ n}


namespace FastFault
variable (z : FastFault T lb)

theorem ml [NarrowBound T] : ¬ReachesLeft (z.g.v (Incoming.solve z.A n)).w z.U z.F :=
  fun ⟨P,h,q,e⟩ => z.missL ⟨P,h,q.trans (z.prep.left.trans (List.prefix_append _ _)),e⟩

theorem mr [NarrowBound T] : ¬ReachesRight (z.g.v (Incoming.solve z.A n)).w z.V z.G :=
  fun ⟨P,h,q,e⟩ => z.missR ⟨P,h,q.trans (z.prep.right.trans (List.suffix_append _ _)),e⟩

def Four {a P Q : Wd m} {i : ℕ} (mark : CyclicMark T (by omega) z.W a P Q i) : Prop :=
  ∃ j c d s, j ≤ z.N ∧ z.F.length ≤ c ∧ d ≤ z.F.length+10*z.W.length ∧ c ≤ d ∧
    ClearCopy z.O (z.g.v (Incoming.solve z.A n)) (active z.N (Incoming.solve z.A n)) j
      c (d-c) s ∧
    4 ≤ (Terminal.grid z.F.length i z.W.length P.length mark.mark_pos mark.mark_fit).whole c d

theorem soft_mark [NarrowBound T] (soft : Soft T (by omega) z.W) :
    Stream12 T (by omega) z.W ∧ ∃ a P Q i, CyclicMark T (by omega) z.W a P Q i := by
  have old := (z.g.valid (Incoming.solve z.A n)).can
  have sub : ten z.W <:+: (z.g.v (Incoming.solve z.A n)).w := ⟨_,_,z.eq.symm⟩
  exact ⟨soft.stream12 z.hw old sub,soft.mark z.hw old sub⟩

end FastFault
end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open Descending (Chain entry live)
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}


namespace FastFault
variable {lb : 195 ≤ n} (z : FastFault T lb)

theorem four [NarrowBound T] {a P Q : Wd m} {i : ℕ}
    (mark : CyclicMark T (by omega) z.W a P Q i) : z.Four mark :=
  z.g.clear_mark z.hw z.eq z.cleared mark

end FastFault

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows WindowTurn Track
open Burnside253.Step (withRoots)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {lb : 195 ≤ n} {L R U V E X Z M C : Wd m}

theorem FastFault.reshape_grid [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : FastFault T lb)
    (cap : PreciseOrigin T (T.dec k h.X h.Z).A' (T.dec k h.X h.Z).D₃
      (T.dec k h.X h.Z).B' h.U h.M h.V) :
    ∃ b : FastFault T lb, b.W = h.W ∧ b.F = h.F ∧ b.G = h.G ∧
      b.X = h.X ∧ b.Z = h.Z ∧ b.O = h.O ∧ GridShape211 T (by omega) b.X b.Z b.U b.M b.V := by
  obtain ⟨U,M,V,eq,pre,suf,prep,shape⟩ := h.prep.reshape_productFast (by omega) h.left h.right cap
  exact ⟨{h with U := U, M := M, V := V, pre := pre, suf := suf, word := h.word.trans eq, prep := prep},rfl,rfl,rfl,rfl,rfl,rfl,shape⟩

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k r : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 195 ≤ n}

theorem FastFault.grid_impossible [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (z : FastFault T lb)
    (shape : GridShape211 T (by omega) z.X z.Z z.U z.M z.V)
    (phase : r ≤ z.W.length) (rigid : Rigid (nextRoots T (by omega)) (z.W.rotate r)) :
    False := by
  obtain ⟨j,a,b,c,d,s,hj,_,_,_,lo,hi,_,early,late,copy⟩ :=
    z.g.rigid_strong z.hw.1.length_pos phase rigid z.eq z.cleared
  have cp := copy.trim (b:=5*z.W.length) lo (by omega)
  have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
  have endp : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  have left := z.h.side_left z.ix z.tg z.left z.pre src z.short z.eq z.ml z.hw.1.length_pos
    phase rigid cp early late
  have right := z.h.side_rightFast z.ix z.tg (by omega) z.right z.suf endp z.short z.eq z.mr
    z.hw.1.length_pos phase rigid cp hj early late
  exact shape.impossible z.word cp.toClearCopy z.eq z.hw.1 phase z.short rigid left right

theorem FastFault.soft [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (z : FastFault T lb)
    (cap : PreciseOrigin T (T.dec k z.X z.Z).A' (T.dec k z.X z.Z).D₃
      (T.dec k z.X z.Z).B' z.U z.M z.V) : Soft T (by omega) z.W := by
  intro r phase rigid
  obtain ⟨y,w,_,_,_,_,_,shape⟩ := z.reshape_grid cap
  rw [←w] at phase rigid
  exact y.grid_impossible shape phase.le rigid

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k i j s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {a P Q : Wd m}

namespace FastFault
variable {lb : 195 ≤ n} (z : FastFault T lb)

def Exposed (mark : CyclicMark T (by omega) z.W a P Q i) (j t s : ℕ) : Prop :=
  let H := mark.sheet z.F.length
  let E := active z.N (Incoming.solve z.A n)
  let C := z.g.v (Incoming.solve z.A n)
  j ≤ z.N ∧ t+5 < H.size ∧ z.F.length ≤ H.lo t ∧
    H.hi (t+5) ≤ z.F.length+10*z.W.length ∧ H.hi t ≤ H.lo (t+5) ∧
    (∀ u ∈ E, u ≤ j → (C.s u).stop ≤ H.lo t) ∧
    (∀ u ∈ E, j < u → H.hi (t+5) ≤ (C.s u).start) ∧
    StrongCopy z.g (Incoming.solve z.A n) j (H.hi t) (H.lo (t+5)-H.hi t) s ∧
    4 ≤ H.whole (H.hi t) (H.lo (t+5)) ∧
    ((s+(H.lo (t+1)-H.hi t) < z.U.length ∧ ∃ u ∈ E, u ≤ j) ∨
      (z.U.length+z.M.length < s+(H.hi (t+4)-H.hi t) ∧ ∃ u ∈ E, j < u))

theorem exposed [NarrowBound T] (shape : SoftShape T (by omega) z.X z.Z z.U z.M z.V)
    (mark : CyclicMark T (by omega) z.W a P Q i) :
    ∃ j t s, z.Exposed mark j t s := by
  let H := mark.sheet z.F.length
  let C := z.g.v (Incoming.solve z.A n)
  obtain ⟨j,t,s,hj,fit,lo,hi,ord,left,right,cp,num⟩ :=
    z.g.terminal_strong z.hw z.eq z.cleared mark
  refine ⟨j,t,s,hj,fit,lo,hi,ord,left,right,cp,num,?_⟩
  have slice := cp.toClearCopy.gridSlice
  rw [Nat.add_sub_of_le ord] at slice
  change t+5 < H.size at fit
  change H.hi (t+5) ≤ z.F.length+10*z.W.length at hi
  change z.F.length ≤ H.lo t at lo
  have mid : H.hi (t+4) ≤ H.lo (t+5) := next_cell H (t+4)
  have start : z.F.length ≤ H.hi t := lo.trans (Nat.le_add_right ..)
  have endp : H.lo (t+5) ≤ z.F.length+10*z.W.length :=
    (Nat.le_add_right ..).trans hi
  have alt := shape.layout.arm (j:=t+1) slice mark z.eq z.word z.hw.1 endp
    (show t+1+3 < H.size by omega) (next_cell H t) mid
  change H.hi t ≤ H.lo (t+5) at ord
  rcases alt with l|r
  · refine .inl ⟨l,?_⟩
    by_contra! none
    have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
    have short := cp.toClearCopy.no_previous none src z.ml
      (show z.F.length ≤ H.hi t+(H.lo (t+5)-H.hi t) by omega)
    have first : s = H.hi t := cp.first none
    change s+(H.lo (t+1)-H.hi t) < z.U.length at l
    omega
  refine .inr ⟨r,?_⟩
  by_contra! none
  have src : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  have len : C.w.length = z.F.length+10*z.W.length+z.G.length := by
    unfold C;rw [z.eq,List.length_append,List.length_append,ten,length_flatten_replicate]
  have short := cp.toClearCopy.no_next none src z.mr
    (show H.hi t + z.G.length ≤ C.w.length by omega)
  have last : z.O.w.length-s = C.w.length-H.hi t := cp.last none
  have bound : s+(H.lo (t+5)-H.hi t) < z.O.w.length := cp.oldBound
  have size := congrArg List.length z.word
  simp only [List.length_append] at size
  change z.U.length+z.M.length < s+(H.hi (t+4)-H.hi t) at r
  omega

end FastFault

end Burnside253.Paths.Hub

namespace Burnside253.Paths.Hub.FastFault
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open FreeGroup (invRev)
variable {m n k i j s t : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 195 ≤ n}
    {a P Q : Wd m} {z : FastFault T lb} {mark : CyclicMark T (by omega) z.W a P Q i}

theorem Exposed.frame [NarrowBound T] (h : z.Exposed mark j t s) :
    MarkFrame z.g (Incoming.solve z.A n) mark z.F z.G j
      ((mark.sheet z.F.length).hi t) ((mark.sheet z.F.length).lo (t+5)) s := by
  let H := mark.sheet z.F.length
  obtain ⟨idx,_,lo,hi,ord,early,late,cp,num,_⟩ := h
  change z.F.length ≤ H.lo t at lo
  change H.hi (t+5) ≤ z.F.length+10*z.W.length at hi
  change H.hi t ≤ H.lo (t+5) at ord
  have w0 : H.lo t+10*a.length ≤ H.hi t := Nat.add_le_add_left mark.start _
  have w5 : H.lo (t+5)+10*a.length ≤ H.hi (t+5) := Nat.add_le_add_left mark.start _
  have pos := ((nextRoots T (by omega)).primitive _ mark.root).length_pos
  have gate (b : ℕ) (le : H.hi b ≤ z.F.length+10*z.W.length) :
      ClearGate (nextRoots T (by omega)) (z.g.v (Incoming.solve z.A n)).w
        (H.lo b) (H.lo b+10*a.length) := mark.mark_gate (r:=b) z.eq le
  refine ⟨z.eq,idx,ord,show z.F.length ≤ H.hi t by omega,
    show H.lo (t+5) ≤ z.F.length+10*z.W.length by omega,cp,num,
    ⟨_,_,gate t (by omega),w0,?_⟩,⟨_,_,gate (t+5) hi,le_rfl,?_⟩⟩
  · intro u hu uj
    have stop := early u hu uj
    refine ⟨?_,stop⟩
    by_contra! bad
    obtain ⟨on,bit⟩ := mem_active.mp hu
    have no := Finset.notMem_empty u
    rw [← z.cleared] at no
    exact no (mem_innerTurns.mpr ⟨⟨on,bad,stop.trans_lt (show H.lo t < _ by omega)⟩,bit⟩)
  intro u hu uj
  have start := late u hu uj
  refine ⟨?_,w5.trans start⟩
  by_contra! bad
  obtain ⟨on,bit⟩ := mem_active.mp hu
  have no := Finset.notMem_empty u
  rw [← z.cleared] at no
  exact no (mem_innerTurns.mpr ⟨⟨on,lt_of_lt_of_le (show _ < H.hi (t+5) by omega) start,bad⟩,bit⟩)

theorem Exposed.spread [Burnside253.Paths.Hub.Stable T] [NarrowBound T] (h : z.Exposed mark j t s) (st : Stream12 T (by omega) z.W) :
    ∃ c π c' π' d e b b', Spread mark z.X z.Z z.U z.M z.V z.O.w
      (z.g.v (Incoming.solve z.A n)).w z.F z.G c π c' π' d e b b' := by
  have hull := h.frame
  have src : z.U <+: z.O.w := by rw [z.word,List.append_assoc];exact List.prefix_append _ _
  have src' : z.V <:+ z.O.w := by rw [z.word];exact List.suffix_append _ _
  obtain ⟨c,π,lhs⟩ := z.h.marginFast z.ix z.tg lb z.left z.pre src z.short st z.hw.1 z.ml hull
  obtain ⟨q,H,C,f,iy,hf,tf,base,bits,word,_⟩ :=
    z.h.mirror_strongFast z.ix z.tg (by omega) hull.copy hull.index
  have rev := hull.mirror f base bits
  have sub : invRev z.V <+: H.w := by rw [base.word];exact prefix_invRev_of_suffix src'
  have absent : ¬ReachesLeft (f.v (Incoming.solve C n)).w (invRev z.V) (invRev z.G) := by
    rw [word]
    rintro ⟨R,h₁,h₂,h₃⟩
    have a₁ := S71d.invRev_suffix_of_prefix h₁
    have a₂ := S71d.invRev_suffix_of_prefix h₂
    rw [FreeGroup.invRev_invRev] at a₁ a₂
    rw [FreeGroup.invRev_length] at h₃
    exact z.mr ⟨_,a₁,a₂,by rwa [FreeGroup.invRev_length]⟩
  obtain ⟨c',π',rhs⟩ := hf.marginFast iy tf lb (fixed_rev227 (by omega) z.right)
    (prefix_invRev_of_suffix z.suf) sub (reverse_stream z.short)
    (stream12_back st) (S41.primitive_invRev z.hw.1) absent rev
  rw [base.word,word] at rhs
  exact ⟨c,π,c',π',lhs.join rhs hull.order z.word z.eq z.hw.1 st z.short z.pre z.suf⟩

end Burnside253.Paths.Hub.FastFault

namespace Burnside253.Paths.Hub.FastFault
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
open FreeGroup (invRev)
variable {m n k i c π c' π' d e b b' : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {lb : 195 ≤ n} {a P Q : Wd m}
    (z : FastFault T lb)
    (shape : SoftShape T (by omega) z.X z.Z z.U z.M z.V)
    (typed : Protect.DetailedShape T (by omega) z.X z.Z z.U z.M z.V)
    (guard : OneSafe T (by omega) z.X z.Z z.U z.M z.V)
    (st : Stream12 T (by omega) z.W)
include shape typed guard st


theorem not_suffix_left [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (reader : ArmReader T (by omega) z.X z.U)
    (mark : CyclicMark T (by omega) z.W a P [] i) : ¬P <:+ z.U := by
  obtain ⟨j,t,s,h⟩ := z.exposed shape mark
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast lb z.left z.right z.pre z.suf shape typed guard
  exact (spread.donor_slice_left zero reader).not_last rfl

theorem not_suffix_right [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] (reader : ArmReader T (by omega) (invRev z.Z) (invRev z.V))
    (mark : CyclicMark T (by omega) (invRev z.W) a P [] i) : ¬P <:+ invRev z.V := by
  have mirror := mark.rev
  rw [FreeGroup.invRev_invRev] at mirror
  obtain ⟨j,t,s,h⟩ := z.exposed shape mirror
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast lb z.left z.right z.pre z.suf shape typed guard
  have fail := (spread.donor_slice_right zero reader).not_last rfl
  rwa [FreeGroup.invRev_invRev] at fail

variable {mark : CyclicMark T (by omega) z.W a P Q i}
    (spread : Spread mark z.X z.Z z.U z.M z.V z.O.w (z.g.v (Incoming.solve z.A n)).w
      z.F z.G c π c' π' d e b b')
    (zero : LevelZero mark z.X z.Z z.U z.M z.V z.O.w (z.g.v (Incoming.solve z.A n)).w
      z.F z.G c π c' π' d e b b')
    {u : Square.Label m}
include spread zero

theorem donor_left_ne [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (donor : Donor T (by omega) z.X z.U c π d (mark.sheet z.F.length))
    (hit : u ∈ Marks.all (nextRoots T (by omega)).family z.X)
    (early : u.start ≤ π+((mark.sheet z.F.length).lo ((mark.sheet z.F.length).ends d-1)-c))
    (late : z.U.length ≤ u.stop) : u.line.p ≠ a.length := by
  intro per
  have arm := spread.donor_slice_left zero donor.reader
  obtain ⟨v,B,j,shift,edge,_⟩ := arm.resample z.pre hit early late per
  exact z.not_suffix_left shape typed guard st donor.reader shift edge

theorem donor_right_ne [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T]
    (donor : Donor T (by omega) (invRev z.Z) (invRev z.V) c' π' e
      (mark.rev.sheet (invRev z.G).length))
    (hit : u ∈ Marks.all (nextRoots T (by omega)).family (invRev z.Z))
    (early : u.start ≤ π'+((mark.rev.sheet (invRev z.G).length).lo
      ((mark.rev.sheet (invRev z.G).length).ends e-1)-c'))
    (late : (invRev z.V).length ≤ u.stop) : u.line.p ≠ a.length := by
  intro per
  have arm := spread.donor_slice_right zero donor.reader
  obtain ⟨v,B,j,shift,edge,_⟩ := arm.resample (prefix_invRev_of_suffix z.suf) hit early late
    (by rw [FreeGroup.invRev_length];exact per)
  exact z.not_suffix_right shape typed guard st donor.reader shift edge

end Burnside253.Paths.Hub.FastFault
