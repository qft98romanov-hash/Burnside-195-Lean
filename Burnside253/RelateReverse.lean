-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Relate

/-! Two forward turns can have the same marked image only if their
sources and source intervals agree. This does not assume that the image
is short enough for another forward turn. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
open Square (Span Bar)
variable {m n k p : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {U V W L R S L' R' S' P Q P' Q' a b K : Wd m} {I : Span}
    {F : Roots (Fin m × Bool)}

namespace Transport

/-- Read the same interval with the anchor at either end. -/
private theorem overlap_anchors {A B : Wd m} (bar : Bar F W p I)
    (h : W = P++A++Q) (g : W = P'++B++Q')
    (la : A.length = 10*p) (lb : B.length = 10*p)
    (lo : I.start ≤ P.length) (hi : P'.length+10*p ≤ I.stop) (le : P.length ≤ P'.length) :
    ∃ H, P++H = P' ∧ H++B = A++H := by
  have hp : P <+: W := ⟨A++Q,by rw [h,List.append_assoc]⟩
  have hp' : P' <+: W := ⟨B++Q',by rw [g,List.append_assoc]⟩
  obtain ⟨H,rfl⟩ := List.prefix_of_prefix_length_le hp hp' le
  obtain ⟨_,x,_,rfl,run⟩ := bar
  rw [List.length_append] at hi
  rw [List.append_assoc P H B] at g
  refine ⟨H,rfl,List.ext_getElem? (fun i => ?_)⟩
  by_cases atEnd : (H++B).length ≤ i
  · rw [List.getElem?_eq_none atEnd,List.getElem?_eq_none]
    rw [List.length_append] at atEnd ⊢
    omega
  rw [← at_middle P (H++B) Q' (lt_of_not_ge atEnd),← g]
  by_cases small : i < A.length
  · rw [h,at_middle P A Q small,List.getElem?_append_left small]
  rw [List.getElem?_append_right (le_of_not_gt small)]
  rw [List.length_append] at atEnd
  have j : i-A.length < H.length := by omega
  have w : W = P++H++(B++Q') := by rw [g];simp only [List.append_assoc]
  rw [← at_middle P H (B++Q') j,← w,run.at_pos _ (by omega) (by omega),
    run.at_pos _ (by omega) (by omega)]
  rw [show P.length+i = P.length+(i-A.length)+10*x.p by omega,periodic_add_mul x.periodic]

/-- Sliding past ten copies implies sliding past arbitrarily many
blocks. In particular the connecting word is itself a phase prefix. -/
private theorem extend_slide (hb : 0 < b.length) (move : K++ten a = ten b++K) (n : ℕ) :
    ∃ q, 10 ≤ q ∧ K++(List.replicate n a).flatten <+: (List.replicate q b).flatten := by
  have many (j : ℕ) :
      K++(List.replicate (j*10) a).flatten = (List.replicate (j*10) b).flatten++K := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,flatten_replicate_add,flatten_replicate_add,← List.append_assoc,
        ih,List.append_assoc]
      change _ ++ (K++ten a) = _ ++ ten b ++ K
      rw [move,List.append_assoc]
  let t := (K.length+n+1)*10
  have eq : K++(List.replicate t a).flatten = (List.replicate t b).flatten++K := many _
  have pre : K <+: (List.replicate t b).flatten := by
    apply List.prefix_of_prefix_length_le (List.prefix_append K (List.replicate t a).flatten)
    · rw [eq];exact List.prefix_append _ _
    rw [length_flatten_replicate]
    have := Nat.mul_le_mul_left t hb
    unfold t at *
    omega
  obtain ⟨E,e⟩ := pre
  have ex : K++(List.replicate t a).flatten <+: (List.replicate (t+t) b).flatten :=
    ⟨E,by rw [eq,List.append_assoc,e,flatten_replicate_add]⟩
  obtain ⟨Z,z⟩ := S41.pow_prefix_pow a (by unfold t; omega : n ≤ t)
  exact ⟨t+t,by unfold t;omega,List.IsPrefix.trans ⟨Z,by rw [List.append_assoc,z]⟩ ex⟩

private theorem ten_can (h : Ready T D L U R a S) : ∃ Z, L++ten a++Z ∈ T.Can k := by
  obtain ⟨H,e⟩ : ten a <+: U := S44b.prefix_pow_comparable
    (List.prefix_refl (List.replicate 10 a).flatten) ⟨S,h.eq⟩
    (by rw [ten,length_flatten_replicate];have := h.large;omega)
  have can := h.can
  rw [← e] at can
  exact ⟨H++R,by simpa only [List.append_assoc] using can⟩

private theorem no_offset (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D L U R a S) (g : Ready T D L' V R' b S')
    (move : K++ten a = ten b++K) (cls : T.can k L = T.can k (L'++K)) :
    K = [] ∧ L = L' ∧ a = b := by
  obtain ⟨q,lq,pre⟩ := extend_slide g.root.prim.length_pos move (n+10)
  have extended : K++U <+: (List.replicate q b).flatten := by
    refine List.IsPrefix.trans ⟨S++ten a,?_⟩ pre
    rw [flatten_replicate_add,← h.eq]
    simp only [ten,List.append_assoc]
  have anchor : K++ten a <+: (List.replicate q b).flatten := by
    refine List.IsPrefix.trans ⟨(List.replicate n a).flatten,?_⟩ pre
    rw [Nat.add_comm n 10,flatten_replicate_add,List.append_assoc]
    rfl
  obtain ⟨Z,can⟩ := ten_can h
  obtain ⟨Y,can'⟩ := ten_can g
  have longer := T.ih11 k le_rfl b L' Y L' Y g.root.prim g.root.red g.root.fresh can' can' q lq
  obtain ⟨E,e⟩ := anchor
  have second : L'++K++ten a++(E++Y) ∈ T.Can k := by
    rw [← e] at longer
    simpa only [List.append_assoc] using longer
  have m : Marker T k (ten a) := ⟨a,h.root.prim,h.root.red,h.root.fresh,rfl⟩
  have eq := fixed_prefix T le_rfl m can second cls
  have nil := (h.maximal.2 K [] L' R eq (List.nil_append _).symm
    ⟨b,(at_root sel h.pos).mpr g.root,q,by rw [List.append_nil];exact extended.isInfix⟩).1
  rw [nil,List.append_nil] at eq
  rw [nil,List.nil_append,List.append_nil] at move
  have sz := congrArg List.length move
  simp only [ten,length_flatten_replicate] at sz
  unfold ten at move
  change a++(List.replicate 9 a).flatten = b++(List.replicate 9 b).flatten at move
  exact ⟨nil,eq,(List.append_inj move (by omega)).1⟩

local notation "cv" => T.toTower.cls k

private theorem recover_prefix (anchor : T.can k P = T.can k (L++ten (invRev a))) :
    cv L = cv P * cv (ten a) := by
  have e := (T.toTower.cls_eq_iff le_rfl).mpr anchor
  rw [show ten (invRev a) = invRev (ten a) from (S41.invRev_pow ..).symm,
    T.toTower.cls_append,T.toTower.cls_invRev] at e
  rw [e,inv_mul_cancel_right]

private theorem anchor_pair (sel : D.Rel = Selection.nextRel T k)
    (h : Ready T D L U R a S) (g : Ready T D L' V R' b S')
    (bar : Bar F W p I)
    (ht : W = P++ten (invRev a)++Q) (gt : W = P'++ten (invRev b)++Q')
    (hc : T.can k P = T.can k (L++ten (invRev a)))
    (gc : T.can k P' = T.can k (L'++ten (invRev b)))
    (pa : p = a.length) (pb : p = b.length) (lo : I.start ≤ P.length)
    (hi : P'.length+10*p ≤ I.stop) (le : P.length ≤ P'.length) : L = L' ∧ a = b := by
  obtain ⟨H,rfl,slide⟩ := overlap_anchors bar ht gt (by rw [ten_size,pa])
    (by rw [ten_size,pb]) lo hi le
  have move : invRev H++ten a = ten b++invRev H := by
    simpa only [ten,FreeGroup.invRev_append,S41.invRev_pow,FreeGroup.invRev_invRev] using
      congrArg invRev slide.symm
  refine (no_offset sel h g move ?_).2
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have cl := congrArg (T.toTower.cls k) move
  rw [T.toTower.cls_append,T.toTower.cls_append] at cl
  rw [T.toTower.cls_append,recover_prefix hc,recover_prefix gc,T.toTower.cls_append,
    mul_assoc _ (cv (ten b)),← cl,T.toTower.cls_invRev]
  group

/-- A fixed target interval uniquely determines the source of a turn,
including both endpoints of its original interval. -/
theorem returnUnique (sel : D.Rel = Selection.nextRel T k) : ReturnUnique T D := by
  intro W V V' p I J J' e f
  have hn : 1 ≤ n := by obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := e;exact h.pos
  obtain ⟨left,target⟩ := e.bars sel hn
  have right := (f.bars sel hn).1
  obtain ⟨L,U,R,a,S,X,G,Y,h,g,pa,rfl,out,l,x,u,y⟩ := e
  obtain ⟨L',U',R',b,S',X',G',Y',h',g',pb,rfl,out',l',x',u',y'⟩ := f
  obtain ⟨P,Q,hp,lo,hi,hc⟩ := h.anchor sel g
  obtain ⟨P',Q',hp',lo',hi',hc'⟩ := h'.anchor sel g'
  have same : L = L' ∧ a = b := by
    rcases le_total P.length P'.length with le|le
    · exact anchor_pair sel h h' target (out.trans hp) (out'.trans hp') hc hc'
        pa pb (by omega) (by unfold Span.stop;omega) le
    · obtain ⟨r,t⟩ := anchor_pair sel h' h target (out'.trans hp') (out.trans hp) hc' hc
        pb pa (by omega) (by unfold Span.stop;omega) le
      exact ⟨r.symm,t.symm⟩
  obtain ⟨rfl,rfl⟩ := same
  have eq := congrArg (T.toTower.cls k) (out.symm.trans out')
  rw [← g.result,← g'.result,Diamond.leftClass T L U R S,Diamond.leftClass T L U' R' S',
    h.eq,h'.eq] at eq
  have w := (T.toTower.cls_eq_iff le_rfl).mp (mul_left_cancel eq)
  rw [T.ih6 k le_rfl _ h.can,T.ih6 k le_rfl _ h'.can] at w
  rw [w] at left
  exact ⟨w,(left.inject right (l.trans l'.symm)).1⟩

end Transport

open Descending (State)
variable {N M : ℕ} {O Y : Config m} {hn : 1 ≤ n}

/-- Simultaneous transport along all shared sites. Either chart may
traverse any of its chosen edges backwards. -/
theorem Cube.relate {p q : ℕ → ℕ} (g : Cube T D hn N p O) (f : Cube T D hn M q Y)
    {x y a b : State} (word : (g.v x).w = (f.v y).w)
    (bits : MatchBits N M (g.v x) (f.v y) a b) :
    (g.v (renameBits x a)).w = (f.v (renameBits y b)).w ∧
    ∀ i j, MatchSites N M (g.v x) (f.v y) i j →
      MatchSites N M (g.v (renameBits x a)) (f.v (renameBits y b)) i j :=
  g.relate_of f word bits (fun _ _ _ _ _ => Transport.returnUnique g.rules.selected)

end Burnside253.Paths.Track
