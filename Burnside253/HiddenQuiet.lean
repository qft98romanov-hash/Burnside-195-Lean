-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HiddenCut
import Burnside253.TransportReverse
import Burnside253.TrackSheet

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (State Chain next silent site flat)
open Square (Bar Span)
open Marked (reflect_lt)
open FreeGroup (invRev)
variable {m n k i j t N M : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {Y : Config m} {q : ℕ → ℕ} {hn : 1 ≤ n} {b : State} {B : Chain}
    {f : Cube T D hn M q Y}

def WideGap (F : Roots (Fin m × Bool)) (X : Wd m) (I J : Span) : Prop :=
  ∃ a H, Bar F X a H ∧ I.start < H.start ∧ H.start < J.start ∧
    Hidden.Sufficient F X a H J

namespace WideGap
variable {X : Wd m} {I J : Span}

theorem mirror (wide : WideGap (nextRoots T hn) X I J)
    (sel : D.Rel = Selection.nextRel T k) {p r}
    (left : Bar (nextRoots T hn) X p I) (right : Bar (nextRoots T hn) X r J) :
    WideGap (nextRoots T hn) (invRev X) (J.reflect X.length) (I.reflect X.length) := by
  obtain ⟨a,H,h,l,s,w|⟨u,c,K,v,x,y,z⟩⟩ := wide
  · exact ⟨_,_,h.mirror sel,(reflect_lt h right).mpr s,(reflect_lt left h).mpr l,.inl w⟩
  exact ⟨_,_,v.mirror sel,(reflect_lt v right).mpr y,(reflect_lt left v).mpr (l.trans x),
    .inr ⟨z,_,_,h.mirror sel,(reflect_lt h v).mpr x,(reflect_lt left h).mpr l,u⟩⟩

theorem buffer {F} (wide : WideGap F X I J) {p}
    (left : Bar F X p I) :
    ∃ a H, Bar F X a H ∧ I.start < H.start ∧ H.start < J.start ∧ Hidden.Buffer a H I := by
  obtain ⟨a,H,h,l,s,w|⟨u,c,K,v,x,y,z⟩⟩ := wide
  · exact ⟨_,_,h,l,s,.inl (by omega)⟩
  refine ⟨_,_,v,l.trans x,y,.inr ⟨by omega,.inl ?_⟩⟩
  have leftC := (left.contact h l).2
  have rightC := (h.contact v x).1
  simp only [Span.contact,Span.stop] at leftC rightC ⊢
  omega

end WideGap
namespace Cube
variable (f : Cube T D hn M q Y)

def BufferAt (b : State) (j t : ℕ) : Prop :=
  ∃ r I, Bar (nextRoots T hn) (f.v b).w r I ∧ Hidden.Buffer r I ((f.v b).s j) ∧
    ((((f.v b).s j).start < I.start ∧ I.start < ((f.v b).s t).start) ∨
      (((f.v b).s t).start < I.start ∧ I.start < ((f.v b).s j).start))

private theorem buffer_pair (hi : On M i) (hj : On M j)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt b i j ∧ f.BufferAt b j i := by
  obtain ⟨_,_,h,l,r,z⟩ := wide.buffer ((f.valid b).bar i hi)
  refine ⟨⟨_,_,h,z,.inl ⟨l,r⟩⟩,?_⟩
  obtain ⟨a,H,g,x,y,w|⟨u,c,K,v,d,e,k⟩⟩ := wide
  · exact ⟨_,_,g,.inl (by omega),.inr ⟨x,y⟩⟩
  refine ⟨_,_,g,.inr ⟨by omega,.inr ?_⟩,.inr ⟨x,y⟩⟩
  have one := (g.contact v d).2
  have two := (v.contact ((f.valid b).bar j hj) e).1
  simp only [Span.contact,Span.stop] at one two ⊢
  omega

private theorem flip_side (hi : On M i)
    (large : b i = true → f.w b i + 31*q i ≤ n*q i + 2) :
    let y := Function.update b i (!b i)
    Square.Side T D (q i) (f.v b).w (f.v y).w ((f.v b).s i) ((f.v y).s i) ∧
    (∀ j, On M j → j < i → ((f.v b).s j).start = ((f.v y).s j).start) ∧
    (∀ j, On M j → i < j →
      (((f.v b).s j).reflect (f.v b).w.length).start =
      (((f.v y).s j).reflect (f.v y).w.length).start) := by
  cases e : b i
  · have ed := f.next hi e
    exact ⟨ed.side,fun _ hj lt => (ed.left _ hj lt).same,fun _ hj lt => Front.same (ed.right _ hj lt)⟩
  have ed := f.pair hi b
  rw [←e,Function.update_eq_self] at ed
  refine ⟨?_,fun _ hj lt => (ed.left _ hj lt).same.symm,fun _ hj lt => (Front.same (ed.right _ hj lt)).symm⟩
  have big := large e
  have hi' := (ed.side.cost f.rules.selected).2
  unfold Cube.w at big
  obtain ⟨C,K,ret⟩ := ((f.valid b).bar _ hi).turn f.rules.selected ed.side.can (by omega)
  obtain ⟨rfl,rfl⟩ := Transport.undo_side ed.side ret f.rules.selected
  exact ret

private theorem unchanged (hj : On M j) (ht : On M t)
    (shield : f.BufferAt b j t) (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2) :
    f.w b j = f.w (Function.update b t (!b t)) j := by
  obtain ⟨turn,lp,rp⟩ := f.flip_side ht large
  have old := (f.valid b).bar j hj
  have nw := (f.valid (Function.update b t (!b t))).bar j hj
  obtain ⟨r,I,bar,room,between⟩ := shield
  have ord {u v} (hu : On M u) (hv : On M v)
      (lt : ((f.v b).s u).start < ((f.v b).s v).start) : u < v := by
    rcases lt_trichotomy u v with a|rfl|a
    · exact a
    · exact (lt_irrefl _ lt).elim
    · exact (lt.not_ge ((f.valid b).lt v u hv hu a).le).elim
  rcases between with ⟨l,h⟩|⟨l,h⟩
  · exact Hidden.keep turn f.rules.selected old nw (lp _ hj (ord hj ht (l.trans h))) bar l h room
  · have out := Hidden.keep (turn.mirror f.rules.selected) f.rules.selected
      (old.mirror f.rules.selected) (nw.mirror f.rules.selected) (rp _ hj (ord ht hj (l.trans h)))
      (bar.mirror f.rules.selected) ((reflect_lt bar old).mpr h) ((reflect_lt ((f.valid b).bar _ ht) bar).mpr l)
      (room.reflect bar.bound old.bound)
    exact out

private theorem after_right (mix : PairMix T) (hi : On M i) (hj : On M j) (lt : i < j)
    (large : b j = true → f.w b j + 31*q j ≤ n*q j + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt (Function.update b j (!b j)) j i := by
  obtain ⟨ed,lf,_⟩ := f.flip_side hj large
  obtain ⟨a,H,h,ih,hj',bd⟩ := wide
  obtain ⟨K,k,s,t,z⟩ := Hidden.carry mix ed f.rules.selected h hj' bd
  exact ⟨_,_,k,z,.inr ⟨by rw [←lf _ hi lt,s];exact ih,t⟩⟩

private theorem after_left (mix : PairMix T) (hi : On M i) (hj : On M j) (lt : i < j)
    (large : b i = true → f.w b i + 31*q i ≤ n*q i + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s i) ((f.v b).s j)) :
    f.BufferAt (Function.update b i (!b i)) i j := by
  let x := Function.update b i (!b i)
  obtain ⟨ed,_,rt⟩ := f.flip_side hi large
  have left := (f.valid b).bar i hi
  have right := (f.valid b).bar j hj
  have left' := (f.valid x).bar i hi
  have right' := (f.valid x).bar j hj
  obtain ⟨a,H,h,ih,hj',bd⟩ := wide.mirror f.rules.selected left right
  obtain ⟨K,k,s,t,z⟩ := Hidden.carry mix (ed.mirror f.rules.selected) f.rules.selected h hj' bd
  have un : Bar (nextRoots T hn) (f.v x).w a (K.reflect (f.v x).w.length) := by
    have h' := k.mirror f.rules.selected
    rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at h'
  have fit := k.bound
  rw [FreeGroup.invRev_length] at fit
  have fit' := (left'.mirror f.rules.selected).bound
  rw [FreeGroup.invRev_length] at fit'
  have zz := z.reflect fit fit'
  rw [Span.refl_twice left'.bound] at zz
  refine ⟨_,_,un,zz,.inl ⟨(reflect_lt left' un).mp ?_,(reflect_lt un right').mp ?_⟩⟩
  · rw [Span.refl_twice fit];exact t
  rw [Span.refl_twice fit,←rt _ hj lt,s]
  exact ih

end Cube

namespace Records
variable (hf : Records f B)
include hf

private theorem shield_row (hj : On M j) {d : Bool}
    (ht : On M (next j (!d))) (shield : f.BufferAt b j (next j (!d)))
    (large : b (next j (!d)) = true → f.w b (next j (!d)) + 31*q (next j (!d)) ≤ n*q (next j (!d)) + 2) (l r : Bool) :
    (site B j d).F l (b j) r = (site B j d).F false (b j) r := by
  have move := f.unchanged hj ht shield large
  have e : f.w (Function.update b (next j (!d)) true) j =
      f.w (Function.update b (next j (!d)) false) j := by
    cases bit : b (next j (!d))
    · simp only [bit,Bool.not_false] at move
      rw [← bit,Function.update_eq_self]
      exact move.symm
    · simp only [bit,Bool.not_true] at move
      rw [← bit,Function.update_eq_self]
      exact move
  have read (x : State) := hf.length_at (hf.isOn.mpr hj) x
  have eq := (read (Function.update b (next j (!d)) true)).trans
    ((congrArg Nat.cast e).trans (read (Function.update b (next j (!d)) false)).symm)
  have add : (Descending.entry B j).F true (b j) true + (Descending.entry B j).F false (b j) false =
      (Descending.entry B j).F true (b j) false + (Descending.entry B j).F false (b j) true := by
    simp only [hf.reading _ (hf.isOn.mpr hj)]
    exact_mod_cast f.additive hj (b j)
  simp only [Sweep.len,site,↓reduceIte] at eq
  have pos := hj.1
  cases d <;> simp only [next,Bool.not_true,Bool.not_false,Bool.false_eq_true,
    ↓reduceIte] at eq
  · rw [Function.update_self,Function.update_self,
      Function.update_of_ne (by omega : j-1 ≠ j+1),
      Function.update_of_ne (by omega : j ≠ j+1),
      Function.update_of_ne (by omega : j-1 ≠ j+1),
      Function.update_of_ne (by omega : j ≠ j+1)] at eq
    cases h : b (j-1) <;> rw [h] at eq <;> cases l <;> cases r <;>
      simp only [site,Bool.false_eq_true,↓reduceIte] <;> omega
  · rw [Function.update_self,Function.update_self,
      Function.update_of_ne (by omega : j ≠ j-1),
      Function.update_of_ne (by omega : j+1 ≠ j-1),
      Function.update_of_ne (by omega : j ≠ j-1),
      Function.update_of_ne (by omega : j+1 ≠ j-1)] at eq
    cases h : b (j+1) <;> rw [h] at eq <;> cases l <;> cases r <;>
      simp only [site,↓reduceIte] <;> omega

theorem quiet_hidden (mix : PairMix T) (ht : On M t) (hj : On M (t+1))
    (large : b t = true → f.w b t + 31*q t ≤ n*q t + 2)
    (large' : b (t+1) = true → f.w b (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2)
    (wide : WideGap (nextRoots T hn) (f.v b).w ((f.v b).s t) ((f.v b).s (t+1))) :
    silent B t true ∧ silent B (t+1) false := by
  obtain ⟨now,right⟩ := f.buffer_pair ht hj wide
  have left : flat (site B t true) := by
    intro l s
    have e := hf.shield_row (d:=false) ht hj now large' true l
    have v := hf.shield_row (d:=false) ht hj (f.after_left (i:=t) (j:=t+1) mix ht hj (by omega) large wide)
      (by
        change Function.update b t (!b t) (t+1) = true →
          f.w (Function.update b t (!b t)) (t+1) + 31*q (t+1) ≤ n*q (t+1) + 2
        rw [Function.update_of_ne (by omega : t+1 ≠ t),← f.unchanged hj ht right large]
        exact large') true l
    rw [Function.update_self] at v
    cases eq : b t <;> rw [eq] at e v <;> cases s <;> first | exact e.symm | exact v.symm
  have flatR : flat (site B (t+1) false) := by
    intro l s
    have e := hf.shield_row (d:=true) hj ht right large true l
    have v := hf.shield_row (d:=true) hj ht (f.after_right (i:=t) (j:=t+1) mix ht hj (by omega) large' wide)
      (by
        change Function.update b (t+1) (!b (t+1)) t = true →
          f.w (Function.update b (t+1) (!b (t+1))) t + 31*q t ≤ n*q t + 2
        rw [Function.update_of_ne (by omega : t ≠ t+1),← f.unchanged ht hj now large']
        exact large) true l
    rw [Function.update_self] at v
    cases eq : b (t+1) <;> rw [eq] at e v <;> cases s <;> first | exact e.symm | exact v.symm
  exact ⟨.inr ⟨left,flatR⟩,.inr ⟨flatR,left⟩⟩

end Records
end Burnside253.Paths.Track
#print axioms Burnside253.Paths.Track.Records.quiet_hidden
