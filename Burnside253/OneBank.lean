-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.HeavyGap

/-! A 47-period reading shielded from all the active turns is either
registered or touches another long reading at one of its two ends. -/
namespace Burnside253.Paths.Track.Cut49
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Square (Span Bar)
open FreeGroup (invRev)
open Descending (State)
open GapShield
variable {m n k r a b d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {F : Roots (Fin m × Bool)}
    {X Y : Wd m} {I H J J' K M : Span}

theorem Buffer.keepRight (h : Buffer (nextRoots T hn) Y M J')
    (mix : PairMix T) (sel : D.Rel = Selection.nextRel T k)
    (ed : Square.Side T D b X Y J J') (mk : Marked (nextRoots T hn) X r M 47)
    (right : BlocksRight (nextRoots T hn) X r M) : BlocksRight (nextRoots T hn) Y r M := by
  obtain ⟨d,K,newK,l,u,sz⟩ := h
  obtain ⟨H,oldK,same,lt,gain,full⟩ := Marked.pull sel ed newK u sz
  have order : M.start < H.start := l.trans_eq same.symm
  have oldM := of49 mk
  obtain ⟨a,I,mark,early,tag,deep⟩ := right
  have room : 21*d + H.contact J ≤ H.width := by
    have hit := (oldK.contact (ed.bars sel hn).1 lt).1
    by_cases wide : K.width ≤ H.width
    · omega
    have bound := (cross_two mix ed sel oldK newK lt u same
      (fun i hi => (full _ (by omega)).symm)).1
    unfold Span.contact Span.stop at *
    omega
  rcases lt_trichotomy I.start H.start with ltI|eq|gt
  · obtain ⟨new,front⟩ := Corner.prefix_far ed sel mark oldK ltI lt (.inl room)
    refine ⟨_,_,new,early,?_,deep⟩
    exact tag.copy_front new rfl (Marked.take_prefix front.full front.same)
      (by have := tag.width;omega) le_rfl
  · refine ⟨_,_,newK,l,Marked.of_long newK (by omega),?_⟩
    unfold Span.contact at deep ⊢
    rwa [←same,←eq]
  · have a := (oldM.contact oldK order).2
    have b := (oldK.contact mark gt).1
    have pos := oldM.pos
    unfold Span.contact Span.stop at *
    omega

variable {N i j t : ℕ} {p : ℕ → ℕ} {O : Config m} {x : State}
def RightGuard (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ) (A : Config m) (M : Span) :=
  ∀ i, i ∈ s → j < i → Buffer F A.w M (A.s i)
def LeftGuard (F : Roots (Fin m × Bool)) (s : Finset ℕ) (j : ℕ) (A : Config m) (M : Span) :=
  ∀ i, i ∈ s → i ≤ j → Buffer F A.w (A.s i) M
theorem RightGuard.right_step (g : Cube T D hn N p O)
    (buf : RightGuard (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 47)
    (act : i ∈ active N x) (last : ∀ u ∈ active N x, u ≤ i) (lt : j < i)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x)) :
    RightGuard (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) M := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have ui := (last u hu.2).lt_of_ne hu.1
  have on := (mem_active.mp hu.2).1
  have near : On N (i-1) := ⟨by have := on.1;omega,by have := hi.2;omega⟩
  have ne : i-1 < i := by omega
  have mid := va.bar _ near
  have room := va.reserve.right_guard va.toOrdered near hi (by simp) (by omega)
  have le : ((g.v x).s u).start ≤ ((g.v (Function.update x i false)).s (i-1)).start := by
    rw [(e.left _ near ne).same]
    rcases (show u ≤ i-1 by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (vb.lt _ _ on near lt).le
  exact (buf u hu.2 l).before sel e.side mid room le
    (va.lt _ _ near hi ne) (vb.lt _ _ on hi ui) (e.left _ on ui).same

theorem LeftGuard.left_step (g : Cube T D hn N p O)
    (buf : LeftGuard (nextRoots T hn) (active N x) j (g.v x) M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 47)
    (act : i ∈ active N x) (first : ∀ u ∈ active N x, i ≤ u)
    (e : Step T D hn N p i (g.v (Function.update x i false)) (g.v x))
    (back : Bar (nextRoots T hn) (g.v (Function.update x i false)).w r K)
    (same : K.reflect (g.v (Function.update x i false)).w.length =
      M.reflect (g.v x).w.length) :
    LeftGuard (nextRoots T hn) (active N (Function.update x i false)) j
      (g.v (Function.update x i false)) K := by
  have sel := g.rules.selected
  have hi := (mem_active.mp act).1
  have vb := g.valid x
  have va := g.valid (Function.update x i false)
  intro u hu l
  rw [active_minus,Finset.mem_erase] at hu
  have iu := (first u hu.2).lt_of_ne hu.1.symm
  have on := (mem_active.mp hu.2).1
  have near : On N (i+1) := ⟨Nat.succ_pos _,by have := on.2;omega⟩
  have mid := (va.bar _ near).mirror sel
  have room := va.reserve.left_guard va.toOrdered near hi (by simp) rfl
  have room' : 21*p (i+1) + (((g.v (Function.update x i false)).s (i+1)).reflect
      (g.v (Function.update x i false)).w.length).contact
      (((g.v (Function.update x i false)).s i).reflect
      (g.v (Function.update x i false)).w.length) ≤ ((g.v (Function.update x i false)).s (i+1)).width ∨
      Marked (nextRoots T hn) (invRev (g.v (Function.update x i false)).w)
        (p (i+1)) (((g.v (Function.update x i false)).s (i+1)).reflect
          (g.v (Function.update x i false)).w.length) 30 := by
    rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ near).bound]
    exact room.imp id (fun c => c.mirror (by decide) mid)
  have le : (((g.v x).s u).reflect (g.v x).w.length).start ≤
      (((g.v (Function.update x i false)).s (i+1)).reflect
        (g.v (Function.update x i false)).w.length).start := by
    rw [Front.same (e.right _ near (by omega))]
    rcases (show i+1 ≤ u by omega).eq_or_lt with rfl|lt
    · exact le_rfl
    exact ((reflect_lt (vb.bar _ near) (vb.bar _ on)).mpr (vb.lt _ _ near on lt)).le
  have prev := (buf u hu.2 l).mirror sel (vb.bar _ on) (h.bar (by decide))
  have old := prev.before sel (e.side.mirror sel) mid room' le
    ((reflect_lt (va.bar _ hi) (va.bar _ near)).mpr (va.lt _ _ hi near (Nat.lt_succ_self _)))
    ((reflect_lt (vb.bar _ hi) (vb.bar _ on)).mpr (vb.lt _ _ hi on iu))
    (Front.same (e.right _ on iu))
  rw [←same] at old
  have recover := old.mirror sel (back.mirror sel) ((va.bar _ on).mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice back.bound,
    Span.refl_twice (va.bar _ on).bound] at recover


variable (g : Cube T D hn N p O) (ix : Index (nextRoots T hn) N p O) (mix : PairMix T)
include g ix mix
theorem after_right (only : ∀ i ∈ active N x, i = j+1)
    (gap : Gap N (g.v x) j M) (h : Marked (nextRoots T hn) (g.v x).w r M 67) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  have bar := h.bar (by decide)
  have wide := h.width
  by_cases seen : j+1 ∈ active N x
  swap
  · have eq := initial g (x:=x) (fun i hi => seen ((only i hi) ▸ hi))
    rw [eq] at gap h
    have := (omitted ix gap (h.weaken (d:=20))).1
    omega
  obtain ⟨on,bit⟩ := mem_active.mp seen
  let y := Function.update x (j+1) false
  have eq : g.v y = O := by
    apply initial
    intro i hi
    rw [show y = Function.update x (j+1) false from rfl,active_minus,Finset.mem_erase] at hi
    exact hi.1 (only _ hi.2)
  have e := g.pair on x
  rw [← bit,Function.update_eq_self] at e
  change Step _ _ _ _ _ _ (g.v y) _ at e
  have va := (g.valid y).toOrdered
  rw [eq] at e va
  have sel := g.rules.selected
  have lt := gap.right _ on (Nat.lt_succ_self j)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by omega)
  have before := old_gap_left va e on gap (Nat.lt_succ_self j) same early
  have mk := Marked.pay (j:=47) sel e.side bar lt old early same gain full h (by decide)
  obtain ⟨short,block⟩ := omitted ix before mk
  rcases block with left|right
  · exact left.preserves sel e.side old early mk same
  have le := right.prevents mix sel e.side old bar early lt same full
  omega

theorem unguarded_right (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 67)
    (only : ∀ i ∈ active N x, j < i) :
    BlocksLeft (nextRoots T hn) (g.v x).w r M := by
  by_cases far : ∃ i ∈ active N x, j+1 < i
  swap
  · apply after_right g ix mix _ gap h
    intro i act
    have := only _ act
    by_contra bad
    exact far ⟨i,act,by omega⟩
  obtain ⟨i,mi,ji⟩ := far
  obtain ⟨hi,bit⟩ := mem_active.mp mi
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  let y := Function.update x i false
  have va := g.valid y
  have sel := g.rules.selected
  have bar := h.bar (by decide)
  have lt := gap.right _ hi (by omega)
  obtain ⟨K,old,same,early,gain,full⟩ := Marked.pull sel e.side bar lt (by have := h.width;omega)
  have before := old_gap_left va.toOrdered e hi gap (by omega) same early
  have hj : On N (i-1) := ⟨by omega,by have := hi.2;omega⟩
  have mk := Marked.fixed sel e.side (va.bar _ hj) old bar
    (before.right _ hj (by omega)) (va.lt _ _ hj hi (by omega))
    (va.reserve.right_guard va.toOrdered hj hi (by simp [y]) (by omega)) same full h
  have block := unguarded_right y before mk (by
    intro t hit
    rw [show y = Function.update x i false from rfl,active_minus,Finset.mem_erase] at hit
    exact only _ hit.2)
  exact block.preserves sel e.side old early (mk.weaken (d:=20)) same
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi

theorem unguarded_left (x : State) {M : Span} (gap : Gap N (g.v x) j M)
    (h : Marked (nextRoots T hn) (g.v x).w r M 67)
    (only : ∀ i ∈ active N x, i ≤ j) :
    BlocksRight (nextRoots T hn) (g.v x).w r M := by
  by_cases far : ∃ i ∈ active N x, i < j
  swap
  · refine (after_left g ix mix ?_ gap h).2
    intro i act
    have := only _ act
    by_contra bad
    exact far ⟨i,act,by omega⟩
  obtain ⟨i,mi,ij⟩ := far
  obtain ⟨hi,bit⟩ := mem_active.mp mi
  have e := g.pair hi x
  rw [←bit,Function.update_eq_self] at e
  let y := Function.update x i false
  have va := g.valid y
  have vb := g.valid x
  have fresh : i ∉ active N y := by simp [y]
  have sel := g.rules.selected
  have bar := h.bar (by decide)
  have big : 47*r ≤ M.width := by have := h.width;omega
  have right := (GapShield.reflect_lt (vb.bar _ hi) bar).mpr (gap.left _ hi ij.le)
  obtain ⟨L,back,same,early,gain,full⟩ :=
    Marked.pull sel (e.side.mirror sel) (bar.mirror sel) right big
  let K := L.reflect (g.v y).w.length
  have old : Bar (nextRoots T hn) (g.v y).w r K := by
    have rev := back.mirror sel
    rw [FreeGroup.invRev_invRev,FreeGroup.invRev_length] at rev
    exact rev
  have rev : K.reflect (g.v y).w.length = L := by
    have bound := back.bound
    rw [FreeGroup.invRev_length] at bound
    exact Span.refl_twice bound
  have before := old_gap_right va.toOrdered vb.toOrdered e hi gap ij.le old bar (by rw [rev];exact same)
    (by rw [rev];exact early)
  have z := h.mirror (by omega) (bar.mirror sel)
  have hj : On N (i+1) := ⟨Nat.succ_pos _,by have := gap.le;omega⟩
  have first := (GapShield.reflect_lt (va.bar _ hj) old).mpr (before.left _ hj (by omega))
  rw [rev] at first
  have second := (GapShield.reflect_lt (va.bar _ hi) (va.bar _ hj)).mpr
    (va.lt _ _ hi hj (Nat.lt_succ_self _))
  have mark := Marked.fixed (K:=L) (M:=M.reflect (g.v x).w.length) sel (e.side.mirror sel)
    ((va.bar _ hj).mirror sel)
    back (bar.mirror sel) first second (by
      rw [Span.reflect_contact (va.bar _ hi).bound (va.bar _ hj).bound]
      exact (va.reserve.left_guard va.toOrdered hj hi fresh rfl).imp id
        (fun c => c.mirror (by decide) ((va.bar _ hj).mirror sel))) same full z


  have mk : Marked (nextRoots T hn) (g.v y).w r K 67 :=
    Marked.unmirror old (by decide) (by rw [rev];exact mark)
  have block := unguarded_left y before mk (by
    intro t hit
    rw [show y = Function.update x i false from rfl,active_minus,Finset.mem_erase] at hit
    exact only _ hit.2)
  have blk := block.mirror sel old
  rw [rev] at blk
  have keep := blk.preserves sel (e.side.mirror sel) back early (mark.weaken (d:=20)) same
  have ans := keep.mirror sel (bar.mirror sel)
  rwa [FreeGroup.invRev_invRev,FreeGroup.invRev_length,Span.refl_twice bar.bound] at ans
termination_by (active N x).card
decreasing_by
  rw [active_minus]; exact Finset.card_erase_lt_of_mem mi
end Burnside253.Paths.Track.Cut49
