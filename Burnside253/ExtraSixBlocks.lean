-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastJoint
import Burnside253.ExtraOneCost
import Burnside253.ExtraSixBarrier
import Burnside253.DonorLowViewer

/-! The long comparison chart supplies the complete third or fourth
block. Its visible part is copied to the chart under test. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub
open Descending (Chain entry live)
open Incoming (PrefixMatch Repeated EqualHead)
variable {m n k N M t j i u r s d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {D D' : RankData m} {F : Roots (Fin m × Bool)} {X Y : Config m}
    {p q : ℕ → ℕ} {L U W P Z a : Wd m} {A B : Chain}
    {g : Cube T D hn N p X} {f : Cube T D' hn M q Y} {code : Wd m → ℕ}
namespace Records

theorem repeat_positions (h : Records g A) (ix : Index F N p X)
    (ex : X.w = L++(List.replicate d a).flatten++U)
    (head : On N t) (left : L.length < (X.s t).start)
    (room : (X.s t).stop+s*a.length < L.length+d*a.length)
    (reg : ix.ReadyBand (X.s t).start ((X.s t).stop+s*a.length+1))
    (pos : 0 < s) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = g.priority code j) :
    ∃ r, 0 < r ∧ On N (t+s*r) ∧
      (∀ j, j ≤ s → (X.s (t+j*r)).start = (X.s t).start+j*a.length ∧
        (X.s (t+j*r)).width = (X.s t).width ∧ p (t+j*r) = p t) ∧
      Repeated A t (t+s*r) r := by
  obtain ⟨r,hr,on,stop,geom⟩ := ix.shift_sites ex head left room reg pos pa
  have last := stop.trans_lt room
  have active (j : ℕ) (lo : t ≤ j) (hi : j ≤ t+s*r) : On N j :=
    ⟨head.1.trans_le lo,hi.trans on.2⟩
  refine ⟨r,hr,on,?_,head.1,hr,?_,?_⟩
  · intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨e,w,y⟩ := ih (by omega)
      have b := Nat.mul_le_mul_right r hj
      rw [Nat.succ_mul] at b
      obtain ⟨st,wi,pe⟩ := geom (t+j*r) (by omega) (by omega)
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,st,wi,pe,e,w,y,Nat.add_assoc]
      exact ⟨rfl,rfl,rfl⟩
  · intro j lo hi
    rw [h.period _ (h.isOn.mpr (active (j+r) (by omega) hi)),
      h.period _ (h.isOn.mpr (active j lo (by omega))),(geom j lo hi).2.2]
  · intro j lo hi
    have eq : j-1+1 = j := by omega
    symm
    rw [← eq]
    apply h.three_entry ex _ tg
    intro b hb
    have m := active (j-1+b) (by omega) (by omega)
    have v := active (j-1+b+r) (by omega) (by omega)
    have mov := geom (j-1+b) (by omega) (by omega)
    exact ⟨m,v,left.trans_le ((ix.le_start head m).mp (by omega)),
      (ix.le_stop v on (by omega)).trans_lt last,mov.1,mov.2.2.symm⟩


end Records
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {go : Cube T (withRoots T) hn N p X} {fo : Cube T (withRoots T) hn M q Y}
namespace Records

theorem six_visible (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (last : On N (u+r)) (pos : 0 < u) (hr : 0 < r)
    (room : (X.s (u+r)).start + p (u+r) ≤ P.length)
    (one : r = 1 → p u = p (u+1) ∧ (X.s (u+1)).start+32*p (u+1) ≤ P.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    PrefixMatch A B (u+1) ∨ Trimmed A B u := by
  have next : On N (u+1) := ⟨by omega,le_trans (by omega) last.2⟩
  by_cases single : r=1
  · exact h.viewer_tables32 hf ix iy ex ey tg tf next pos
      (by rw [Nat.add_sub_cancel];exact (one single).1) (one single).2
  have lt := (ix.strict next last (by omega)).1
  have ov := (go.pin_start.bar _ next).smaller_contact (go.pin_start.bar _ last) lt
  have := ix.width_lower next
  unfold Span.contact Span.stop at ov
  exact h.viewer_tables hf ix iy ex ey tg tf next pos (by omega)

private theorem equal_full {X Y : Wd m} {q r : ℕ} {I : Span} {J J' K : Span}
    (ed : Square.Side T (withRoots T) r X Y J J')
    (old : Bar (nextRoots T hn) X q K) (size : 11*q ≤ K.width) (bar : Bar (nextRoots T hn) X q I)
    (lt : K.start < I.start) (ord : I.start < J.start)
    (wide : 23*q ≤ I.width) :
    Bar (nextRoots T hn) Y q K := by
  have first := old.smaller_contact bar lt
  have second := (bar.contact (ed.bars rfl hn).1 ord).1
  unfold Span.contact Span.stop at first second
  obtain ⟨U,V,W,a,S,X',G,Y',ready,corr,_,rfl,rfl,st,_,wd,_⟩ := ed
  obtain ⟨y,z,l,c,e,_,change,_⟩ := ready.left_change rfl corr
  obtain ⟨_,x,cx,rfl,read⟩ := bar
  rw [st] at ord second
  have bound : K.stop < l := by
    by_contra! bad
    unfold Span.stop at bad
    let f := max l I.start
    let t := min I.stop U.length
    have lo : l ≤ f := le_max_left _ _
    have hi : t ≤ U.length := min_le_right _ _
    have sub := read.toReads.restrict (a:=f) (b:=t) (le_max_right ..)
      (by unfold f t Span.stop;omega) (min_le_left ..)
    have := change.oldSide.bound cx sub lo hi
    unfold t f Span.stop at this
    omega
  obtain ⟨_,u,cu,pu,run⟩ := old
  refine Bar.of_long size cu pu (run.copy change.same bound ?_)
  exact change.newCut.trans (change.newRead.order.trans change.newRead.bound)

/-- If a repeated site is at least 62 periods wide, its following
copy is visible for 31 periods in the other word. Either that copy
is the next indexed site, or it shields this site from the next turn. -/
theorem narrow_visible (_h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    [Forward ix P.length] [Forward iy P.length]
    (ex : X.w = P++U) (ey : Y.w = P++W)
    (mid : On N i) (after : On N (i+1)) (copy : On M i)
    (same : X.s i = Y.s i) (per : p i = q i) (eq : p (i+1) = p i)
    (small : (X.s i).width < 64*p i)
    (room : 61*p i ≤ (X.s i).width → (X.s (i+1)).start+30*p (i+1) ≤ P.length) :
    Incoming.NarrowCol B i := by
  have liveB := hf.isOn.mpr copy
  have base : (entry B i).F false false false < 64*(entry B i).p := by
    rw [hf.reading _ liveB,hf.period _ liveB,Cube.base_patch,Cube.w,fo.start,←same,←per]
    exact_mod_cast small
  by_cases short : (X.s i).width < 61*p i
  · apply hf.force_valid.narrow_of_short liveB
    rw [hf.reading _ liveB,hf.period _ liveB,Cube.base_patch,Cube.w,fo.start,←same,←per]
    exact_mod_cast short
  have visible := room (le_of_not_gt short)
  rcases ix.viewer_view32 iy ex ey after visible with ⟨on,_,t⟩|⟨I,bar,start,endp,_,sep⟩
  · apply hf.force_valid.narrow_of_small liveB base
    rw [hf.period _ liveB,hf.period _ (hf.isOn.mpr on),←t,eq,per]
  have col : fo.w (Cube.patch i false false true) i = fo.w (Cube.patch i false false false) i := by
    by_cases active : On M (i+1)
    swap
    · unfold Cube.w
      rw [fo.flatR active]
    have lt := (ix.strict mid after (Nat.lt_succ_self i)).1
    have late := sep active
    have turn := fo.next (x:=zero) active rfl
    rw [fo.start] at turn
    have old := fo.pin_start.bar _ copy
    have width := iy.width_lower copy
    have samep : p (i+1) = q i := eq.trans per
    rw [samep] at bar visible
    have other := equal_full turn.side old (by omega) bar (by rw [←same];omega)
      (by omega) (by unfold Span.stop at endp;omega)
    rw [←Cube.updR i false false false true,Cube.base_patch]
    unfold Cube.w
    rw [fo.start]
    exact congrArg Span.width (other.inject ((fo.valid (Function.update zero (i+1) true)).bar _ copy)
      (turn.left i copy (by omega)).same).1.symm
  intro z
  cases z
  · have := (hf.force_valid.table i liveB true).pos
    change 0 < (entry B i).p at this
    omega
  have eqc : (entry B i).F false false true = (entry B i).F false false false := by
    rw [hf.reading _ liveB,hf.reading _ liveB,col]
  rw [eqc]
  omega

theorem central_six (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (left : L.length < (X.s i).start)
    (room : (X.s i).start+(X.s i).stop ≤ 2*L.length+6*a.length)
    (cap : (X.s i).stop < L.length+4*a.length)
    (lb : 195 ≤ n) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    EqualHead A B n i i := by
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  have lt : (X.s i).stop+3*a.length < L.length+10*a.length := by omega
  obtain ⟨r,hr,on,mov,rep⟩ := h.repeat_positions ix ex head left lt (reg.mono (by omega) (by omega)) (by decide) pa tg
  have next : On N (i+2*r+r) := by rwa [show i+2*r+r=i+3*r by omega]
  have endpos := (mov 3 (by decide)).1
  have size := ix.width_lower head
  unfold Span.stop at room
  by_cases tiny : r=1 ∧ (X.s i).width < 64*p i
  · obtain ⟨rfl,small⟩ := tiny
    obtain ⟨s₁,w₁,p₁⟩ := mov 1 (by decide)
    obtain ⟨s₂,w₂,p₂⟩ := mov 2 (by decide)
    have h₁ : On N (i+1) := ⟨by omega,le_trans (by omega) on.2⟩
    have h₂ : On N (i+2) := ⟨by omega,le_trans (by omega) on.2⟩
    have ov := ((go.pin_start.bar _ head).contact (go.pin_start.bar _ h₁)
      (ix.strict head h₁ (by omega)).1).1
    simp only [Nat.mul_one,one_mul,Span.contact,Span.stop] at s₁ s₂ w₁ w₂ p₁ p₂ ov
    have early : (X.s (i+2)).stop < (L++(List.replicate 6 a).flatten).length := by
      rw [List.length_append,length_flatten_replicate]
      unfold Span.stop
      omega
    have pref := h.prefix_match hf ix iy ex' ey h₂ early tg tf
    have same := (ix.prefix_site iy ex' ey h₂ early).2.1
    have h₃ : On N (i+2+1) := by simpa using on
    have s₃ := (mov 3 (by decide)).1
    have p₃ := (mov 3 (by decide)).2.2
    simp only [Nat.mul_one] at s₃ p₃
    rw [show i+3=i+2+1 by rfl] at s₃ p₃
    have last := h.isOn.mpr h₂
    apply h.short_one hf head h₁ h₂ lb p₁.symm (by omega) _ _ pref
    · apply h.force_valid.narrow_of_small last
      · rw [h.reading _ last,h.period _ last,Cube.base_patch,Cube.w,go.start]
        exact_mod_cast (by omega : (X.s (i+2)).width < 64*p (i+2))
      rw [h.period _ last,h.period _ (h.isOn.mpr h₃)]
      omega
    have per := (ix.prefix_site iy ex' ey h₂ early).2.2
    apply h.narrow_visible hf ix iy ex' ey h₂ h₃ (hf.isOn.mp pref.lastB) same per (by omega) (by omega)
    intro big
    rw [List.length_append,length_flatten_replicate]
    omega
  apply rep.interior_trim h.force_valid (by omega) (u:=i+2*r) rfl
  apply h.six_visible hf ix iy ex' ey next (by omega) hr _ _ tg tf
  · rw [List.length_append,length_flatten_replicate,show i+2*r+r=i+3*r by omega,endpos]
    have := ix.width_lower on
    have := (mov 3 (by decide)).2.2
    omega
  · intro single
    subst r
    have big : 64*p i ≤ (X.s i).width := by omega
    have p₂ := (mov 2 (by decide)).2.2
    have p₃ := (mov 3 (by decide)).2.2
    rw [List.length_append,length_flatten_replicate]
    simp only [Nat.mul_one] at p₂ p₃ endpos ⊢
    rw [show i+2+1=i+3 by omega]
    constructor <;> omega

theorem early_six (h : Records go A) (hf : Records fo B)
    (ix : Index (nextRoots T hn) N p X) (iy : Index (nextRoots T hn) M q Y)
    (ex : X.w = L++(List.replicate 10 a).flatten++U)
    (ey : Y.w = L++(List.replicate 6 a).flatten++W)
    [Forward ix (L++(List.replicate 6 a).flatten).length]
    [Forward iy (L++(List.replicate 6 a).flatten).length]
    (reg : ix.ReadyBand (X.s i).start (L.length+7*a.length))
    (head : On N i) (start : (X.s i).start ≤ L.length)
    (later : On N t) (left : L.length < (X.s t).start)
    (first : (X.s t).start ≤ L.length+a.length)
    (room : (X.s t).stop < L.length+3*a.length) (pa : 0 < a.length)
    (tg : ∀ j, live A j → (entry A j).tie = go.priority listCode j)
    (tf : ∀ j, live B j → (entry B j).tie = fo.priority listCode j) :
    EqualHead A B n i i := by
  have ex' : X.w = L++(List.replicate 6 a).flatten++((List.replicate 4 a).flatten++U) := by
    rw [ex,show 10=6+4 by decide,flatten_replicate_add]
    simp only [List.append_assoc]
  have lt : (X.s t).stop+4*a.length < L.length+10*a.length := by omega
  obtain ⟨r,hr,on,mov,rep⟩ := h.repeat_positions ix ex later left lt (reg.mono (by omega) (by omega)) (by decide) pa tg
  have next : On N (t+3*r+r) := by rwa [show t+3*r+r=t+4*r by omega]
  have endpos := (mov 4 (by decide)).1
  have pos := later.1
  apply rep.before_trim h.force_valid (by omega) (u:=t+3*r) rfl _ head.1
    ((ix.le_start head later).mpr (start.trans left.le))
  apply h.six_visible hf ix iy ex' ey next (by omega) hr _ _ tg tf
  · rw [List.length_append,length_flatten_replicate,show t+3*r+r=t+4*r by omega,endpos]
    have := ix.width_lower later
    have := (mov 4 (by decide)).2.2
    unfold Span.stop at room
    omega
  · intro single
    subst r
    have p₃ := (mov 3 (by decide)).2.2
    have p₄ := (mov 4 (by decide)).2.2
    have s₁ := (mov 1 (by decide)).1
    have h₁ : On N (t+1) := ⟨by omega,le_trans (by omega) on.2⟩
    have ov := ((go.pin_start.bar _ later).contact (go.pin_start.bar _ h₁)
      (ix.strict later h₁ (by omega)).1).1
    have size := ix.width_lower later
    rw [List.length_append,length_flatten_replicate]
    simp only [Nat.mul_one,one_mul,Span.contact,Span.stop] at p₃ p₄ endpos s₁ ov ⊢
    rw [show t+3+1=t+4 by omega]
    constructor <;> omega

end Records
end Burnside253.Paths.Track
