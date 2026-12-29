-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ClearTight

/-! An ordered list of eight translations with intact blockers. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (State)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j h a b c d q r B s u t : ℕ}
    {T : TowerFull m n 10 0 (k : ℕ∞)} {one : 1 ≤ n} {D : RankData m}
    {p : ℕ → ℕ} {O Y : Config m} {x : State} {F G W U M V X Z : Wd m}
    {g : Cube T D one N p O}


structure EightRuns (T : TowerFull m n 10 0 (k : ℕ∞)) (one : 1 ≤ n)
    (Y : Config m) (q s a d B : ℕ) : Prop where
  pos : 0 < d
  wide : 11*d ≤ B
  step : B < s+d
  copies : ∀ j, j < 8 → q < a+j*s ∧ a+j*s+B < q+10*s ∧
    Bar (nextRoots T one) Y.w d ⟨a+j*s,B⟩

theorem Cube.turned_width (g : Cube T D one N p O) (hi : On N i) (bit : x i = true) :
    11*p i ≤ ((g.v x).s i).width := by
  have step := ((g.pair hi x).side.cost g.rules.selected).1
  rw [←bit, Function.update_eq_self] at step
  have v := g.valid (Function.update x i false)
  have room := v.reserve.turn_room v.toOrdered hi (by rw [active_minus];simp)
  omega

theorem eight_runs (hw : Primitive W) (eq : Y.w = F++ten W++G)
    (bar : Bar (nextRoots T one) Y.w d (Y.s i))
    (inside : InsideTen Y N F.length W.length i) (enough : 11*d ≤ (Y.s i).width) :
    ∃ a, EightRuns T one Y F.length W.length a d (Y.s i).width := by
  obtain ⟨v,pv,read⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq,←pv] at read
  obtain ⟨big,y,cur,py,run⟩ := bar
  have endp := inside.2.2
  rw [←pv] at endp
  have fit := run_fit read run inside.2.1 endp
  have pos := y.pos
  obtain ⟨a,_,_,_,all⟩ := eight read cur run inside.2.1 endp (fit.2 (by omega))
  refine ⟨a,by omega,enough,by omega,?_⟩
  intro j hj
  obtain ⟨lo,hi,z,cz,pz,hz⟩ := all ⟨j,hj⟩
  rw [←pv]
  exact ⟨lo,hi,Bar.of_long enough cz (pz.trans py) hz⟩

set_option maxHeartbeats 800000 in
private theorem eight_marked30 {V y : Line (Fin m × Bool)}
    (block : Reads Y.w V q (q+10*V.p)) (cy : (nextRoots T one).family.current y)
    (run : Run Y.w y s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (step : B < V.p+y.p)
    (cl : ∃ t, s ≤ t ∧ t+30*y.p ≤ s+B ∧ y.clean t) :
    ∃ a, EightRuns T one Y q V.p a y.p B ∧
      (∀ j, j < 8 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 30) := by
  obtain ⟨t,l,r,clean⟩ := cl
  let a₀ := q+1+(s-q-1)%V.p
  let k₀ := (s-q-1)/V.p
  have left₀ : q < a₀ := by unfold a₀; omega
  have right₀ : a₀ ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a₀; omega
  have rep : s = a₀+k₀*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a₀ k₀; omega
  have pos := y.pos
  obtain ⟨a,left,right,bf,trans⟩ : ∃ a, q < a ∧ a+8*V.p+11*y.p ≤ q+10*V.p ∧
      q+V.p+11*y.p ≤ a+B ∧ ∀ i, V.letter (a-1+i) = V.letter (a₀-1+i) := by
    by_cases ok : q+V.p+11*y.p ≤ a₀+B
    · exact ⟨a₀,left₀,by omega,ok,fun _ => rfl⟩
    exact ⟨a₀+V.p,by omega,by omega,by omega,fun i => by
      rw [show a₀+V.p-1+i=a₀-1+i+V.p by omega,V.periodic]⟩
  have inside (j : ℕ) (le : j ≤ 7) : q < a+j*V.p ∧ a+j*V.p+B < q+10*V.p := by
    have := Nat.mul_le_mul_right V.p le
    omega
  suffices all : ∀ j, j ≤ 7 → Marked (nextRoots T one) Y.w y.p ⟨a+j*V.p,B⟩ 30 by
    refine ⟨a,⟨pos,by omega,step,?_⟩,fun j hj => all j (by omega)⟩
    intro j hj
    obtain ⟨z,cz,pz,rz,_⟩ := all j (by omega)
    exact ⟨(inside j (by omega)).1,(inside j (by omega)).2,
      Bar.of_long (by dsimp;omega) cz pz rz⟩
  intro j hj
  obtain ⟨lo,hi⟩ := inside j hj
  obtain ⟨z,cz,pz,ez⟩ := (nextRoots T one).translate cy (s-1) (a+j*V.p-1)
  have copy (i : ℕ) (fit : i ≤ B+1) : Y.w[a+j*V.p-1+i]? = Y.w[s-1+i]? := by
    rw [block.at_pos _ (by omega) (by omega), block.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a₀-1+i+k₀*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic,trans]
  refine ⟨z,cz,pz,?_,a+j*V.p+(t-s),by dsimp;omega,by dsimp [Span.stop];omega,?_⟩
  · change Run Y.w z (a+j*V.p) (a+j*V.p+B)
    refine ⟨⟨by omega,by have := block.bound;omega,?_⟩,?_,?_⟩
    · intro i le lt
      let u := i-(a+j*V.p-1)
      have hu : a+j*V.p-1+u = i := by unfold u; omega
      have cp := copy u (by omega)
      rw [hu] at cp
      rw [cp,run.at_pos _ (by omega) (by omega),←hu,ez]
    · intro i h
      have cp := copy 0 (by omega)
      have letter := ez 0
      simp only [add_zero] at cp letter
      rw [show i=a+j*V.p-1 by omega,cp,letter]
      exact run.left _ (by omega)
    · have cp := copy (B+1) le_rfl
      have letter := ez (B+1)
      rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
        show s-1+(B+1) = s+B by omega] at cp letter
      rw [cp,letter]
      exact run.right
  · apply (Line.clean_transfer pz (fun i => ?_)).mpr clean
    have lin := ez (t-s+1+i)
    rw [show s-1+(t-s+1+i)=t+i by omega,
      show a+j*V.p-1+(t-s+1+i)=a+j*V.p+(t-s)+i by omega] at lin
    exact lin



theorem eight_broad (hw : Primitive W) (eq : (g.v x).w = F++ten W++G)
    (inside : InsideTen (g.v x) N F.length W.length i) (wide : g.Broad x i) :
    ∃ a, EightRuns T one (g.v x) F.length W.length a (p i) ((g.v x).s i).width ∧
      (∀ j, j < 8 → Marked (nextRoots T one) (g.v x).w (p i)
        ⟨a+j*W.length,((g.v x).s i).width⟩ 30) := by
  obtain ⟨v,pv,read⟩ := ten_reads hw F G
  unfold ten at eq
  rw [←eq,←pv] at read
  have endp := inside.2.2
  rw [←pv] at endp
  obtain ⟨big,y,cur,py,run,cl⟩ := wide
  rw [←py] at cl big ⊢
  have fit := run_fit read run inside.2.1 endp
  rw [←pv]
  exact eight_marked30 read cur run inside.2.1 endp fit.1 cl

theorem NoDoor.narrow (closed : NoDoor T Y i j)
    (bar : Bar (nextRoots T one) Y.w d ⟨b,B⟩) (wide : 10*d ≤ B) :
    (Y.s i).stop + 10*d > b+B ∨ b+10*d > (Y.s j).start ∨
      (Y.s i).stop + 10*d > (Y.s j).start := by
  by_contra! room
  obtain ⟨P,r,Q,hr,pr,len,eq⟩ := Bridge.block
    (d:=(Y.s i).stop-b) (e:=0) bar (by dsimp;omega)
  dsimp only at len
  exact closed P r Q eq hr (by omega) (by rw [List.length_append,ten,length_flatten_replicate,pr];omega)

theorem NoDoor.short_pair (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (low : h ≤ d) (up : r ≤ d) (bar : Bar (nextRoots T one) Y.w d ⟨b,B⟩)
    (left : (Y.s i).start < b) (right : b < (Y.s j).start) : B < 14*d := by
  have early := lhs.order bar left
  have late := bar.order rhs right
  have wide := bar.1
  have block := closed.narrow bar (by dsimp at wide;omega)
  obtain ⟨_,z,cz,pz,run⟩ := bar
  obtain ⟨_,f,cf,pf,l⟩ := lhs
  obtain ⟨_,g,cg,pg,e⟩ := rhs
  have side := (l.ordered_overlap run cf cz left early).2.2.1
  have last := (run.ordered_overlap e cz cg right late).2.2.1
  dsimp [Span.stop] at side last block wide
  omega

theorem NoDoor.no_chain (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (first : Bar (nextRoots T one) Y.w d ⟨a,B⟩)
    (mid : Bar (nextRoots T one) Y.w d ⟨b,B⟩)
    (last : Bar (nextRoots T one) Y.w d ⟨c,B⟩)
    (left : (Y.s i).start < a) (right : c < (Y.s j).start)
    (big : 11*d ≤ B) (lo : a+10*d ≤ b) (up : b+11*d ≤ c) : False := by
  have wide : 11*d ≤ B := big
  have l := (lhs.contact first left).2
  have e := (last.contact rhs right).1
  simp only [Span.contact,Span.stop] at l e
  have block := closed.narrow mid (by omega)
  unfold Span.stop at block
  omega

namespace EightRuns
variable (run : EightRuns T one Y q s a d B)
include run

theorem space : 10*d < s := by
  have := run.wide
  have := run.step
  omega

theorem four (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (last : t+3 < 8)
    (left : (Y.s i).start < a+t*s) (right : a+(t+3)*s < (Y.s j).start) : False := by
  have sp := run.space
  apply closed.no_chain lhs rhs (run.copies t (by omega)).2.2
    (run.copies (t+1) (by omega)).2.2 (run.copies _ last).2.2 left right run.wide
  · rw [Nat.succ_mul t s];omega
  rw [Nat.succ_mul t s,Nat.add_mul t 3];omega

theorem three (closed : NoDoor T Y i j)
    (lhs : Bar (nextRoots T one) Y.w h (Y.s i)) (rhs : Bar (nextRoots T one) Y.w r (Y.s j))
    (last : t+2 < 8) (long : 18*d < B)
    (left : (Y.s i).start < a+t*s) (right : a+(t+2)*s < (Y.s j).start) : False := by
  have sp := run.step
  apply closed.no_chain lhs rhs (run.copies t (by omega)).2.2
    (run.copies (t+1) (by omega)).2.2 (run.copies _ last).2.2 left right run.wide
  · rw [Nat.succ_mul t s];omega
  rw [Nat.succ_mul t s,Nat.add_mul t 2];omega

end EightRuns
end Burnside253.Paths.Track

