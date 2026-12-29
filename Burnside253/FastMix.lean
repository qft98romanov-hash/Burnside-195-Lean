-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.JoinBase49
import Burnside253.FastBase
import Burnside253.ExtraSixCompare

/-! An auxiliary invariant for the top level only. A witness for ten copies
allows splicing on six copies, without changing the rank definition. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action Track
open FreeGroup (invRev)
open Burnside253.Step (withRoots)
open Descending (Chain live entry)
open Decided (fixedWords)
variable {m n k N M i d : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {O : Config m} {p : ℕ → ℕ}
    {X Y Z L R P Q a U : Wd m} {A B : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem ChartOf.input (c : ChartOf T X A) (one : 1 ≤ n) (lb : 144 ≤ n) :
    Flexible T one X := by
  obtain ⟨g,ix,h,tg⟩ := c
  exact (Computed.make g ix h tg).input lb

theorem Splice6.chart (mix : Splice6 T) (ha : NewFree T a) (h : 195 ≤ n)
    (old : Z ∈ T.Can k) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T) (hy : joinAt a 6 P Q ∈ fixedWords T) :
    ∃ C, ChartOf T (joinAt a 6 L Q) C := by
  have x := TailChart.fixed_strip (by omega) hx
  have y := TailChart.fixed_strip (by omega) hy
  have test (L R : Wd m) := splice_fit_iff (T:=T) (D:=withRoots T) (L:=L) (R:=R)
    (by omega : 1 ≤ n) rfl ha.1 ha.2.2 old sub (M:=3) (N:=6) le_rfl (by decide) (q:=n+44)
  apply ChartOf.of_band (by omega)
  have fresh : Selection.Fresh T k a := by
    intro j hj
    rw [← setData_rel_of_le T (withRoots T) hj]
    exact ha.2.2 j (by omega)
  apply widen (p:=44) _ (by omega)
  exact ⟨mix.get ha.1 ha.2.1 fresh old sub x.1 y.1,(test L Q).mpr
    ⟨((test L R).mp x.2).1,((test P Q).mp y.2).2⟩⟩


theorem mix_left [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (h : Records g A) (ix : Index (nextRoots T hn) N p O)
    (front : ∀ d, Forward ix d) (tg : ∀ j, live A j → (entry A j).tie = g.priority listCode j)
    (bound : 195 ≤ n) (ha : NewFree T a) (old : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T)
    (ex : O.w = joinAt a 6 L Q) (hi : On N i)
    (short : (O.s i).start+(O.s i).stop ≤ 2*L.length+6*a.length) :
    Incoming.step A n zero i = false := by
  have can := (TailChart.fixed_strip (by omega) old).1
  obtain ⟨P,U,eq⟩ := sub
  have sub' : ten a <:+: Z := ⟨P,U,eq⟩
  have ext : joinAt a 6 P ((List.replicate 4 a).flatten++U) ∈ fixedWords T := by
    rw [joinAt,← List.append_assoc,List.append_assoc P,← flatten_replicate_add]
    simpa only [ten,List.append_assoc,show 6+4=10 by decide,← eq] using old
  obtain ⟨C,c⟩ := mix.chart ha bound can sub' hx ext
  have full : ChartOf T (joinAt a 10 L U) C := by
    rw [joinAt,show 10=6+4 by decide,flatten_replicate_add]
    simpa only [joinAt,List.append_assoc] using c
  obtain ⟨_,_,_,B,_,iy,ey,hf,tf,dest,ok⟩ := front_fixed hn hx
  obtain ⟨_,_,_,_,_,iz,ez,he,te,aux⟩ := flex_front (by omega) (full.input hn (by omega))
  obtain ⟨same,hb⟩ := h.compare_six hf he ix iy iz aux front dest ex ey ez hi short
    (by omega) ha can sub' tg tf te
  exact same.trans (ok i hb)

theorem Splice6.fixed [Burnside253.Paths.Hub.Stable T] (mix : Splice6 T) (bound : 195 ≤ n) (ha : NewFree T a)
    (old : Z ∈ fixedWords T) (sub : ten a <:+: Z)
    (hx : joinAt a 6 L R ∈ fixedWords T) (hy : joinAt a 6 P Q ∈ fixedWords T) :
    joinAt a 6 L Q ∈ fixedWords T := by
  obtain ⟨C,c⟩ := mix.chart ha bound (TailChart.fixed_strip (by omega) old).1 sub hx hy
  have inp := c.input (by omega : 1 ≤ n) (by omega)
  obtain ⟨N,p,O,A,g,ix,ex,h,tg,front⟩ := flex_front (by omega) inp
  obtain ⟨M,q,Y,B,f,iy,ey,hf,tf,dest⟩ := flex_front (by omega) inp.inv
  obtain ⟨r,J,H,e,base,iz,he,te⟩ := f.reversed_chart iy (by omega)
  have word : O.w = J.w := by rw [base.word,ey,FreeGroup.invRev_invRev,ex]
  rw [←ex]
  apply h.shared_decision he ix iz word tg te
  intro i j hi hj same
  rcases le_or_gt ((O.s i).start+(O.s i).stop) (2*L.length+6*a.length) with short|late
  · exact .inl (mix_left mix h ix front tg bound ha old sub hx ex hi short)
  right
  have rev := ha.rev (by omega)
  have ok := fixed_rev227 bound hy
  rw [rev_join] at ok
  have old' := fixed_rev227 bound old
  have sub' : ten (invRev a) <:+: invRev Z := by
    obtain ⟨P',Q',v⟩ := sub
    refine ⟨invRev Q', invRev P', ?_⟩
    rw [← v]
    simp only [ten, FreeGroup.invRev_append,S41.invRev_pow,List.append_assoc]
  have ez := ey.trans (rev_join a L Q 6)
  have eq : M+1-(M+1-j) = j := by have := hj.2;omega
  have step := hf.reflect_step he base tf te hj.reverse
  rw [eq] at step
  rw [step]
  apply mix_left mix hf iy dest tf bound rev old' sub' ok ez hj.reverse
  have bd := (iy.bar hj.reverse).bound
  have st := base.start hj.reverse
  have en := base.stop hj.reverse bd
  rw [eq] at st en
  rw [same,st,en] at late
  simp only [ey,FreeGroup.invRev_length,joinAt,List.length_append,length_flatten_replicate] at bd late ⊢
  have order : (Y.s (M+1-j)).start ≤ (Y.s (M+1-j)).stop := by unfold Square.Span.stop;omega
  omega

#print axioms Splice6.fixed
end Burnside253.Paths.Hub
