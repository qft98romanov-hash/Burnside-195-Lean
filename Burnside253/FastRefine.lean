import Burnside253.FastJoint

namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
open Cube (patch)
variable {m n k N i j : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O}

theorem Records.allow_small (h : Records g A) (hi : live A i) (d : Bool)
    (hd : Incoming.allow A n zero i d true = true) :
    On N (next i d) ∧ p (next i d) ≤ p i := by
  have hs : ¬silent A i d := by intro hs;simp [Incoming.allow,hs] at hd
  have hj : live A (next i d) := by by_contra no; exact hs (.inl no)
  refine ⟨h.isOn.mp hj,?_⟩
  rw [←h.period _ hi,←h.period _ hj]
  by_contra! lt
  simp [Incoming.allow,hs,lt,zero] at hd

theorem Cube.joint_width (g : Cube T (withRoots T) hn N p O) (hi : On N i)
    (wide : 52*p i ≤ (O.s i).width) (more : j*p i+p i ≤ (O.s i).width)
    (sl : On N (i-1) ∧ p (i-1) ≤ p i) (sr : On N (i+1) ∧ p (i+1) ≤ p i) :
    j*p i < g.w (patch i true false true) i + 22*p i := by
  rw [← g.start] at wide more
  have old := (g.valid zero).toOrdered
  have left := old.bar _ sl.1
  have middle := old.bar _ hi
  have right := old.bar _ sr.1
  have lt : i-1<i := by have := hi.1;omega
  have early := old.lt _ _ sl.1 hi lt
  have late := old.lt _ _ hi sr.1 (by omega)
  have joint := left.small_contacts middle right early late sl.2 sr.2 more
  have a := left.smaller_contact middle early
  have b := middle.smaller_contact right late
  have l := g.next sl.1 (x:=zero) rfl
  have r := g.next sr.1 (x:=zero) rfl
  have u := l.side.loss_right g.rules.selected middle ((g.valid _).bar _ hi)
    (Front.same (l.right i hi lt)) (by omega)
  have v := r.side.loss_left g.rules.selected middle ((g.valid _).bar _ hi)
    (r.left i hi (by omega)).same (by omega)
  have add := g.additive hi false
  unfold w at add ⊢
  rw [←updL hi false false false true,←updR i false false false true,base_patch] at add
  omega


theorem Records.near_width (h : Records g A) (fixed : Incoming.solve A n = zero)
    (hi : On N i) (wide : 52*p i ≤ (O.s i).width) (more : j*p i+p i ≤ (O.s i).width) :
    j*p i < ((g.v (Function.update zero i true)).s i).width + 22*p i := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  obtain ⟨a,b,best⟩ := v.best li
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  have l : i-1 ≠ i := by have := hi.1;omega
  have htrue := h.length_at li (Function.update zero i true)
  simp only [Sweep.len,site,↓reduceIte,Function.update_self, Function.update_of_ne l, Function.update_of_ne
    (show i+1 ≠ i by omega)] at htrue
  change (entry A i).F false true false = _ at htrue
  have width : (entry A i).F false false false = ((O.s i).width:ℤ) := by
    rw [← g.start];exact h.length_at li zero
  rw [fixed] at lo
  simp only [site,↓reduceIte,zero,h.period _ li] at lo
  have gap : j*p i ≤ 109*p i ∨ 110*p i ≤ j*p i := by
    rcases le_or_gt j 109 with small|large
    · exact .inl (Nat.mul_le_mul_right _ small)
    exact .inr (Nat.mul_le_mul_right _ large)
  have left := best.left
  have right := best.right
  by_cases ha : a = false
  · subst a
    have cheap := v.cheap li (act true) (.inr right) false false
    change (entry A i).F false false false < (entry A i).F false false b + 12*(entry A i).p at cheap
    rw [h.period _ li] at cheap
    omega
  by_cases hb : b = false
  · subst b
    have cheap := v.cheap li (act false) (.inr left) false false
    change (entry A i).F false false false < (entry A i).F a false false + 12*(entry A i).p at cheap
    rw [h.period _ li] at cheap
    omega
  have ta : a = true := by cases a <;> simp_all
  have tb : b = true := by cases b <;> simp_all
  subst a b
  rw [fixed] at left right
  have joint := g.joint_width hi wide more (h.allow_small li false left) (h.allow_small li true right)
  rw [h.reading _ li] at lo
  omega

theorem Records.fixed_half (h : Records g A) (fixed : Incoming.solve A n = zero)
    (hi : On N i) (large : 52 ≤ j) (size : n+25 ≤ j+j)
    (total : (O.s i).width + ((g.v (Function.update zero i true)).s i).width ≤ n*p i + 4*p i) :
    (O.s i).width < (j+1)*p i := by
  by_contra! high
  have big := Nat.mul_le_mul_right (p i) large
  have bd := Nat.mul_le_mul_right (p i) size
  rw [Nat.add_mul, Nat.add_mul] at bd
  rw [Nat.succ_mul] at high
  have := h.near_width fixed hi (by omega) high
  omega
end Burnside253.Paths.Track
