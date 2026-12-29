-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Last

/-! Fine–Wilf at the actual phases of two selected streams. -/
namespace Burnside253.Geometry
open BurnsideOdd Burnside253.Paths Burnside253.Windows

variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {hn : 1 ≤ n}
    {x y : Line (Fin m × Bool)} {s u : ℕ}

theorem next_phase (hx : (nextRoots T hn).family.current x) (s : ℕ) :
    ∃ a, Selection.Root T k a ∧ a.length = x.p ∧
      ∀ i, pw a i = some (x.letter (s+i)) := by
  obtain ⟨b,hb,r,rfl⟩ := hx
  change Selection.Root T k b at hb
  refine ⟨b.rotate (r+s),hb.rotate hn le_rfl _,List.length_rotate _ _,?_⟩
  intro i
  rw [Sec72.pw_rotate,lineOf_pw,show i+(r+s) = r+(s+i) by omega]

theorem next_common_prefix (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u) :
    ∃ a b c : Wd m, Selection.Root T k a ∧ Selection.Root T k b ∧ a ≠ b ∧
      a.length = x.p ∧ b.length = y.p ∧ c.length = u ∧
      c <+: (List.replicate c.length a).flatten ∧
      c <+: (List.replicate c.length b).flatten := by
  obtain ⟨a,ha,la,pa⟩ := next_phase hx s
  obtain ⟨b,hb,lb,pb⟩ := next_phase hy s
  let c := (List.range u).map (fun i => x.letter (s+i))
  have lc : c.length = u := by simp [c]
  have atc (i : ℕ) (hi : i < c.length) : c[i]? = some (x.letter (s+i)) := by
    rw [List.getElem?_eq_getElem hi]
    simp [c]
  refine ⟨a,b,c,ha,hb,?_,la,lb,lc,?_,?_⟩
  · rintro rfl
    apply ne
    apply eq_of_tail (s:=s)
    intro i hi
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact Option.some.inj ((pa d).symm.trans (pb d))
  · exact prefix_pow_of_letters ha.prim.length_pos (fun i hi => (atc i hi).trans (pa i).symm)
  · apply prefix_pow_of_letters hb.prim.length_pos
    intro i hi
    rw [atc i hi,pb,h _ (by omega) (by omega)]

theorem next_overlap (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u) :
    u + Nat.gcd x.p y.p < x.p+y.p := by
  obtain ⟨a,b,c,ha,hb,diff,la,lb,lc,pa,pb⟩ := next_common_prefix hx hy ne h
  rw [← la,← lb,← lc]
  rcases le_total a.length b.length with le|le
  · have := (Selection.same_overlap ha hb diff le pa pb).2
    omega
  · have := (Selection.same_overlap hb ha diff.symm le pb pa).2
    rw [Nat.gcd_comm]
    omega

theorem next_overlap_letters (hx : (nextRoots T hn).family.current x)
    (hy : (nextRoots T hn).family.current y) (ne : x ≠ y) (h : Match x y s u)
    (le : x.p ≤ y.p) :
    u + min 2 (x.p-1) < 11*x.p := by
  obtain ⟨a,b,c,ha,hb,diff,la,lb,lc,pa,pb⟩ := next_common_prefix hx hy ne h
  rw [← la,← lc]
  exact Selection.same_overlap_letters ha hb diff (by omega) pa pb

end Burnside253.Geometry
