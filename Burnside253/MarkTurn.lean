-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MarkScan
import Burnside253.Turn

/-! Finite enumeration of all directed insertion targets of a word in
a bounded strip. The initial phase is read from the actual word. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
variable {m n k c q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m)
  {A B L U R a Z : Wd m} {u : Mark (Fin m × Bool)}

/-- Replace the actual occurrence with the inverse complement. -/
def turnAt (A : Wd m) (u : Mark (Fin m × Bool)) : Wd m :=
  let b := Scan.block A u.start u.line.p
  let tail := (List.replicate n b).flatten.drop u.width
  T.can k (A.take u.start ++ FreeGroup.invRev tail ++ A.drop u.stop)

theorem turnAt_eq (hn : 1 ≤ n) (eq : A = L++U++R)
    (st : u.start = L.length) (sp : u.stop = L.length+U.length)
    (per : u.line.p = a.length) (len : a.length ≤ U.length)
    (whole : U++Z = (List.replicate n a).flatten) :
    turnAt T A u = T.can k (L++FreeGroup.invRev Z++R) := by
  have pre : a <+: U := by
    have first : a <+: (List.replicate n a).flatten := by
      simpa using S41.pow_prefix_pow a hn
    exact List.prefix_of_prefix_length_le first ⟨Z,whole⟩ len
  have block : Scan.block A u.start u.line.p = a := by
    obtain ⟨Y,ey⟩ := pre
    rw [Scan.block,st,per,eq,← ey,List.append_assoc,List.drop_left,
      List.append_assoc,List.take_left]
  have width : u.width = U.length := by unfold Mark.width; omega
  have left : A.take u.start = L := by rw [st,eq,List.append_assoc,List.take_left]
  have right : A.drop u.stop = R := by rw [sp,eq,← List.length_append,List.drop_left]
  dsimp only [turnAt]
  rw [block,width,← whole,List.drop_left,left,right]

theorem turnAt_full (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hq : q ≤ n) (ha : Strip T E q A)
    (hit : u ∈ selected T hn A) (long : (n-c)*u.line.p ≤ 2*u.width) :
    FullTurn T E c A (turnAt T A u) := by
  obtain ⟨L,U,R,a,eq,st,sp,wid,root,per,frac,occ,len⟩ :=
    literal (nextRoots_ctx T E hn sel) hit
  have ra := (at_root sel hn).mp root
  obtain ⟨j,N,pre⟩ := S44b.frac_prefix_rot ra.prim.length_pos frac
  have fit := ha.2 a (by rw [← nextRoots_eq T E hn sel];exact ra)
    U ⟨L,R,eq.symm⟩ frac
  have p : U <+: (List.replicate n (a.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    rw [Nat.add_mul] at fit
    have := Nat.mul_le_mul_right a.length hq
    omega
  obtain ⟨Z,hz⟩ := p
  have size := List.length_rotate a j
  exact ⟨L,U,R,_,Z,eq,ra.rotate hn le_rfl j,occ,hz,
    by rw [size,per,wid];exact long,
    (turnAt_eq T hn eq st.symm sp.symm (by rw [size,per]) (by omega) hz).symm⟩

theorem full_at_mark (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hc : c+106 ≤ n) (turn : FullTurn T E c A B) :
    ∃ u ∈ selected T hn A, (n-c)*u.line.p ≤ 2*u.width ∧ turnAt T A u = B := by
  obtain ⟨L,U,R,a,Z,eq,ra,occ,hz,len,out⟩ := turn
  have long : 52*a.length ≤ U.length := by
    have := Nat.mul_le_mul_right a.length (show 106 ≤ n-c by omega)
    omega
  obtain ⟨u,⟨hu,st,sp,per⟩,_⟩ := of_maxOcc (nextRoots_ctx T E hn sel)
    eq occ ((at_root sel hn).mpr ra) ⟨n,[],Z,by rw [List.nil_append,hz]⟩ long
  refine ⟨u,hu,?_,(turnAt_eq T hn eq st sp per (by omega) hz).trans out⟩
  rw [per,show u.width = U.length by unfold Mark.width; omega]
  exact len

noncomputable def targets (hn : 1 ≤ n) (c : ℕ) (A : Wd m) : List (Wd m) :=
  ((selected T hn A).filter fun u => decide ((n-c)*u.line.p ≤ 2*u.width)).map (turnAt T A)

theorem mem_targets (hn : 1 ≤ n) (sel : E.Rel = Selection.nextRel T k)
    (hq : q ≤ n) (hc : c+106 ≤ n) (ha : Strip T E q A) :
    B ∈ targets T hn c A ↔ Insertion T c A B := by
  simp only [targets,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨u,⟨hit,long⟩,rfl⟩
    exact forget (turnAt_full T E hn sel hq ha hit long)
  · intro ins
    obtain ⟨u,hu,long,eq⟩ := full_at_mark T E hn sel hc (realize sel (by omega) hq ha ins)
    exact ⟨u,⟨hu,long⟩,eq⟩

theorem targets_size (hn : 1 ≤ n) (c : ℕ) (A : Wd m) :
    38*(targets T hn c A).length ≤ A.length := by
  rw [targets,List.length_map]
  exact (Nat.mul_le_mul_left 38 (List.length_filter_le _ _)).trans (size _ _)

end Burnside253.Marks
