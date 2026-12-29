-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Marks

/-! A short suffix replacement affects at most the last mark of each
list. If present on both sides, it has the same phased line and start. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
variable {α : Type} {S : Family α} {w : List α} {m n k : ℕ}

def before (c : ℕ) (xs : List (Mark α)) := xs.filter (fun u => decide (u.stop < c))
def touching (c : ℕ) (xs : List (Mark α)) := xs.filter (fun u => !decide (u.stop < c))

theorem partition (S : Family α) (w : List α) (c : ℕ) :
    all S w = before c (all S w) ++ touching c (all S w) := by
  have h : (all S w).Pairwise (fun u v => u.stop < v.stop) := (ordered _ _).imp And.right
  symm
  apply List.Perm.eq_of_pairwise (le := fun u v => u.stop < v.stop)
    (by intro _ _ _ _ l r; omega) _ h (List.filter_append_perm _ _)
  refine List.pairwise_append.mpr ⟨h.filter _,h.filter _,?_⟩
  intro u hu v hv
  simp only [List.mem_filter,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at hu hv
  omega

theorem before_eq (S : Family α) (P U V : List α) :
    before P.length (all S (P++U)) = before P.length (all S (P++V)) := by
  have mv (U V : List α) (u : Mark α) (hit : u ∈ before P.length (all S (P++U))) :
      u ∈ before P.length (all S (P++V)) := by
    simp only [before,List.mem_filter,decide_eq_true_eq,mem_iff] at hit ⊢
    have same : SamePrefix (P++U) (P++V) P.length := by
      intro j hj
      rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
    exact ⟨⟨hit.1.current,hit.1.run.copy same hit.2 (by simp),hit.1.rich⟩,hit.2⟩
  have sorted (U : List α) :
      (before P.length (all S (P++U))).Pairwise (fun u v => u.start < v.start) :=
    ((ordered S _).imp And.left).filter _
  have nd (U : List α) : (before P.length (all S (P++U))).Nodup :=
    (nodup _ _).filter _
  exact List.Perm.eq_of_pairwise (le := fun u v => u.start < v.start)
    (by intro _ _ _ _ l r; omega) (sorted _) (sorted _)
    ((List.perm_ext_iff_of_nodup (nd _) (nd _)).mpr (fun u => ⟨mv _ _ u,mv _ _ u⟩))

variable {D : Roots (Fin m × Bool)} {P U V : Wd m} {u v : Mark (Fin m × Bool)}

theorem reach (short : Fits D.set 20 U)
    (hit : u ∈ touching P.length (all D.family (P++U))) :
    Good D.family (P++U) u ∧ u.start+37*u.line.p ≤ P.length ∧
    P.length ≤ u.stop ∧ u.stop ≤ P.length+10*u.line.p := by
  simp only [touching,List.mem_filter,mem_iff,Bool.not_eq_true',decide_eq_false_iff_not] at hit
  have := tail_bound short _ _ _ hit.1.current hit.1.run
  have := hit.1.long
  have := u.line.pos
  exact ⟨hit.1,by omega,by omega,by omega⟩

theorem touching_size (P : Wd m) (short : Fits D.set 20 U) :
    (touching P.length (all D.family (P++U))).length ≤ 1 := by
  have no : (touching P.length (all D.family (P++U))).Pairwise (fun _ _ => False) := by
    have h : (touching P.length (all D.family (P++U))).Pairwise
        (fun u v => u.start < v.start ∧ u.stop < v.stop) := (ordered _ _).filter _
    apply h.imp_of_mem
    intro u v hu hv lt
    have a := reach short hu
    have b := reach short hv
    have := (a.1.overlap b.1 lt.1).2
    omega
  by_contra! bad
  exact no.rel_getElem_of_lt (i := 0) (j := 1) (by omega) (by omega) (by decide)

theorem same_at_cut (old : Fits D.set 20 U) (new : Fits D.set 20 V)
    (hu : u ∈ touching P.length (all D.family (P++U)))
    (hv : v ∈ touching P.length (all D.family (P++V))) :
    u.line = v.line ∧ u.start = v.start ∧
    u.stop ≤ v.stop+10*u.line.p ∧ v.stop ≤ u.stop+10*u.line.p := by
  obtain ⟨gu,lu,cu,ru⟩ := reach old hu
  obtain ⟨gv,lv,cv,rv⟩ := reach new hv
  have same : SamePrefix (P++U) (P++V) P.length := by
    intro j hj
    rw [List.getElem?_append_left hj,List.getElem?_append_left hj]
  have pu := u.line.pos
  have pv := v.line.pos
  have rd : Reads (P++V) u.line u.start P.length :=
    (gu.run.restrict le_rfl (by omega) cu).copy same le_rfl (by simp)
  have a : u.line = v.line := by
    by_contra ne
    have mt := rd.common gv.run.toReads (le_max_left _ v.start) (le_max_right u.start _) le_rfl cv
    have := (Geometry.overlap gu.current gv.current ne mt).1
    have := (Geometry.overlap gv.current gu.current (Ne.symm ne) mt.symm).1
    omega
  have eq := congrArg Line.p a
  refine ⟨a,?_,by omega,by omega⟩
  rcases lt_trichotomy u.start v.start with l | e | r
  · have m := rd.at_pos (v.start-1) (by omega) (by omega)
    rw [a] at m
    exact (gv.run.left _ (by omega) m).elim
  · exact e
  · have m := gv.run.at_pos (u.start-1) (by omega) (by omega)
    rw [← a,← same _ (by omega)] at m
    exact (gu.run.left _ (by omega) m).elim

/-- Common prefix of actual lists after adjoining one letter. -/
theorem post_prefix (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m) (hn : 110 ≤ n)
    (sel : E.Rel = Selection.nextRel T k) {A : Wd m} (hA : A ∈ T.Can k)
    (x : Fin m × Bool) :
    ∃ F X Y, selected T (by omega) A = F++X ∧
      selected T (by omega) (T.can k (A++[x])) = F++Y ∧
      X.length ≤ 1 ∧ Y.length ≤ 1 ∧
      ∀ u ∈ X, ∀ v ∈ Y, u.line = v.line ∧ u.start = v.start ∧
        u.stop ≤ v.stop+10*u.line.p ∧ v.stop ≤ u.stop+10*u.line.p := by
  obtain ⟨P,U,V,a,b,hu,hv⟩ := tails T E hn sel hA x
  rw [← nextRoots_eq T E (by omega) sel] at hu hv
  unfold selected
  rw [b,a]
  refine ⟨_,_,_,partition _ _ P.length,?_,touching_size P hu,touching_size P hv,
    fun _ h _ g => same_at_cut hu hv h g⟩
  rw [before_eq _ P U V]
  exact partition _ _ _

end Burnside253.Marks
