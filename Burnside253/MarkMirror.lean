-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.MarkTables
import Burnside253.IncomingMirror

/-! Reflection on actual marks, and the induced action on frames and
the incoming-period selector. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry
open Descending (reflect reflectEntry revIndex)
open Incoming (Valid solve)
variable {m n k : ℕ}
variable {D : Roots (Fin m × Bool)} {C : RankCtx (Fin m × Bool)} {A : Wd m} {u v : Mark (Fin m × Bool)}

def Closed (D : Roots (Fin m × Bool)) : Prop := ∀ b ∈ D.set, FreeGroup.invRev b ∈ D.set

def Opp (N : ℕ) (u v : Mark (Fin m × Bool)) : Prop :=
  v.start + u.stop = N ∧ v.stop + u.start = N ∧ v.line.p = u.line.p

theorem Opp.width {N : ℕ} (h : Opp N u v) : v.width = u.width := by
  unfold Opp at h
  unfold Mark.width
  omega

theorem next_closed (T : TowerFull m n 10 0 (k : ℕ∞)) (hn : 1 ≤ n) :
    Closed (nextRoots T hn) := fun _ hb => hb.inverse le_rfl

theorem rich_mirror {x y : Line (Fin m × Bool)} {s t i j : ℕ}
    (left : Reads A x s t) (right : Reads (FreeGroup.invRev A) y i j)
    (p : y.p = x.p) (lo : i+t ≤ A.length) (hi : A.length ≤ j+s)
    (rich : x.rich s t) : y.rich i j := by
  obtain ⟨a,l,r,clean⟩ := rich
  have bound := left.bound
  have pp := x.pos
  let b := A.length - a - 47*x.p
  have eb : b+a+47*x.p=A.length := by unfold b;omega
  refine ⟨b,by omega,by omega,(y.clean_mul b 46).mp ?_⟩
  let c := b+46*y.p
  have eq (k : ℕ) (hk : k < x.p) :
      y.letter (c+k) = ((x.letter (a+(x.p-1-k))).1, !(x.letter (a+(x.p-1-k))).2) := by
    unfold c
    have h := right.at_pos (b+46*y.p+k) (by omega) (by omega)
    unfold FreeGroup.invRev at h
    rw [List.getElem?_reverse (by rw [List.length_map];omega),List.getElem?_map,List.length_map,
      show A.length-1-(b+46*y.p+k)=a+(x.p-1-k) by omega,
      left.at_pos _ (by omega) (by omega)] at h
    exact (Option.some.inj h).symm
  intro d hd sd bad
  apply clean d hd (by omega)
  intro k hk
  have h := bad (d-1-k) (by omega)
  change y.letter (c+y.p+(d-1-k)-d) = y.letter (c+(d-1-k)) at h
  rw [show c+y.p+(d-1-k)-d=c+(x.p-1-k) by omega,eq _ (by omega),eq _ (by omega),
    show a+(x.p-1-(x.p-1-k))=a+k by omega,show a+(x.p-1-(d-1-k))=a+x.p+k-d by omega] at h
  simpa only [Bool.not_not,Prod.mk.eta] using
    (congrArg (fun g : Fin m × Bool => (g.1,!g.2)) h).symm

/-- Close the inverse interval to a maximal reading. -/
private theorem mirror_cover (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    ∃ v ∈ all D.family (FreeGroup.invRev A), v.start+u.stop ≤ A.length ∧
      A.length ≤ v.stop+u.start ∧ v.line.p = u.line.p := by
  obtain ⟨L,M,R,b,e,st,sp,_,hb,per,frac,_,len⟩ := literal eqRoots hu
  rw [← eqRoots] at hb
  have back : FreeGroup.invRev A = FreeGroup.invRev R ++ FreeGroup.invRev M ++ FreeGroup.invRev L := by
    rw [e,FreeGroup.invRev_append,FreeGroup.invRev_append,List.append_assoc]
  have root := inv b hb
  obtain ⟨r,h⟩ := (frac_iff (D.primitive _ root) (FreeGroup.invRev R) (FreeGroup.invRev M)
    (FreeGroup.invRev L)).mp (fracPower_invRev frac)
  rw [← back] at h
  obtain ⟨l,t,hl,ht,run⟩ := Windows.maximal h
  have size := congrArg List.length e
  simp only [List.length_append,FreeGroup.invRev_length] at size hl ht
  have p : (lineOf (FreeGroup.invRev b) (D.primitive _ root) r).p = u.line.p := by
    change (FreeGroup.invRev b).length = _
    rw [FreeGroup.invRev_length,per]
  have lo : l+u.stop ≤ A.length := by omega
  have hi : A.length ≤ t+u.start := by omega
  have good := mem_iff.mp hu
  exact ⟨⟨_,l,t⟩,mem_iff.mpr ⟨⟨_,root,r,rfl⟩,run,rich_mirror good.run.toReads run.toReads p lo hi
    good.rich⟩,lo,hi,p⟩

/-- Closing in both directions forces equality by noncontainment. -/
theorem exists_mirror (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    ∃ v ∈ all D.family (FreeGroup.invRev A), Opp A.length u v := by
  obtain ⟨v,hv,lo,hi,p⟩ := mirror_cover eqRoots inv hu
  obtain ⟨z,hz,lo',hi',_⟩ := mirror_cover eqRoots inv hv
  rw [FreeGroup.invRev_invRev] at hz
  rw [FreeGroup.invRev_length] at lo' hi'
  have e := (mem_iff.mp hu).covered (mem_iff.mp hz) (by omega) (by omega)
  subst z
  exact ⟨v,hv,by unfold Opp;omega⟩

open Classical in
noncomputable def mirror (D : Roots (Fin m × Bool)) (A : Wd m) (u : Mark (Fin m × Bool)) : Mark (Fin m × Bool) :=
  if h : ∃ v ∈ all D.family (FreeGroup.invRev A), Opp A.length u v then h.choose else u

theorem mirror_spec (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) :
    mirror D A u ∈ all D.family (FreeGroup.invRev A) ∧ Opp A.length u (mirror D A u) := by
  have h := exists_mirror eqRoots inv hu
  unfold mirror
  rw [dite_eq_left h]
  exact h.choose_spec

theorem mirror_twice (eqRoots : D.set = C.Root) (inv : Closed D)
    (hu : u ∈ all D.family A) : mirror D (FreeGroup.invRev A) (mirror D A u) = u := by
  obtain ⟨hv,l,_,_⟩ := mirror_spec eqRoots inv hu
  obtain ⟨hz,l',_,_⟩ := mirror_spec eqRoots inv hv
  rw [FreeGroup.invRev_invRev] at hz
  rw [FreeGroup.invRev_length] at l'
  have r := (mirror_spec eqRoots inv hu).2.2.1
  exact (mem_iff.mp hz).start_inj (mem_iff.mp hu) (by omega)

/-- Equality of the full lists, with the actual inverse marks in
reverse order. In particular there are no extra inverse occurrences. -/
theorem mirror_list (eqRoots : D.set = C.Root) (inv : Closed D) (A : Wd m) :
    all D.family (FreeGroup.invRev A) = (all D.family A).reverse.map (mirror D A) := by
  have left : (all D.family (FreeGroup.invRev A)).Pairwise (fun u v => u.start < v.start) :=
    (ordered _ _).imp And.left
  have right : ((all D.family A).reverse.map (mirror D A)).Pairwise
      (fun u v => u.start < v.start) := by
    rw [List.pairwise_map,List.pairwise_reverse]
    apply (ordered _ _).imp_of_mem
    intro u v hu hv lt
    have a := (mirror_spec eqRoots inv hu).2.1
    have b := (mirror_spec eqRoots inv hv).2.1
    omega
  apply List.Perm.eq_of_pairwise (le := fun u v => u.start < v.start)
    (by intro x y _ _ l r; omega) left right
  have nd := List.nodup_iff_pairwise_ne.mpr (right.imp (by
    intro x y lt e
    subst y
    exact (Nat.lt_irrefl _) lt))
  apply (List.perm_ext_iff_of_nodup (nodup _ _) nd).mpr
  intro v
  rw [List.mem_map]
  constructor
  · intro hv
    have hu := (mirror_spec eqRoots inv hv).1
    have eq := mirror_twice eqRoots inv hv
    rw [FreeGroup.invRev_invRev] at hu eq
    exact ⟨_,List.mem_reverse.mpr hu,eq⟩
  · rintro ⟨u,hu,rfl⟩
    exact (mirror_spec eqRoots inv (List.mem_reverse.mp hu)).1

/-- Coordinates reflected about the interval, shifting both coordinates
by the full relation length when the central bit is one. -/
def Frame.reversed (t : Frame) (n : ℕ) (v : Mark (Fin m × Bool)) : Frame where
  leftSelf := (v.width:ℤ) - (n:ℤ)*v.line.p - t.rightSelf
  rightSelf := (v.width:ℤ) - (n:ℤ)*v.line.p - t.leftSelf
  leftNeighbour s := (v.width:ℤ) - (if s then (n:ℤ)*v.line.p else 0) - t.rightNeighbour s
  rightNeighbour s := (v.width:ℤ) - (if s then (n:ℤ)*v.line.p else 0) - t.leftNeighbour s
  tie L R := t.tie R L
  tag l s b := t.tag b s l
  bonus := t.bonus

theorem Frame.reversed_cell (t : Frame) (n : ℕ) {N : ℕ} (opp : Opp N u v) :
    (t.reversed n v).cell v = reflectEntry (t.cell u) := by
  have p := opp.2.2
  have size := opp.width
  have eq : (t.reversed n v).F v = (fun l s b => t.F u b s l) := by
    funext l s b
    cases l <;> cases s <;> cases b <;>
      simp [F,left,right,reversed,size,p]
  unfold cell reflectEntry
  simp only [p,eq]
  rfl

noncomputable def mirrorFrames (n : ℕ) (D : Roots (Fin m × Bool)) (A : Wd m)
    (f : Mark (Fin m × Bool) → Frame) (v : Mark (Fin m × Bool)) : Frame :=
  (f (mirror D (FreeGroup.invRev A) v)).reversed n v

theorem mirror_chain (eqRoots : D.set = C.Root) (inv : Closed D) (n : ℕ) (A : Wd m)
    (f : Mark (Fin m × Bool) → Frame) :
    chain D (FreeGroup.invRev A) (mirrorFrames n D A f) = reflect (chain D A f) := by
  unfold chain reflect
  rw [mirror_list eqRoots inv,← List.map_reverse,List.map_map,List.map_map]
  apply List.map_congr_left
  intro u hu
  have hit := List.mem_reverse.mp hu
  simp only [Function.comp_apply,mirrorFrames,mirror_twice eqRoots inv hit]
  exact Frame.reversed_cell _ _ (mirror_spec eqRoots inv hit).2

/-- The finite selector at every actual mark of the inverse word.
To apply this to an independently specified family one must also show
that its coordinates and local tie priorities transform as here. -/
theorem mirror_solve (eqRoots : D.set = C.Root) (inv : Closed D)
    {f : Mark (Fin m × Bool) → Frame} (h : Valid (chain D A f) n) (i : ℕ) :
    solve (chain D (FreeGroup.invRev A) (mirrorFrames n D A f)) n i =
      solve (chain D A f) n (revIndex (chain D A f) i) := by
  rw [mirror_chain eqRoots inv]
  exact h.reflect_solve i

/-- Use the first mark of the input word to test the *left* end.
The empty-list case is vacuous. -/
theorem pre_selected (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m) (hn : 128 ≤ n)
    (sel : E.Rel = Selection.nextRel T k) (hA : Strip T E 83 A)
    (bound : ∀ v, (Marks.selected T (by omega) A).head? = some v →
      2*v.width ≤ (n+62)*v.line.p) (x : Fin m × Bool) :
    Strip T E 83 (T.can k (x::A)) := by
  apply pre_last T E hn sel hA
  apply last_of_list
  intro v hv
  have eq := nextRoots_ctx T E (by omega) sel
  have inv := next_closed T (by omega)
  rw [mirror_list eq inv,List.getLast?_map,List.getLast?_reverse] at hv
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hv
  have mem : u ∈ all (nextRoots T (by omega)).family A := by
    obtain ⟨tail,out⟩ := List.head?_eq_some_iff.mp hu
    rw [out]
    simp
  have opp := (mirror_spec eq inv mem).2
  rw [opp.width,opp.2.2]
  exact bound u hu

end Burnside253.Marks
