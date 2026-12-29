-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.Last
import Burnside253.Lyndon

/-! The finite, position-ordered list of *all* marks of an input word.
The line remembers the phase in the ambient word. No decidability of
root selection or prior construction of an orbit is needed. -/
namespace Burnside253.Marks
open BurnsideOdd BurnsideOdd.Ind Geometry Windows Paths LocalGeometry

variable {α : Type} {S : Family α} {w : List α} {m n k : ℕ}

structure Mark (α : Type) where
  line : Line α
  start : ℕ
  stop : ℕ

def Mark.width (u : Mark α) := u.stop - u.start

/-- Absolute half-open interval, with the exact threshold in letters. -/
structure Good (S : Family α) (w : List α) (u : Mark α) : Prop where
  current : S.current u.line
  run : Run w u.line u.start u.stop
  rich : u.line.rich u.start u.stop

variable {u v z : Mark α}

theorem Good.long (h : Good S w u) : u.start+47*u.line.p ≤ u.stop := by
  obtain ⟨_,l,r,_⟩ := h.rich
  omega

theorem Good.bounds (h : Good S w u) :
    u.start < u.stop ∧ u.stop ≤ w.length ∧ 47*u.line.p ≤ u.width := by
  have := h.long
  have := u.line.pos
  unfold Mark.width
  exact ⟨by omega,h.run.bound,by omega⟩

/-- A common start or end forces equality, including the phased lines. -/
theorem Good.covered (hu : Good S w u) (hv : Good S w v)
    (left : v.start ≤ u.start) (right : u.stop ≤ v.stop) : u = v := by
  have long := hu.long
  have other := hv.long
  obtain ⟨eq,l,r⟩ := no_cover hu.current hv.current hu.run hv.run.toReads
    (by omega) (by omega) left right (by intro; omega)
  cases u
  cases v
  simp_all

theorem Good.start_inj (hu : Good S w u) (hv : Good S w v)
    (eq : u.start = v.start) : u = v := by
  rcases le_total u.stop v.stop with h|h
  · exact hu.covered hv eq.ge h
  · exact (hv.covered hu eq.le h).symm

theorem Good.stop_inj (hu : Good S w u) (hv : Good S w v)
    (eq : u.stop = v.stop) : u = v := by
  rcases le_total v.start u.start with h|h
  · exact hu.covered hv h eq.le
  · exact (hv.covered hu h eq.ge).symm

theorem Good.order (hu : Good S w u) (hv : Good S w v) :
    u.start < v.start ↔ u.stop < v.stop := by
  constructor
  · intro lt
    by_contra! bad
    have eq := hv.covered hu lt.le bad
    rw [eq] at lt
    omega
  · intro lt
    by_contra! bad
    have eq := hu.covered hv bad lt.le
    rw [eq] at lt
    omega

theorem Good.overlap (hu : Good S w u) (hv : Good S w v) (lt : u.start < v.start) :
    u.stop < v.start+11*u.line.p ∧ u.stop < v.start+11*v.line.p :=
  (hu.run.ordered_overlap hv.run hu.current hv.current lt ((hu.order hv).mp lt)).imp_right
    And.left

/-- A clean cut gives separate bounds at both ends. -/
theorem Good.before {y : Line α} {l r a : ℕ} (hu : Good S w u)
    (hy : S.current y) (ry : Run w y l r) (lt : l < u.start) (stop : r < u.stop)
    (lo : u.start ≤ a) (clean : u.line.clean a) : r < a + 10*u.line.p := by
  by_contra! bad
  have h := hu.run.common ry.toReads (l:=u.start) (r:=r) le_rfl lt.le stop.le le_rfl
  exact h.no_clean_left hu.current hy (ry.distinct hu.run lt stop (by omega)).symm
    lo (by omega) clean

theorem Good.after {y : Line α} {l r a : ℕ} (hu : Good S w u)
    (hy : S.current y) (ry : Run w y l r) (lt : u.start < l) (stop : u.stop < r)
    (hi : a+47*u.line.p ≤ u.stop) (clean : u.line.clean a) : a+37*u.line.p < l := by
  by_contra! bad
  have h := hu.run.common ry.toReads (l:=l) (r:=u.stop) lt.le le_rfl le_rfl stop.le
  have e := (u.line.clean_mul a 47).mpr clean
  exact h.no_clean_right hu.current hy (hu.run.distinct ry lt stop (by omega))
    (by omega) (by omega) e

theorem Good.spacing (hu : Good S w u) (hv : Good S w v) (lt : u.start < v.start) :
    u.start+37*u.line.p < v.start ∧ u.stop+37*v.line.p < v.stop := by
  have ord := (hu.order hv).mp lt
  obtain ⟨a,lo,hi,c⟩ := hu.rich
  obtain ⟨b,l,r,d⟩ := hv.rich
  have := hu.after hv.current hv.run lt ord hi c
  have := hv.before hu.current hu.run lt ord l d
  omega

/-- Non-neighbours are separated by at least 31 periods of any
intermediate mark. There is no triple intersection. -/
theorem Good.gap (hu : Good S w u) (hv : Good S w v) (hz : Good S w z)
    (left : u.start < v.start) (right : v.start < z.start) :
    u.stop+27*v.line.p+2 ≤ z.start := by
  have ord := (hu.order hv).mp left
  obtain ⟨a,lo,hi,c⟩ := hv.rich
  have := hv.before hu.current hu.run left ord lo c
  have := hv.after hz.current hz.run right ((hv.order hz).mp right) hi c
  omega

open Classical in
/-- The test is classical only because set membership for an abstract
root family is a proposition. Uniqueness removes the choice of witness. -/
noncomputable def atStart (S : Family α) (w : List α) (s : ℕ) : Option (Mark α) :=
  if h : ∃ u, Good S w u ∧ u.start = s then some h.choose else none

theorem atStart_eq {s : ℕ} : atStart S w s = some u ↔ Good S w u ∧ u.start = s := by
  classical
  unfold atStart
  split
  · next h =>
    obtain ⟨good,eq⟩ := h.choose_spec
    rw [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨good,eq⟩
    · rintro ⟨hu,hs⟩
      exact good.start_inj hu (eq.trans hs.symm)
  · next h =>
    exact iff_of_false (by simp) (fun bad => h ⟨u,bad⟩)

noncomputable def all (S : Family α) (w : List α) : List (Mark α) :=
  (List.range w.length).filterMap (atStart S w)

theorem mem_iff : u ∈ all S w ↔ Good S w u := by
  rw [all,List.mem_filterMap]
  constructor
  · rintro ⟨s,_,hit⟩
    exact (atStart_eq.mp hit).1
  · intro hu
    exact ⟨u.start,List.mem_range.mpr (lt_of_lt_of_le hu.bounds.1 hu.bounds.2.1),
      atStart_eq.mpr ⟨hu,rfl⟩⟩

theorem ordered (S : Family α) (w : List α) :
    (all S w).Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) := by
  apply List.pairwise_filterMap.mpr
  apply List.pairwise_lt_range.imp
  intro s t lt u hs v ht
  obtain ⟨gu,eu⟩ := atStart_eq.mp hs
  obtain ⟨gv,ev⟩ := atStart_eq.mp ht
  exact ⟨by omega,(gu.order gv).mp (by omega)⟩

theorem nodup (S : Family α) (w : List α) : (all S w).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply (ordered S w).imp
  intro u v h e
  subst v
  exact (Nat.lt_irrefl _) h.1

theorem indexed {i j : ℕ} (hi : i < (all S w).length) (hj : j < (all S w).length)
    (lt : i < j) :
    (all S w)[i].start < (all S w)[j].start ∧ (all S w)[i].stop < (all S w)[j].stop :=
  (ordered S w).rel_getElem_of_lt hi hj lt

/-- Every mark occupies a fresh block of at least 38 letters. -/
theorem size (S : Family α) (w : List α) : 38*(all S w).length ≤ w.length := by
  have aux : ∀ (xs : List (Mark α)) (a : ℕ), a ≤ w.length →
      (∀ u ∈ xs, Good S w u ∧ a ≤ u.start) →
      xs.Pairwise (fun u v => u.start < v.start ∧ u.stop < v.stop) →
      a+38*xs.length ≤ w.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons u xs ih =>
      intro a ha mem pair
      obtain ⟨gu,au⟩ := mem u (by simp)
      obtain ⟨after,rest⟩ := List.pairwise_cons.mp pair
      have pos := u.line.pos
      have len := gu.long
      have top := gu.run.bound
      have h := ih (u.start+38) (by omega) (by
        intro v hv
        have gv := (mem v (List.mem_cons_of_mem _ hv)).1
        have := (gu.spacing gv (after v hv).1).1
        exact ⟨gv,by omega⟩) rest
      rw [List.length_cons]
      omega
  exact aux _ 0 (Nat.zero_le _) (fun _ h => ⟨mem_iff.mp h,Nat.zero_le _⟩) (ordered S w) |>
    le_trans (by omega)

variable {D : Roots α} {C : RankCtx α} {L M R b : List α}

theorem literal (eqRoots : D.set = C.Root) (hit : u ∈ all D.family w) :
    ∃ L M R b, w = L++M++R ∧ L.length = u.start ∧ L.length+M.length = u.stop ∧
      M.length = u.width ∧ b ∈ C.Root ∧ b.length = u.line.p ∧ FracPower b M ∧
      C.MaxOcc L M R ∧ 47*b.length ≤ M.length := by
  have h := mem_iff.mp hit
  have len := h.bounds.2.2
  have endpt : u.start+u.width = u.stop := Nat.add_sub_of_le h.run.order
  have run : Run w u.line u.start (u.start+u.width) := by rw [endpt];exact h.run
  obtain ⟨L,M,R,b,e,st,size,root,per,frac,maximal⟩ :=
    split_run eqRoots h.current run (by omega)
  exact ⟨_,_,_,_,e,st,by omega,size,root,per,frac,maximal,by omega⟩

theorem of_maxOcc (eqRoots : D.set = C.Root) (eq : w = L++M++R)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M)
    (long : 52*b.length ≤ M.length) :
    ∃! u, u ∈ all D.family w ∧ u.start = L.length ∧ u.stop = L.length+M.length ∧
      u.line.p = b.length := by
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc eqRoots occ hb frac
  rw [← eq] at run
  let u := Mark.mk x L.length (L.length+M.length)
  have gu : Good D.family w u := ⟨hx,run,x.rich_of_long (by simp only [u,px]; omega)⟩
  refine ⟨u,⟨mem_iff.mpr gu,rfl,rfl,px⟩,?_⟩
  rintro v ⟨hv,ev,_⟩
  exact (mem_iff.mp hv).start_inj gu ev

def marked (S : Family α) (w : List α) (s e : ℕ) : Prop :=
  ∃ u ∈ all S w, u.start = s ∧ u.stop = e

theorem marked_imp (eqRoots : D.set = C.Root) (s e : ℕ) :
    marked D.family w s e →
      ∃ L M R b, w = L++M++R ∧ L.length = s ∧ L.length+M.length = e ∧
        C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ 47*b.length ≤ M.length := by
  · rintro ⟨u,h,rfl,rfl⟩
    obtain ⟨L,M,R,b,eq,st,sp,_,hb,_,frac,occ,len⟩ := literal eqRoots h
    exact ⟨_,_,_,_,eq,st,sp,occ,hb,frac,len⟩
theorem marked_of (eqRoots : D.set = C.Root) (s e : ℕ) :
    (∃ L M R b, w = L++M++R ∧ L.length = s ∧ L.length+M.length = e ∧
        C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ 52*b.length ≤ M.length) →
    marked D.family w s e := by
  · rintro ⟨L,M,R,b,eq,rfl,rfl,occ,hb,frac,len⟩
    obtain ⟨u,⟨hu,st,sp,_⟩,_⟩ := of_maxOcc eqRoots eq occ hb frac len
    exact ⟨u,hu,st,sp⟩

/-- Every reading of 52 or more periods has a unique covering mark
on the same phased line, at its actual position. -/
theorem extend {x : Line α} {s e : ℕ} (hx : S.current x) (rd : Reads w x s e)
    (long : s+52*x.p ≤ e) :
    ∃! u, u ∈ all S w ∧ u.line = x ∧ u.start ≤ s ∧ e ≤ u.stop := by
  obtain ⟨l,r,hl,hr,run⟩ := Windows.maximal rd
  have gu : Good S w ⟨x,l,r⟩ := ⟨hx,run,x.rich_of_long (by simp only;omega)⟩
  refine ⟨⟨x,l,r⟩,⟨mem_iff.mpr gu,rfl,hl,hr⟩,?_⟩
  rintro v ⟨hv,ev,lv,rv⟩
  have gv := mem_iff.mp hv
  have p := x.pos
  rw [← ev] at run
  have same := gv.run.coincide run (by omega) (by omega)
  exact gv.start_inj gu same.1.symm

theorem cover (hb : b ∈ D.set) (frac : FracPower b M) (eq : w = L++M++R)
    (long : 52*b.length ≤ M.length) :
    ∃ u ∈ all D.family w, u.line.p = b.length ∧ u.start ≤ L.length ∧
      L.length+M.length ≤ u.stop ∧ M.length ≤ u.width := by
  obtain ⟨r,h⟩ := (frac_iff (D.primitive _ hb) L M R).mp frac
  have cur : D.family.current (lineOf b (D.primitive _ hb) r) := ⟨b,hb,r,rfl⟩
  rw [← eq] at h
  obtain ⟨u,⟨hit,per,left,right⟩,_⟩ := extend cur h (Nat.add_le_add_left long _)
  exact ⟨u,hit,by rw [per];rfl,left,right,by unfold Mark.width;omega⟩

theorem empty_imp :
    all D.family w = [] → ∀ b ∈ D.set, ∀ M, M <:+: w → FracPower b M → M.length < 52*b.length := by
  · rintro nil b hb M ⟨L,R,eq⟩ frac
    by_contra! long
    obtain ⟨_,hu,_⟩ := cover hb frac eq.symm long
    simp [nil] at hu
theorem empty_of :
    (∀ b ∈ D.set, ∀ M, M <:+: w → FracPower b M → M.length < 47*b.length) →
      all D.family w = [] := by
  · intro small
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u hu
    have h := mem_iff.mp hu
    obtain ⟨b,hb,r,ph⟩ := h.current
    let L := w.take u.start
    let M := (w.drop u.start).take u.width
    let R := (w.drop u.start).drop u.width
    have e : L++M++R = w := by
      unfold L M R
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    have len := h.bounds
    have st : L.length = u.start := by unfold L;rw [List.length_take];omega
    have mid : M.length = u.width := by
      unfold M Mark.width
      rw [List.length_take,List.length_drop]
      omega
    have frac : FracPower b M := by
      apply (frac_iff (D.primitive _ hb) L M R).mpr
      refine ⟨r,?_⟩
      rw [e,← ph,st,mid,show u.start+u.width=u.stop from Nat.add_sub_of_le h.run.order]
      exact h.run.toReads
    have bound := small b hb M ⟨L,R,e⟩ frac
    have per : u.line.p = b.length := by rw [ph];rfl
    omega

theorem last_of_list (bound : ∀ v, (all S w).getLast? = some v →
    2*v.width ≤ (n+62)*v.line.p) : Last S n w := by
  intro x s e hx run long
  let u := Mark.mk x s e
  have hu : u ∈ all S w := mem_iff.mpr ⟨hx,run,x.rich_of_long (by simp only [u];omega)⟩
  have ne : all S w ≠ [] := List.ne_nil_of_mem hu
  let v := (all S w).getLast ne
  have hv := (mem_iff.mp (List.getLast_mem ne) : Good S w v)
  have le : s ≤ v.start := by
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hu
    change u.start ≤ _
    unfold v
    rw [← eq,List.getLast_eq_getElem]
    rcases Nat.eq_or_lt_of_le (show j ≤ (all S w).length-1 by omega) with same|lt
    · subst j; exact le_rfl
    · exact (indexed hj _ lt).1.le
  exact ⟨_,_,_,hv.current,hv.run,le,by have := hv.long;omega,
    bound v (List.getLast?_eq_some_getLast ne)⟩

section Selected
variable (T : TowerFull m n 10 0 (k : ℕ∞)) (E : RankData m)
  (hn : 128 ≤ n) {A : Wd m}

noncomputable def selected (hn : 1 ≤ n) (A : Wd m) :=
  all (nextRoots T hn).family A

theorem post_selected (sel : E.Rel = Selection.nextRel T k) (hA : Strip T E 83 A)
    (bound : ∀ v, (selected T (by omega) A).getLast? = some v →
      2*v.width ≤ (n+62)*v.line.p) (x : Fin m × Bool) :
    Strip T E 83 (T.can k (A++[x])) :=
  post_last T E hn sel hA (last_of_list bound) x

end Selected

end Burnside253.Marks
