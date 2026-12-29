import Burnside253.Geometry
import Burnside253.Windows
import BurnsideOdd.RankOfTower
import BurnsideOdd.Section72Words

/-!
# Translating actual runs in tenfold windows

Connect the absolute positions of Geometry and Windows with the
word definitions of BurnsideOdd. All phase shifts are explicit.
-/
namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry
variable {α : Type} {x y : Line α} {w b : List α} {s t : Nat}

/-- Absolute phase r of the primitive stream b. -/
def lineOf (b : List α) (hb : Primitive b) (r : Nat) : Line α where
  letter i := b[(r+i)%b.length]'(Nat.mod_lt _ hb.length_pos)
  p := b.length
  pos := hb.length_pos
  periodic i := by simp [← Nat.add_assoc]
  least d hd h := by
    apply Nat.le_of_not_gt
    intro hlt
    apply hb.minimal_period_shift r d hd hlt
    intro i
    unfold pw
    rw [List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos),
      List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos)]
    exact congrArg some (h i)

theorem lineOf_pw (hb : Primitive b) (r i : Nat) :
    some ((lineOf b hb r).letter i) = pw b (r+i) :=
  (List.getElem?_eq_getElem (Nat.mod_lt _ hb.length_pos)).symm

/-- Move a sample at s to t by adjusting the phase of the entire line. -/
theorem align (hb : Primitive b) (r s t : Nat) :
    ∃ u, ∀ i, (lineOf b hb u).letter (t+i) = (lineOf b hb r).letter (s+i) := by
  have h : t ≤ t*b.length := Nat.le_mul_of_pos_right _ hb.length_pos
  refine ⟨r+s+(t*b.length-t),fun i => ?_⟩
  apply Option.some.inj
  rw [lineOf_pw, lineOf_pw, show r+s+(t*b.length-t)+(t+i) = r+(s+i)+t*b.length by omega]
  exact periodic_add_mul (x:=pw b) (pw_add_length b) _ _

/-- The three root properties used here. This does not require the
canonical choice, a quotient, or a completed rank induction. -/
structure Roots (α : Type) where
  set : Set (List α)
  primitive : ∀ b ∈ set, Primitive b
  rotate : ∀ b ∈ set, ∀ r, b.rotate r ∈ set
  free : ∀ b ∈ set, Sec72.Free set 10 b

namespace Roots
variable (D : Roots α)

def family : Family α where
  current x := ∃ b, ∃ h : b ∈ D.set, ∃ r, x = lineOf b (D.primitive b h) r
  exclude := by
    rintro _ _ ⟨b,hb,r,rfl⟩ ⟨c,hc,u,rfl⟩ le s t eq
    change 10*b.length ≤ c.length at le
    let v := (c.rotate (u+t)).take (10*b.length)
    have len : v.length = 10*b.length := by
      unfold v
      rw [List.length_take, List.length_rotate]; omega
    have frac : FracPower b v := by
      apply fracPower_of_letters (D.primitive b hb).length_pos (ρ:=r+s)
      intro i hi
      rw [len] at hi
      unfold v
      rw [List.getElem?_take_of_lt hi, ← pw_of_lt (by rw [List.length_rotate]; omega),
        Sec72.pw_rotate, show i+(u+t) = u+(t+i) by omega, ← lineOf_pw (D.primitive c hc),
        ← eq i hi, lineOf_pw, Nat.add_assoc]
    have := Sec72.Free.bnd D.rotate hb (D.free _ (D.rotate _ hc (u+t)))
      v (List.take_prefix _ _).isInfix frac
    omega

theorem translate (h : D.family.current x) (s t : Nat) :
    ∃ y, D.family.current y ∧ y.p = x.p ∧ ∀ i, y.letter (t+i) = x.letter (s+i) := by
  obtain ⟨c,hc,r,rfl⟩ := h
  obtain ⟨u,eq⟩ := align (D.primitive c hc) r s t
  exact ⟨_,⟨c,hc,u,rfl⟩,rfl,eq⟩

end Roots


variable {L M R : List α} {D : Roots α}

theorem at_middle (L M R : List α) {i : Nat} (h : i < M.length) :
    (L ++ M ++ R)[L.length+i]? = M[i]? := by
  rw [List.getElem?_append_left (by rw [List.length_append]; omega),
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Concrete equivalence with the old fractional-power predicate. -/
theorem frac_iff (hb : Primitive b) (L M R : List α) :
    FracPower b M ↔
      ∃ r, Reads (L++M++R) (lineOf b hb r) L.length (L.length+M.length) := by
  constructor
  · intro f
    obtain ⟨r,hr⟩ := f.letters
    obtain ⟨u,hu⟩ := align hb r 0 L.length
    refine ⟨u,by omega,by simp only [List.length_append]; omega,?_⟩
    intro i hi he
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hi
    subst i
    rw [at_middle _ _ _ (by omega), hr _ (by omega), hu, Nat.zero_add, lineOf_pw]
  · rintro ⟨r,h⟩
    apply fracPower_of_letters hb.length_pos (ρ := r+L.length)
    intro i hi
    rw [← at_middle L M R hi, h.at_pos _ (by omega) (by omega), lineOf_pw, Nat.add_assoc]

/-- A 10-free word gives a 10-free side at its actual position. -/
theorem side_of_free (D : Roots α) (free : Sec72.Free D.set 10 M) (L R : List α) :
    Side D.family (L++M++R) L.length (L.length+M.length) := by
  rintro _ ⟨b,hb,r,rfl⟩ a t ha he eq
  change a+10*b.length ≤ L.length+M.length at he
  let v := (M.drop (a-L.length)).take (10*b.length)
  have len : v.length = 10*b.length := by
    unfold v; rw [List.length_take, List.length_drop]; omega
  have sub : v <:+: M := (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
  have frac : FracPower b v := by
    apply fracPower_of_letters (D.primitive _ hb).length_pos (ρ := r+t)
    intro j hj
    rw [len] at hj
    unfold v
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, ← at_middle L M R (by omega),
      show L.length+(a-L.length+j) = a+j by omega, eq j hj, lineOf_pw, Nat.add_assoc]
  have := Sec72.Free.bnd D.rotate hb free v sub frac
  omega

section Tower
variable {m n i k : Nat} {N : ℕ∞} (T : Tower m n 10 0 N)
  (hn : 1 ≤ n) (rel : T.IH3At i)
  (indep : ∀ b ∈ (T.ctxS i 10).Root, Sec72.Free (T.ctxS i 10).Root 10 b)

/-- Specialize the root family using IH3 and the root exclusion lemma. -/
def rootsAt (hn : 1 ≤ n) (rel : T.IH3At i)
    (indep : ∀ b ∈ (T.ctxS i 10).Root, Sec72.Free (T.ctxS i 10).Root 10 b) :
    Roots (Fin m × Bool) where
  set := (T.ctxS i 10).Root
  primitive := fun _ h => T.root_primitive rel hn h
  rotate := by
    intro b hb r
    change (List.replicate n (b.rotate r)).flatten ∈ T.Rel i
    obtain ⟨k,hk⟩ := TowerGlue.exists_rotate_pow b n r
    rw [hk]
    exact rel.2.1 _ hb k
  free := indep

/-- A side of an earlier-rank triangle meets the hypotheses at any
later rank for which the new relations have IH3 and root exclusion. -/
theorem side_of_FreeMod {M : Wd m} (earlier : k < i)
    (free : FreeMod n T.Rel 10 k M) (L R : Wd m) :
    Side (rootsAt T hn rel indep).family (L++M++R) L.length (L.length+M.length) :=
  side_of_free _ (fun _ hb => T.freeMod_no_root_pow hn rel earlier free hb) L R

end Tower

/-- A single window of ten literal copies gives a reading of a primitive
stream of exactly that period, irrespective of outside letters. -/
theorem ten_reads (hb : Primitive b) (L R : List α) :
    ∃ V : Line α, V.p = b.length ∧
      Reads (L++(List.replicate 10 b).flatten++R) V L.length (L.length+10*b.length) := by
  have f : FracPower b (List.replicate 10 b).flatten := ⟨10,List.infix_refl _⟩
  obtain ⟨u,hu⟩ := (frac_iff hb L _ R).mp f
  rw [length_flatten_replicate] at hu
  exact ⟨_,rfl,hu⟩


section Copies
variable {q a v B d : Nat} {V : Line α}

/-- On the far right the run itself may extend beyond the window.
We only carry the right blocker when it is visible. -/
structure Tracks (D : Roots α) (w : List α) (q a v B d : Nat) : Prop where
  first : q < a
  last : a ≤ q+v
  pos : 0 < d
  copies : ∀ j, a+j*v < q+10*v →
    ∃ y, D.family.current y ∧ y.p = d ∧
      Reads w y (a+j*v) (min (a+j*v+B) (q+10*v)) ∧
      w[a+j*v-1]? ≠ some (y.letter (a+j*v-1)) ∧
      (a+j*v+B < q+10*v → w[a+j*v+B]? ≠ some (y.letter (a+j*v+B)))

/-- Recover a full residue family, keeping the two blocking letters.
In particular the representative for residue zero is q+v, never q. -/
theorem tracks (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p) :
    ∃ a, Tracks D w q a V.p B x.p := by
  let a := q+1+(s-q-1)%V.p
  let k := (s-q-1)/V.p
  have left : q < a := by unfold a; omega
  have right : a ≤ q+V.p := by
    have := Nat.mod_lt (s-q-1) V.pos
    unfold a; omega
  have rep : s = a+k*V.p := by
    have := Nat.mod_add_div' (s-q-1) V.p
    unfold a k; omega
  refine ⟨a,left,right,x.pos,?_⟩
  intro j hj
  obtain ⟨y,cy,py,ey⟩ := D.translate hx (s-1) (a+j*V.p-1)
  have copy : ∀ i, i ≤ B+1 → a+j*V.p-1+i < q+10*V.p →
      w[a+j*V.p-1+i]? = w[s-1+i]? := by
    intro i hi he
    rw [hw.at_pos _ (by omega) he, hw.at_pos _ (by omega) (by omega)]
    rw [show a+j*V.p-1+i = a-1+i+j*V.p by omega,
        show s-1+i = a-1+i+k*V.p by omega,
        periodic_add_mul V.periodic, periodic_add_mul V.periodic]
  refine ⟨y,cy,py,⟨by omega,by have := hw.bound; omega,?_⟩,?_,?_⟩
  · intro i hi he
    let u := i-(a+j*V.p-1)
    have hu : a+j*V.p-1+u = i := by unfold u; omega
    have hcopy := copy u (by omega) (by omega)
    rw [hu] at hcopy
    rw [hcopy,run.at_pos _ (by omega) (by omega),← hu,ey]
  · have hcopy := copy 0 (by omega) (by omega)
    have hletter := ey 0
    simp only [Nat.add_zero] at hcopy hletter
    rw [hcopy,hletter]
    exact run.left _ (by omega)
  · intro endpt
    have hcopy := copy (B+1) (by omega) (by omega)
    have hletter := ey (B+1)
    rw [show a+j*V.p-1+(B+1) = a+j*V.p+B by omega,
      show s-1+(B+1) = s+B by omega] at hcopy hletter
    rw [hcopy,hletter]
    exact run.right

theorem Tracks.run (h : Tracks D w q a v B d) (j : Nat)
    (hj : a+j*v+B < q+10*v) :
    ∃ y, D.family.current y ∧ y.p = d ∧ Run w y (a+j*v) (a+j*v+B) := by
  obtain ⟨y,cy,py,ry,ly,hr⟩ := h.copies j (by omega)
  rw [Nat.min_eq_left (by omega)] at ry
  refine ⟨y,cy,py,ry,?_,hr hj⟩
  intro i hi
  rw [show i = a+j*v-1 by omega]
  exact ly

/-- All eight distinct starts strictly inside a tenfold window.
No disjointness is claimed: adjacent translated runs may overlap. -/
theorem eight (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (len : B < 2*V.p) :
    ∃ a, q < a ∧ a ≤ q+V.p ∧
      Function.Injective (fun j : Fin 8 => a + j.val*V.p) ∧
      ∀ j : Fin 8, q < a+j.val*V.p ∧ a+j.val*V.p+B < q+10*V.p ∧
        ∃ y, D.family.current y ∧ y.p = x.p ∧ Run w y (a+j.val*V.p) (a+j.val*V.p+B) := by
  obtain ⟨a,h⟩ := tracks hw hx run hl hr
  have left := h.first
  have right := h.last
  refine ⟨a,left,right,?_,?_⟩
  · intro i j hij
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_right V.pos (Nat.add_left_cancel hij)
  · intro j
    have := Nat.mul_le_mul_right V.p (show j.val ≤ 7 by omega)
    exact ⟨by omega,by omega,h.run _ (by omega)⟩

/-- A run strictly inside a window cannot have the same phase and
period as the window: its left blocker is already a contradiction.
A run of measure at least 2 automatically has length below 2v. -/
theorem run_fit (hw : Reads w V q (q+10*V.p)) (run : Run w x s (s+B))
    (hl : q < s) (hr : s+B < q+10*V.p) :
    B < V.p+x.p ∧ (2*x.p ≤ B → B < 2*V.p) := by
  have neq : V ≠ x := by
    rintro rfl
    exact run.left (s-1) (by omega) (hw.at_pos _ (by omega) (by omega))
  have common : Match V x s B := by
    intro i hi hi'
    exact Option.some.inj ((hw.at_pos i (by omega) (by omega)).symm.trans (run.at_pos i hi hi'))
  have bd : B < V.p+x.p := Nat.lt_of_not_ge fun he => neq (eq_of_sum common he)
  omega
end Copies


section Bridges
variable {q a v B d l r : Nat} {V : Line α} {mark : Nat → Nat → Prop}

theorem Tracks.free (h : Tracks D w q a v B d) (side : Side D.family w l r)
    (hr : r ≤ q+10*v) : FreeSide a v B d l r := by
  intro j z zl zr jz jend
  have := h.pos
  obtain ⟨u,cu,pu,ru,_,_⟩ := h.copies j (by omega)
  apply side u cu z z zl (by omega)
  exact fun i hi => ru.at_pos _ (by omega) (by omega)

/-- The left blocker cannot be included in any current reading
which also includes the initial eleven periods. -/
theorem Tracks.no_left (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (j : Nat) (left : l < a+j*v) (right : a+j*v+11*d ≤ r)
    (visible : a+j*v+11*d ≤ q+10*v) : False := by
  have := h.pos
  obtain ⟨u,cu,pu,ru,block,_⟩ := h.copies j (by omega)
  have common : Match u y (a+j*v) (11*d) := by
    intro i hi he
    exact Option.some.inj ((ru.at_pos i hi (by omega)).symm.trans
      (read.at_pos i (by omega) (by omega)))
  have eq : u = y := by
    by_contra e
    have bd := (overlap cu hy e common).1
    omega
  subst y
  exact block (read.at_pos _ (by omega) (by omega))

theorem Tracks.no_right (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (j : Nat) (left : l+11*d ≤ a+j*v+B) (right : a+j*v+B < r)
    (visible : a+j*v+B < q+10*v) : False := by
  obtain ⟨u,cu,pu,run⟩ := h.run j visible
  have common : Match u y (a+j*v+B-11*d) (11*d) := by
    intro i hi he
    exact Option.some.inj ((run.at_pos i (by omega) (by omega)).symm.trans
      (read.at_pos i (by omega) (by omega)))
  have eq : u = y := by
    by_contra e
    have bd := (overlap cu hy e common).1
    omega
  subst y
  exact run.right (read.at_pos _ (by omega) (by omega))

theorem Tracks.flank (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (hy : D.family.current y) (read : Reads w y l r)
    (hr : r ≤ q+10*v) : Flank a v d l r :=
  fun j left right => h.no_left hb hy read j left right (by omega)

/-- Local word data still needed from the marked turn comparison.
A mark in either operand is projected to [l,r). The last assumption
is the common-prefix conclusion for two adjacent separators. -/
structure ArmWords (D : Roots α) (w : List α) (l r c : Nat)
    (mark : Nat → Nat → Prop) : Prop where
  project : ∀ L R, mark L R → L < r → l < R →
    ∃ y, D.family.current y ∧ (l < L → R < r → L + c*y.p ≤ R) ∧ Reads w y (max l L) (min r R)
  short : ∀ y, D.family.current y → ∀ i e, l ≤ i → e ≤ r →
    Reads w y i e → e < i+c*y.p
  clear : ∀ y, D.family.current y → ∀ z, l ≤ z → z+20*y.p ≤ r →
    Reads w y z (z+20*y.p) → ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R
  proper : ∀ L R, mark L R → L < R

theorem Tracks.arm {c : Nat} (h : Tracks D w q a v B d)
    (hb : 11*d ≤ B) (arm : ArmWords D w l r c mark) (hr : r ≤ q+10*v) :
    Arm a v B d l r mark := by
  have hd := h.pos
  constructor
  · intro L R m hl he
    have := arm.proper L R m
    obtain ⟨y,cy,len,read⟩ := arm.project L R m (by omega) (by omega)
    rw [Nat.max_eq_right (Nat.le_of_lt hl),Nat.min_eq_right (Nat.le_of_lt he)] at read
    exact Nat.not_lt_of_ge (len hl he) (arm.short y cy _ _ (by omega) (by omega) read)
  · intro L R j m l₁ r₁ l₂ r₂
    obtain ⟨y,cy,_,read⟩ := arm.project L R m (by omega) (by omega)
    exact h.no_left hb cy read j (by omega) (by omega) (by omega)
  · intro L R j m l₁ r₁ l₂ r₂
    obtain ⟨y,cy,_,read⟩ := arm.project L R m (by omega) (by omega)
    exact h.no_right hb cy read j (by omega) (by omega) (by omega)
  · intro j z zl zr jz jend
    obtain ⟨u,cu,pu,ru,_,_⟩ := h.copies j (by omega)
    rw [← pu]
    exact arm.clear u cu z zl (by omega) (ru.restrict jz (by omega) (by omega))

end Bridges


section Max
variable {C : RankCtx α} {q B : Nat} {V : Line α}

/-- Above the 11-period overlap threshold, maximality on the specified
line implies maximality among *all* current roots, in the original sense. -/
theorem maxOcc_of_run (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run (L++M++R) x L.length (L.length+M.length)) (len : 11*x.p ≤ M.length) :
    C.MaxOcc L M R := by
  constructor
  · obtain ⟨b,hb,r,rfl⟩ := hx
    exact ⟨b,eqRoots ▸ hb,(frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run.toReads⟩⟩
  rintro u v L₀ R₀ he hf ⟨c,hc,fc⟩
  rw [← eqRoots] at hc
  obtain ⟨r,read⟩ := (frac_iff (D.primitive _ hc) L₀ (u++M++v) R₀).mp fc
  let y := lineOf c (D.primitive _ hc) r
  have hy : D.family.current y := ⟨c,hc,r,rfl⟩
  rw [show L₀++(u++M++v)++R₀ = L++M++R by rw [he,hf]; simp only [List.append_assoc],
      List.length_append,List.length_append] at read
  have hL : L.length = L₀.length+u.length := by rw [he,List.length_append]
  have cm : Match x y L.length M.length := by
    intro i hi he'
    exact Option.some.inj ((run.at_pos i hi he').symm.trans (read.at_pos i (by omega) (by omega)))
  have eq : x = y := by
    by_contra neq
    exact Nat.not_lt_of_ge len (overlap hx hy neq cm).1
  rw [eq] at run
  constructor
  · apply List.eq_nil_of_length_eq_zero
    by_contra! gt
    exact run.left (L.length-1) (by omega) (read.at_pos _ (by omega) (by omega))
  · apply List.eq_nil_of_length_eq_zero
    by_contra! gt
    exact run.right (read.at_pos _ (by omega) (by omega))

/-- Cut a concrete occurrence out of w, allowing occurrence boundaries
to coincide with either endpoint of the ambient word. -/
theorem split_run (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run w x s (s+B)) (len : 11*x.p ≤ B) :
    ∃ L M R b, w = L++M++R ∧ L.length = s ∧ M.length = B ∧
      b ∈ C.Root ∧ b.length = x.p ∧ FracPower b M ∧ C.MaxOcc L M R := by
  let L := w.take s
  let M := (w.drop s).take B
  let R := (w.drop s).drop B
  have hw : w = L++M++R := by
    unfold L M R
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hlen := run.bound
  have left : L.length = s := by unfold L; rw [List.length_take]; omega
  have middle : M.length = B := by unfold M; rw [List.length_take,List.length_drop]; omega
  have run' : Run (L++M++R) x L.length (L.length+M.length) := by rw [← hw,left,middle]; exact run
  have maxOcc := maxOcc_of_run eqRoots hx run' (by omega)
  obtain ⟨b,hb,r,rfl⟩ := hx
  exact ⟨L,M,R,b,hw,left,middle,eqRoots ▸ hb,rfl,
    (frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run'.toReads⟩,maxOcc⟩

/-- Eight distinct maximal occurrences in the original RankCtx. The
restrictions on the run are strict only at the two outer endpoints.
The bound B<2v is derived using the left blocker and primitivity. -/
theorem eight_maxOcc (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p)
    (long : 11*x.p ≤ B) :
    ∃ a, q < a ∧ a ≤ q+V.p ∧
      Function.Injective (fun j : Fin 8 => a+j.val*V.p) ∧
      ∀ j : Fin 8, ∃ L M R b, w = L++M++R ∧ L.length = a+j.val*V.p ∧
        M.length = B ∧ q < L.length ∧ L.length+M.length < q+10*V.p ∧
        b ∈ C.Root ∧ b.length = x.p ∧ FracPower b M ∧ C.MaxOcc L M R := by
  have short := (run_fit hw run hl hr).2 (by omega)
  obtain ⟨a,h₁,h₂,inj,all⟩ := eight hw hx run hl hr short
  refine ⟨a,h₁,h₂,inj,fun j => ?_⟩
  obtain ⟨jl,jr,y,hy,py,ry⟩ := all j
  obtain ⟨L,M,R,b,eq,left,mid,hb,pb,frac,occ⟩ := split_run eqRoots hy ry (by omega)
  exact ⟨L,M,R,b,eq,left,mid,by omega,by omega,hb,pb.trans py,frac,occ⟩

end Max


section Literal
variable {C : RankCtx α} {V P Q : List α}

/-- In the opposite direction, maximality among all roots precludes
extending even one step on a known phased line. -/
theorem run_of_maxOcc (eqRoots : D.set = C.Root)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M) :
    ∃ x, D.family.current x ∧ x.p = b.length ∧
      Run (L++M++R) x L.length (L.length+M.length) := by
  rw [← eqRoots] at hb
  have prim := D.primitive b hb
  obtain ⟨r,rd⟩ := (frac_iff prim L M R).mp frac
  let x := lineOf b prim r
  refine ⟨x,⟨b,hb,r,rfl⟩,rfl,rd,?_,?_⟩
  · intro i hi hit
    let c := x.letter i
    have L0 : L = L.take i ++ [c] := by
      have h : i < L.length := by omega
      rw [List.getElem?_append_left (by rw [List.length_append]; omega),
        List.getElem?_append_left h] at hit
      have htake := List.take_add_one (l:=L) (i:=i)
      rw [hi,List.take_length,hit] at htake
      exact htake
    have f : FracPower b ([c]++M++[]) := by
      apply (frac_iff prim (L.take i) _ R).mpr
      have hlen : (L.take i).length = i := by rw [List.length_take]; omega
      refine ⟨r,?_⟩
      rw [List.append_nil, ← List.append_assoc, ← L0, hlen, List.length_append,
        List.length_singleton]
      refine ⟨by omega,by simp only [List.length_append]; omega,?_⟩
      intro j hj he
      by_cases e : j = i
      · exact e.symm ▸ hit
      · exact rd.at_pos j (by omega) (by omega)
    have bad := occ.2 [c] [] (L.take i) R L0 (by simp) ⟨b,eqRoots ▸ hb,f⟩
    exact List.cons_ne_nil _ _ bad.1
  · intro hit
    let c := x.letter (L.length+M.length)
    have R0 : R = [c] ++ R.drop 1 := by
      have h' := hit
      rw [List.getElem?_append_right (by rw [List.length_append]), List.length_append,
        Nat.sub_self] at h'
      cases R with
      | nil => simp at h'
      | cons u rest =>
        change some u = some c at h'
        rw [Option.some.inj h']
        rfl
    have f : FracPower b ([]++M++[c]) := by
      apply (frac_iff prim L _ (R.drop 1)).mpr
      refine ⟨r,?_⟩
      rw [List.nil_append, List.append_assoc L, List.append_assoc M [c], ← R0, ← List.append_assoc,
        List.length_append, List.length_singleton]
      refine ⟨by omega,?_,?_⟩
      · have nonempty : 0 < R.length := by
          have le := congrArg List.length R0
          simp only [List.length_append,List.length_singleton] at le
          omega
        simp only [List.length_append]; omega
      · intro j hj he
        by_cases e : j = L.length+M.length
        · subst j; exact hit
        · exact rd.at_pos j (by omega) (by omega)
    have bad := occ.2 [] [c] L (R.drop 1) (by simp) R0 ⟨b,eqRoots ▸ hb,f⟩
    exact List.cons_ne_nil _ _ bad.2


/-- The eight-position statement, entirely in the language of the old
Lean development. It works for any threshold at least eleven, including
both 52 and 52, and the shorter images of those marked turns. -/
theorem eight_literal (eqRoots : D.set = C.Root)
    (hV : Primitive V) (window : L++M++R = P++(List.replicate 10 V).flatten++Q)
    (occ : C.MaxOcc L M R) (hb : b ∈ C.Root) (frac : FracPower b M)
    (left : P.length < L.length) (right : L.length+M.length < P.length+10*V.length)
    (long : 11*b.length ≤ M.length) :
    ∃ a, P.length < a ∧ a ≤ P.length+V.length ∧
      Function.Injective (fun j : Fin 8 => a+j.val*V.length) ∧
      ∀ j : Fin 8, ∃ L' M' R' b', L++M++R = L'++M'++R' ∧ L'.length = a+j.val*V.length ∧
        M'.length = M.length ∧ P.length < L'.length ∧
        L'.length+M'.length < P.length+10*V.length ∧
        b' ∈ C.Root ∧ b'.length = b.length ∧ FracPower b' M' ∧ C.MaxOcc L' M' R' := by
  obtain ⟨x,hx,px,run⟩ := run_of_maxOcc eqRoots occ hb frac
  obtain ⟨v,pv,read⟩ := ten_reads hV P Q
  rw [← window,← pv] at read
  rw [← pv] at right
  rw [← px] at long
  rw [← pv,← px]
  exact eight_maxOcc eqRoots read hx run left right long

end Literal


section Combine
variable {q B c : Nat} {V : Line α}

/-- The word hypotheses for the nine-piece estimate. The threshold
appears only in the two arms. The same theorem can therefore be
applied at either marking threshold. -/
structure Partition (D : Roots α) (w : List α) (q v c : Nat) where
  x₁ : Nat
  x₂ : Nat
  x₃ : Nat
  x₄ : Nat
  x₅ : Nat
  x₆ : Nat
  x₇ : Nat
  x₈ : Nat
  markL : Nat → Nat → Prop
  markR : Nat → Nat → Prop
  order : q ≤ x₁ ∧ x₁ ≤ x₂ ∧ x₂ ≤ x₃ ∧ x₃ ≤ x₄ ∧ x₄ ≤ x₅ ∧ x₅ ≤ x₆ ∧
    x₆ ≤ x₇ ∧ x₇ ≤ x₈ ∧ x₈ ≤ q+10*v
  left : ∃ y, D.family.current y ∧ Reads w y q x₁
  outL : Side D.family w x₁ x₂
  armL : ArmWords D w x₂ x₃ c markL
  U : Side D.family w x₃ x₄
  P : (∃ y, D.family.current y ∧ Reads w y x₄ x₅) ∨ Side D.family w x₄ x₅
  W : Side D.family w x₅ x₆
  armR : ArmWords D w x₆ x₇ c markR
  outR : Side D.family w x₇ x₈
  right : ∃ y, D.family.current y ∧ Reads w y x₈ (q+10*v)

/-- With this partition a strictly internal maximal run is short.
The only remaining nonlocal arm assumption is comparison across two
separators (the field `clear`), in addition to shortness of readings. -/
theorem run_bound (p : Partition D w q V.p c)
    (hw : Reads w V q (q+10*V.p)) (hx : D.family.current x)
    (run : Run w x s (s+B)) (hl : q < s) (hr : s+B < q+10*V.p) :
    B < 22*x.p ∧ (21*x.p ≤ V.p → B < 21*x.p) := by
  by_cases short : B < 11*x.p
  · omega
  have h : 11*x.p ≤ B := by omega
  obtain ⟨a,tr⟩ := tracks hw hx run hl hr
  have fit := (run_fit hw run hl hr).1
  have order := p.order
  obtain ⟨u,hu,ru⟩ := p.left
  obtain ⟨y,hy,ry⟩ := p.right
  have middle : Flank a V.p x.p p.x₄ p.x₅ ∨ FreeSide a V.p B x.p p.x₄ p.x₅ := by
    rcases p.P with ⟨z,hz,rz⟩ | side
    · exact .inl (tr.flank h hz rz (by omega))
    · exact .inr (tr.free side (by omega))
  let np : NinePieces q a V.p B x.p :=
    ⟨p.x₁,p.x₂,p.x₃,p.x₄,p.x₅,p.x₆,p.x₇,p.x₈,p.markL,p.markR,p.order,
      tr.flank h hu ru (by omega),tr.free p.outL (by omega),
      tr.arm h p.armL (by omega),tr.free p.U (by omega),middle,
      tr.free p.W (by omega),tr.arm h p.armR (by omega),tr.free p.outR (by omega),
      tr.flank h hy ry (by omega)⟩
  exact ⟨rigid_run_22 np tr.first tr.last x.pos fit,
    rigid_run_21 np tr.first tr.last x.pos fit⟩

end Combine


section Stream
variable {V : Line α} {q B c : Nat}

/-- Maximal extension on both sides, terminating by movement of
the left boundary and then the remaining right-hand length. -/
theorem maximal (h : Reads w x s t) :
    ∃ l r, l ≤ s ∧ t ≤ r ∧ Run w x l r := by
  induction s generalizing t with
  | zero =>
    obtain ⟨r,hr,run⟩ := extend_right h (by intros; omega)
    exact ⟨_,_,Nat.le_refl _,hr,run⟩
  | succ s ih =>
    by_cases yes : w[s]? = some (x.letter s)
    · have rd : Reads w x s t := by
        refine ⟨by have := h.order; omega,h.bound,?_⟩
        intro i hi he
        by_cases eq : i=s
        · rw [eq]; exact yes
        · exact h.at_pos i (by omega) he
      obtain ⟨l,r,hl,hr,run⟩ := ih rd
      exact ⟨l,r,by omega,hr,run⟩
    · obtain ⟨r,hr,run⟩ := extend_right h (by
        intro i hi
        rw [show i=s by omega]; exact yes)
      exact ⟨_,_,Nat.le_refl _,hr,run⟩

/-- Normalize a phase to any prescribed complete turn of V. -/
theorem shift (V : Line α) (s a : Nat) :
    ∃ t, a ≤ t ∧ t < a+V.p ∧ ∀ i, V.letter (t+i) = V.letter (s+i) := by
  let m := s+a*V.p-a
  let t := a+m%V.p
  have h := Nat.mod_lt m V.pos
  refine ⟨t,by unfold t; omega,by unfold t; omega,?_⟩
  intro i
  have le : a ≤ a*V.p := Nat.le_mul_of_pos_right _ V.pos
  have eq : t+i+m/V.p*V.p = s+i+a*V.p := by
    have hh := Nat.mod_add_div' m V.p
    have hm : m + a = s+a*V.p := by unfold m; omega
    unfold t; omega
  rw [← periodic_add_mul V.periodic (t+i) (m/V.p),eq,periodic_add_mul V.periodic]

/-- Move a long reading of the infinite stream to the fourth turn
of the finite window. Its maximal extension cannot escape the window. -/
theorem inside_of_match (hw : Reads w V q (q+10*V.p))
    (foreign : ¬D.family.current V) (hx : D.family.current x)
    (h : Match V x s B) (long : 2*x.p ≤ B) :
    ∃ y l n, D.family.current y ∧ y.p = x.p ∧ B ≤ n ∧ q < l ∧
      l+n < q+10*V.p ∧ Run w y l (l+n) := by
  have short : B < V.p+x.p := by
    apply Nat.lt_of_not_ge
    intro len
    exact foreign (eq_of_sum h len ▸ hx)
  obtain ⟨t,tl,tr,vt⟩ := shift V s (q+3*V.p)
  obtain ⟨y,cy,py,yt⟩ := D.translate hx s t
  have rd : Reads w y t (t+B) := by
    refine ⟨by omega,by have := hw.bound; omega,?_⟩
    intro i hi he
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [hw.at_pos _ (by omega) (by omega),vt,yt,h _ (by omega) (by omega)]
  obtain ⟨l,r,hl,hr,run⟩ := maximal rd
  have bound : min r (q+10*V.p) - max l q < V.p+y.p := by
    apply Nat.lt_of_not_ge
    intro le
    have cm : Match V y (max l q) (min r (q+10*V.p) - max l q) :=
      hw.common run.toReads (by omega) (by omega) (by omega) (by omega)
    exact foreign (eq_of_sum cm le ▸ cy)
  refine ⟨y,l,r-l,cy,py,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le (show l ≤ r by omega)]
  exact run

/-- The stream version, including portions crossing the seam. -/
theorem stream_bound (p : Partition D w q V.p c) (hw : Reads w V q (q+10*V.p))
    (foreign : ¬D.family.current V) (hx : D.family.current x)
    (h : Match V x s B) : B < 22*x.p ∧ (21*x.p ≤ V.p → B < 21*x.p) := by
  by_cases long : 2*x.p ≤ B
  · obtain ⟨y,l,n,cy,py,len,hl,hr,run⟩ := inside_of_match hw foreign hx h long
    have := run_bound p hw cy run hl hr
    omega
  · omega


/-- Exclusion of a new root in the window implies exclusion of its
stream in every phase. The key is literal rotation of a primitive root. -/
theorem foreign_of_nonroot (hb : b ∉ D.set)
    (hV : V.p = b.length)
    (hw : Reads (L++(List.replicate 10 b).flatten++R) V L.length (L.length+10*b.length)) :
    ¬D.family.current V := by
  rintro ⟨d,hd,r,rfl⟩
  change d.length = b.length at hV
  rw [← length_flatten_replicate] at hw
  have frac := (frac_iff (D.primitive _ hd) L (List.replicate 10 b).flatten R).mpr ⟨r,hw⟩
  obtain ⟨k,eq⟩ := Sec72.eq_rotate_pow_of_frac (k:=10) frac
    (by rw [length_flatten_replicate,hV])
  have rot := TowerGlue.flatten_replicate_inj (by decide : 1 ≤ 10) eq
  exact hb (rot ▸ D.rotate d hd k)

/-- The precise interior exclusion required from the marked-turn theorem. -/
def NoInner (C : RankCtx α) (w : List α) (q v c : Nat) : Prop :=
  ∀ L M R b, w = L++M++R → C.MaxOcc L M R → b ∈ C.Root → FracPower b M →
    q < L.length → L.length+M.length < q+10*v → M.length < c*b.length

/-- If there are no strictly internal c-marks on the finite word, the
whole periodic stream is c-free. This works for every c≥11. -/
theorem stream_free {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (hx : D.family.current x) (h : Match V x s B) : B < c*x.p := by
  apply Nat.lt_of_not_ge
  intro len
  have lo := Nat.mul_le_mul_right x.p threshold
  obtain ⟨y,l,n,cy,py,bnd,hl,hr,run⟩ := inside_of_match hw foreign hx h (by omega)
  obtain ⟨P,M,Q,b,eq,p₁,p₂,hb,pb,frac,maxOcc⟩ := split_run eqRoots cy run (by omega)
  have short := none _ _ _ _ eq maxOcc hb frac (by omega) (by omega)
  rw [pb,py] at short
  omega

/-- The "short" field for any arm lying in the window. -/
theorem arm_short {C : RankCtx α} (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (hx : D.family.current x) (h : Reads w x s t) (left : q ≤ s)
    (right : t ≤ q+10*V.p) : t < s+c*x.p := by
  have cm : Match V x s (t-s) := hw.common h left (Nat.le_refl _) right (Nat.le_refl _)
  have := stream_free eqRoots hw foreign none threshold hx cm
  omega
end Stream



section Projection
variable {C : RankCtx α} {q l r c : Nat} {V : Line α} {mark : Nat → Nat → Prop}

/-- The visible intersection [i,e) of an operand's mark with an arm.
Use the offset k in the original marked word. This handles even the
case when its uncut start would have a negative coordinate in w. -/
def VisibleMark (C : RankCtx α) (w : List α) (l r c i e : Nat) : Prop :=
  l ≤ i ∧ i < e ∧ e ≤ r ∧
    ∃ L M R b k, C.MaxOcc L M R ∧ b ∈ C.Root ∧ FracPower b M ∧ c*b.length ≤ M.length ∧
      k + (e-i) ≤ M.length ∧ (l < i → k = 0) ∧ (e < r → k + (e-i) = M.length) ∧
      ∀ j, j < e-i → w[i+j]? = M[k+j]?

/-- Supply the coordinate and length clauses of an arm from literal
clipped marks. The remaining input `separators` is the common-prefix
comparison lemma; this theorem does not assume it has been proved. -/
theorem projected_arm (eqRoots : D.set = C.Root)
    (hw : Reads w V q (q+10*V.p)) (foreign : ¬D.family.current V)
    (none : NoInner C w q V.p c) (threshold : 11 ≤ c)
    (left : q ≤ l) (right : r ≤ q+10*V.p)
    (visible : ∀ i e, mark i e → VisibleMark C w l r c i e)
    (separators : ∀ y, D.family.current y → ∀ z, l ≤ z → z+20*y.p ≤ r →
      Reads w y z (z+20*y.p) → ∃ L R, mark L R ∧ L < z+20*y.p ∧ z < R) :
    ArmWords D w l r c mark := by
  refine ⟨?_,?_,separators,fun i e m => (visible i e m).2.1⟩
  · intro i e m _ _
    obtain ⟨li,ie,er,L,M,R,b,k,_,hb,frac,len,klen,k₀,k₁,letters⟩ := visible i e m
    rw [← eqRoots] at hb
    have prim := D.primitive _ hb
    obtain ⟨u,rd⟩ := frac.letters
    obtain ⟨v,phase⟩ := align prim u k i
    rw [Nat.max_eq_right li,Nat.min_eq_right er]
    refine ⟨lineOf b prim v,⟨b,hb,v,rfl⟩,?_,⟨Nat.le_of_lt ie,by have := hw.bound; omega,?_⟩⟩
    · intro il re
      change i+c*b.length ≤ e
      have h₀ := k₀ il
      have h₁ := k₁ re
      omega
    · intro t hi ht
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [letters _ (by omega),rd _ (by omega),phase,lineOf_pw]
  · intro y cy i e il re read
    exact arm_short eqRoots hw foreign none threshold cy read (by omega) (by omega)
end Projection

end Burnside253.Windows

