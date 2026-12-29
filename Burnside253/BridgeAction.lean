-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.OldHalves

/-! A partial chart with actions checked only at pairs of admissible
endpoints. For commutation we need the four corners of one rectangle
per point. The inverse test uses only one two-step backtrack. -/
namespace Burnside253.Action
open BurnsideOdd First
variable {m n k : ℕ} {R : ℕ∞} {Q : Type}
local notation "Letter" => Fin m × Bool

structure PartialChart (m : ℕ) (Q : Type) where
  F : Wd m → Q
  L : (Fin m × Bool) → Q → Q
  R : (Fin m × Bool) → Q → Q
  ok : Wd m → Prop
  left : ∀ A, ok A → ∀ x, ok (x::A) → L x (F A) = F (x::A)
  right : ∀ A, ok A → ∀ x, ok (A++[x]) → R x (F A) = F (A++[x])
  letter_ok : ∀ x, ok [x]
  free : ∀ A B, FreeGroup.mk A = FreeGroup.mk B → F A = F B
  cover : ∀ q, ∃ A, F A = q ∧ Readable ok A ∧
    ∀ x, ok (x::A) ∧ ok (li x::x::A) ∧ ok (A++[x]) ∧ ∀ y, ok (x::A++[y])

namespace PartialChart
variable (C : PartialChart m Q)

theorem undo (x : Letter) (q : Q) : C.L (li x) (C.L x q) = q := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  rw [C.left A (h _ (List.prefix_refl A)) x (adj x).1,
      C.left (x::A) (adj x).1 _ (adj x).2.1]
  apply C.free
  change FreeGroup.mk (FreeGroup.invRev [x] ++ ([x] ++ A)) = _
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, inv_mul_cancel_left]

theorem commute (x y : Letter) (q : Q) : C.L x (C.R y q) = C.R y (C.L x q) := by
  obtain ⟨A,rfl,h,adj⟩ := C.cover q
  have ok := h A (List.prefix_refl A)
  rw [C.right _ ok _ (adj y).2.2.1, C.left A ok _ (adj x).1,
    C.left (A++[y]) (adj y).2.2.1 _ ((adj x).2.2.2 y),
    C.right _ (adj x).1 _ ((adj x).2.2.2 y)]
  rfl

def perm (x : Letter) : Equiv.Perm Q where
  toFun := C.L x
  invFun := C.L (li x)
  left_inv := C.undo x
  right_inv q := by simpa only [li_li] using C.undo (li x) q

noncomputable def act : FreeGroup (Fin m) →* Equiv.Perm Q :=
  FreeGroup.lift (fun i => C.perm (i,true))

theorem letter (x : Letter) (q : Q) :
    C.act (FreeGroup.mk [x]) q = C.L x q := by
  rw [act,FreeGroup.lift_mk,List.map_singleton,List.prod_singleton]
  obtain ⟨_,b⟩ := x
  cases b <;> rfl

theorem act_cons (x : Letter) (A : Wd m) (q : Q) :
    C.act (FreeGroup.mk (x::A)) q = C.L x (C.act (FreeGroup.mk A) q) := by
  rw [show x :: A = [x] ++ A from rfl, ← FreeGroup.mul_mk,map_mul,
    Equiv.Perm.mul_apply, C.letter]

theorem comm_word (A : Wd m) (y : Letter) (q : Q) :
    C.act (FreeGroup.mk A) (C.R y q) = C.R y (C.act (FreeGroup.mk A) q) := by
  induction A with
  | nil => rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl, map_one]; rfl
  | cons x A ih => rw [C.act_cons, C.act_cons, ih, C.commute]

noncomputable def eval (A : Wd m) := C.act (FreeGroup.mk A) (C.F [])

theorem eval_nil : C.eval [] = C.F [] := by
  unfold eval
  rw [show FreeGroup.mk ([] : Wd m) = 1 from rfl,map_one]; rfl

theorem act_snoc (A : Wd m) (x : Letter) :
    C.eval (A ++ [x]) = C.R x (C.eval A) := by
  have e := C.right [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x (C.letter_ok x)
  have l := C.left [] (by
    obtain ⟨V,_,h,_⟩ := C.cover (C.F [])
    exact h [] List.nil_prefix) x (C.letter_ok x)
  unfold eval
  rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,C.letter,l]
  exact (congrArg (C.act (FreeGroup.mk A)) e.symm).trans (C.comm_word A x _)

theorem read (A : Wd m) (h : Readable C.ok A) : C.eval A = C.F A := by
  induction A using List.reverseRecOn with
  | nil => exact C.eval_nil
  | append_singleton A x ih =>
    have pre := List.prefix_append A [x]
    rw [C.act_snoc, ih (fun _ hp => h _ (hp.trans pre)), C.right _ (h A pre) x (h _ (List.prefix_refl _))]

theorem test (W : Wd m) (he : C.eval W = C.F []) :
    C.act (FreeGroup.mk W) = 1 := by
  ext q
  obtain ⟨A,rfl,h,-⟩ := C.cover q
  change C.act (FreeGroup.mk W) (C.F A) = C.F A
  rw [← C.read A h]
  clear h
  induction A using List.reverseRecOn with
  | nil => rw [C.eval_nil]; exact he
  | append_singleton A x ih => rw [C.act_snoc, C.comm_word, ih]

def Split (W : Wd m) : Prop :=
  ∃ P S : Wd m, W = P ++ S ∧ Readable C.ok P ∧ Readable C.ok (FreeGroup.invRev S) ∧
     C.F P = C.F (FreeGroup.invRev S)

theorem kill {W : Wd m} (hw : C.Split W) : C.act (FreeGroup.mk W) = 1 := by
  obtain ⟨P,S,rfl,hP,hS,e⟩ := hw
  have eq : C.eval P = C.eval (FreeGroup.invRev S) :=
    (C.read P hP).trans (e.trans (C.read _ hS).symm)
  have r : C.eval (S ++ P) = C.F [] := by
    unfold eval at *
    rw [← FreeGroup.mul_mk,map_mul,Equiv.Perm.mul_apply,eq,← FreeGroup.inv_mk,map_inv]
    exact Equiv.apply_symm_apply (C.act (FreeGroup.mk S)) _
  have h := C.test _ r
  rw [← FreeGroup.mul_mk,map_mul] at h ⊢
  exact mul_eq_one_comm.mp h

variable (U : Tower m n 10 0 R)

def Checks (k : ℕ) : Prop := ∀ j, j ≤ k → ∀ W ∈ U.Rel j, C.Split W

theorem factors (h : C.Checks U k) : U.N k ≤ C.act.ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨W,⟨j,hj,hw⟩,rfl⟩
  exact C.kill (h j hj W hw)

theorem agree (h : C.Checks U k) {A B : Wd m} (e : U.cls k A = U.cls k B) :
    C.eval A = C.eval B := by
  have he : (FreeGroup.mk A)⁻¹ * FreeGroup.mk B ∈ U.N k := QuotientGroup.eq.mp e
  have he' := MonoidHom.mem_ker.mp (C.factors U h he)
  rw [map_mul,map_inv,inv_mul_eq_one] at he'
  unfold eval
  rw [he']

variable (val : Q → Wd m)
def Sound (k : ℕ) : Prop := ∀ A, C.ok A → U.cls k (val (C.F A)) = U.cls k A

theorem correct (h : C.Sound U val k) (A : Wd m) :
    U.cls k (val (C.eval A)) = U.cls k A := by
  induction A with
  | nil =>
    rw [C.eval_nil]
    obtain ⟨V,_,r,_⟩ := C.cover (C.F [])
    exact h [] (r [] List.nil_prefix)
  | cons x A ih =>
    obtain ⟨B,hB,r,a⟩ := C.cover (C.eval A)
    have h0 := r B (List.prefix_refl _)
    have e : U.cls k B = U.cls k A := (h _ h0).symm.trans (by rw [hB]; exact ih)
    have e' : C.eval (x::A) = C.F (x::B) := by
      rw [show C.eval (x::A) = C.L x (C.eval A) from C.act_cons x A _, ← hB, C.left B h0 x (a x).1]
    rw [e',h _ (a x).1,show x :: B = [x]++B from rfl,show x :: A = [x]++A from rfl,
      U.cls_append, U.cls_append k [x] A, e]

end PartialChart
section Checks
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k : ℕ} {Q : Type} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)
variable (hn : 110 ≤ n) (sel : D.Rel = Selection.nextRel T k)
variable {a W P S A : Wd m}

include hn sel in
theorem partial_half_read {C : PartialChart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (ha : Selection.Root T k a) (hin : P <:+: (List.replicate n a).flatten)
    (short : 2*P.length ≤ (n+1)*a.length) : Readable C.ok P := by
  intro V h
  exact ok _ (half_bound T D hn sel ha (h.isInfix.trans hin) (by have := h.length_le; omega))

/-- F is unchanged by insertion of the inverse relator at an anchor
of at least (n-41)/2 periods between two words in the core. -/
def PartialAnchored (C : PartialChart m Q) : Prop :=
  ∀ (G V Y Z b : Wd m), Selection.Root T k b →
    V <+: (List.replicate n b).flatten → (n-41)*b.length ≤ 2*V.length →
    Core T D (G++V++Y) → Core T D Z →
    T.can k (G ++ FreeGroup.invRev (List.replicate n b).flatten ++ V ++ Y) = Z →
    C.F (G++V++Y) = C.F Z

include hn sel in
theorem partial_selected_split {C : PartialChart m Q} (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : PartialAnchored T D C)
    (ha : Selection.Root T k a) : C.Split (List.replicate n a).flatten := by
  let W := (List.replicate n a).flatten
  let P := W.take (W.length/2)
  let S := W.drop (W.length/2)
  have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
  have lens : n*a.length ≤ 2*P.length + a.length ∧
      2*P.length ≤ (n+1)*a.length ∧ 2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
    have := ha.prim.length_pos
    simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
      length_flatten_replicate,Nat.add_mul,one_mul]
    omega
  have hp : P <:+: (List.replicate n a).flatten := ⟨[],S,e.symm⟩
  have hs : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
    rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
    exact List.infix_append_left
  have hi := ha.inverse le_rfl
  refine ⟨P,S,e,partial_half_read T D hn sel ok ha hp lens.2.1, partial_half_read T D hn sel ok hi hs lens.2.2,?_⟩
  obtain ⟨B,V,X,G,Y,hP,hG,hB,hv⟩ := anchor T D hn sel ha e lens.1
  have hrot : V++X++S++B ∈ Selection.nextRel T k := by
    have w : W ∈ (setData T D).Rel (k+1) := by rw [setData_rel_succ,sel]; exact ⟨a,ha,rfl⟩
    have step := (selected_ih3 T D (by omega) sel).2.1 W w B.length
    have ew : W = B ++ (V++X++S) := by
      unfold W; rw [e,hP]; simp only [List.append_assoc]
    rw [ew,List.rotate_append_length_eq,setData_rel_succ,sel] at step
    exact step
  obtain ⟨b,hb,eb⟩ := hrot
  have eq : b.length = a.length := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < n by omega)
    have r := congrArg List.length eb
    have q := congrArg List.length e
    rw [hP] at q
    simp only [List.length_append,length_flatten_replicate] at r q
    omega
  have hV : V <+: (List.replicate n b).flatten :=
    ⟨X++S++B, by rw [← eb];simp only [List.append_assoc]⟩
  have hc := half_bound T D hn sel ha hp lens.2.1
  rw [old P,old (FreeGroup.invRev S),hG]
  rw [hG] at hc
  apply turn G V Y _ b hb hV (by rw [eq]; exact hv) hc (half_bound T D hn sel hi hs lens.2.2)
  apply (T.toTower.cls_eq_iff le_rfl).mp
  have tail : T.toTower.cls k V * T.toTower.cls k Y =
      T.toTower.cls k V * T.toTower.cls k X := by
    have h := T.toTower.cls_can le_rfl P
    rw [hG,hP] at h
    simp only [T.toTower.cls_append,hB,mul_assoc] at h
    exact mul_left_cancel h
  rw [← eb]
  simp only [T.toTower.cls_append,T.toTower.cls_invRev,hB,mul_assoc,tail]
  group

end Checks
section Old
open BurnsideOdd BurnsideOdd.Ind BurnsideOdd.S72 LocalGeometry
variable {m n k i r q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) {A a X Y : Wd m}

variable (hn : 195 ≤ n)
variable (D : RankData m) (sel : D.Rel = Selection.nextRel T k)
    (hs : Selection.UpTo T k) {Q : Type} {C : PartialChart m Q}

include hn sel hs in
theorem partial_prior_read (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (hi : i < k) (ha : (List.replicate n a).flatten ∈ T.Rel (i+1))
    (hin : X <:+: (List.replicate n a).flatten)
    (short : 2*X.length ≤ (n+1)*a.length) : Readable C.ok X := by
  intro V hv
  have ar : a ∈ Rt (setData T D).toTower (i+1) := by
    change (List.replicate n a).flatten ∈ (setData T D).Rel (i+1)
    rwa [setData_rel_of_le T D hi]
  have bd := old_half_bound (setData T D) hn (full_lists T hn D sel hs) hi ar
    (hv.isInfix.trans hin) (by have := hv.length_le;omega)
  rw [setData_can_of_le T D le_rfl, rt_eq T D] at bd
  exact ok V ⟨T.toTower.can_mem _ le_rfl _,bd.mono (by omega)⟩

include hn sel hs in
theorem partial_all_checks (ok : ∀ Z, Core T D (T.can k Z) → C.ok Z)
    (old : ∀ Z, C.F Z = C.F (T.can k Z)) (turn : PartialAnchored T D C) :
    C.Checks (setData T D).toTower (k+1) := by
  intro j hj W hw
  rcases Nat.eq_or_lt_of_le hj with e|lt
  · subst j
    rw [setData_rel_succ,sel] at hw
    obtain ⟨a,ha,rfl⟩ := hw
    exact partial_selected_split T D (by omega) sel ok old turn ha
  rw [setData_rel_of_le T D (show j ≤ k by omega)] at hw
  cases j with
  | zero =>
    rw [T.ih3_zero] at hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    have emp : Readable C.ok [] := by
      intro V hv
      obtain rfl := List.eq_nil_of_prefix_nil hv
      obtain ⟨Z,_,r,_⟩ := C.cover (C.F [])
      exact r _ List.nil_prefix
    exact ⟨[],[],rfl,emp,emp,rfl⟩
  | succ i =>
    have hi : i < k := by omega
    obtain ⟨a,pa,_,e⟩ := T.ih3_pow (i+1) (rk_mono hi le_rfl) (by omega) W hw
    subst W
    let W := (List.replicate n a).flatten
    let P := W.take (W.length/2)
    let S := W.drop (W.length/2)
    have e : (List.replicate n a).flatten = P++S := (List.take_append_drop _ _).symm
    have leng : 2*P.length ≤ (n+1)*a.length ∧
        2*(FreeGroup.invRev S).length ≤ (n+1)*(FreeGroup.invRev a).length := by
      have := pa.length_pos
      simp only [P,S,W,List.length_take,List.length_drop,FreeGroup.invRev_length,
        length_flatten_replicate,Nat.add_mul,one_mul]
      omega
    have hInv := T.ih3_inv _ (rk_mono hi le_rfl) _ hw
    rw [S41.invRev_pow] at hInv
    have his : FreeGroup.invRev S <:+: (List.replicate n (FreeGroup.invRev a)).flatten := by
      rw [← S41.invRev_pow,e,FreeGroup.invRev_append]
      exact List.infix_append_left
    refine ⟨P,S,e,partial_prior_read T hn D sel hs ok hi hw ⟨[],S,e.symm⟩ leng.1,
      partial_prior_read T hn D sel hs ok hi hInv his leng.2,?_⟩
    have hcls : T.toTower.cls k (List.replicate n a).flatten = 1 := by
      apply (T.toTower.cls_eq_one_iff _ _).mpr
      exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨i+1,hi,hw⟩)
    rw [e,T.toTower.cls_append] at hcls
    rw [old P,old (FreeGroup.invRev S)]
    apply congrArg C.F
    apply (T.toTower.cls_eq_iff le_rfl).mp
    rw [T.toTower.cls_invRev]
    exact eq_inv_of_mul_eq_one_left hcls

end Old
end Burnside253.Action
