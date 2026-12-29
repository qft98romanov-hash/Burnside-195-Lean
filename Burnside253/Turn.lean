-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.BaseTurn

/-! Realizing a based insertion on an actual maximal occurrence. -/
namespace Burnside253.Paths
open BurnsideOdd BurnsideOdd.Ind LocalGeometry BurnsideOdd.S72

/-- Extend on both sides, keeping the *position* of the initial reading.
Maximality quantifies over the entire root family. -/
theorem extend_occ {α : Type} (C : RankCtx α) (L V Y : List α) (h : C.IsFrac V) :
    ∃ X P Q Z, L = X++P ∧ Y = Q++Z ∧ C.MaxOcc X (P++V++Q) Z := by
  classical
  by_cases done : C.MaxOcc L V Y
  · exact ⟨L,[],[],Y,by simp,by simp,by simpa⟩
  have bad : ¬ ∀ x y L₀ R₀, L = L₀ ++ x → Y = y ++ R₀ → C.IsFrac (x ++ V ++ y) →
      x = [] ∧ y = [] := fun ht => done ⟨h,ht⟩
  push Not at bad
  obtain ⟨x,y,L₀,R₀,hx,hy,hf,ne⟩ := bad
  have lt : L₀.length+R₀.length < L.length+Y.length := by
    rw [hx,hy,List.length_append,List.length_append]
    by_contra! nge
    have xe := List.eq_nil_of_length_eq_zero (show x.length = 0 by omega)
    exact ne xe (List.eq_nil_of_length_eq_zero (by omega))
  obtain ⟨X,P,Q,Z,hl,hr,hm⟩ := extend_occ C L₀ (x++V++y) R₀ hf
  exact ⟨X,P++x,y++Q,Z,by rw [hx,hl,List.append_assoc],by rw [hy,hr,List.append_assoc],
    by simpa only [List.append_assoc] using hm⟩
termination_by L.length+Y.length

variable {m n k c q : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞)) (D : RankData m)

def FullTurn (c : ℕ) (A B : Wd m) : Prop :=
  ∃ L U R a S : Wd m, A = L++U++R ∧ Selection.Root T k a ∧
    ((setData T D).toTower.ctxS (k+1) 10).MaxOcc L U R ∧ U++S = (List.replicate n a).flatten ∧
    (n-c)*a.length ≤ 2*U.length ∧ T.can k (L++FreeGroup.invRev S++R) = B

variable {T D} {A B a V L Y : Wd m}

theorem at_root (sel : D.Rel = Selection.nextRel T k) (hn : 1 ≤ n) :
    a ∈ ((setData T D).toTower.ctxS (k+1) 10).Root ↔ Selection.Root T k a := by
  change (List.replicate n a).flatten ∈ (setData T D).Rel (k+1) ↔ _
  rw [setData_rel_succ,sel,Selection.root_iff hn]

theorem coincident {a b V : Wd m} (ha : Selection.Root T k a)
    (hb : Selection.Root T k b)
    (pa : V <+: (List.replicate n a).flatten)
    (pb : V <+: (List.replicate n b).flatten)
    (len : 11*a.length ≤ V.length) : a = b := by
  by_contra ne
  rcases le_total a.length b.length with le|le
  · have := (Selection.same_overlap ha hb ne le pa pb).1
    omega
  · have := (Selection.same_overlap hb ha (Ne.symm ne) le pb pa).1
    omega

theorem based_eq (T : TowerFull m n 10 0 (k : ℕ∞)) (X P V Q S Z : Wd m) :
    T.can k ((X++P)++FreeGroup.invRev (V++Q++S++P)++V++(Q++Z)) =
    T.can k (X++FreeGroup.invRev S++Z) := by
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem realize (sel : D.Rel = Selection.nextRel T k)
    (hc : c+22 ≤ n) (hq : q ≤ n)
    (ha : Strip T D q A) (ins : Insertion T c A B) : FullTurn T D c A B := by
  obtain ⟨L,V,Y,a,rfl,ra,hv,lv,rfl⟩ := ins
  have hn : 1 ≤ n := by omega
  have len : 11*a.length ≤ V.length := by
    have := Nat.mul_le_mul_right a.length (show 22 ≤ n-c by omega)
    omega
  obtain ⟨X,P,Q,Z,rfl,rfl,hm⟩ := extend_occ ((setData T D).toTower.ctxS (k+1) 10) L V Y
    ⟨a,(at_root sel hn).mpr ra,n,hv.isInfix⟩
  obtain ⟨b,hb,hf⟩ := hm.1
  have rb := (at_root sel hn).mp hb
  obtain ⟨j,M,pre⟩ := S44b.frac_prefix_rot rb.prim.length_pos hf
  have rb' := rb.rotate hn le_rfl j
  have eqA : X++P++V++(Q++Z) = X++(P++V++Q)++Z := by simp [List.append_assoc]
  have inc : P++V++Q <:+: X++P++V++(Q++Z) := ⟨X,Z,eqA.symm⟩
  have bound := ha.2 _ (show b ∈ roots D n by
    change (List.replicate n b).flatten ∈ D.Rel
    rw [sel]; exact ⟨b,rb,rfl⟩) _ inc hf
  have pre' : P++V++Q <+: (List.replicate n (b.rotate j)).flatten := by
    apply S44b.prefix_pow_comparable pre (List.prefix_refl _)
    rw [length_flatten_replicate,List.length_rotate]
    have := Nat.mul_le_mul_right b.length hq
    rw [Nat.add_mul] at bound
    omega
  obtain ⟨S,hs⟩ := pre'
  have rot : V++Q++S++P = (List.replicate n ((b.rotate j).rotate P.length)).flatten := by
    rw [← L515.pow_rotate rb'.prim.length_pos n P.length,← hs,
      List.append_assoc P V Q,List.append_assoc P (V++Q) S,List.rotate_append_length_eq]
  have e := coincident ra (rb'.rotate hn le_rfl P.length) hv
    (by rw [← rot];exact ⟨Q++S++P,by simp [List.append_assoc]⟩) len
  have per := congrArg List.length e
  rw [List.length_rotate] at per
  refine ⟨X,P++V++Q,Z,_,S,eqA,rb',hm,hs,?_,?_⟩
  · rw [← per,List.length_append,List.length_append]; omega
  · rw [e,← rot,based_eq]

theorem forget (turn : FullTurn T D c A B) : Insertion T c A B := by
  obtain ⟨L,U,R,a,S,rfl,ra,_,eq,len,rfl⟩ := turn
  refine ⟨L,U,R,a,rfl,ra,⟨S,eq⟩,len,?_⟩
  rw [← eq]
  apply (T.toTower.cls_eq_iff le_rfl).mp
  simp only [T.toTower.cls_append,T.toTower.cls_invRev]
  group

theorem insert_class (sel : D.Rel = Selection.nextRel T k) (ins : Insertion T c A B) :
    (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) A := by
  obtain ⟨L,V,Y,a,rfl,ra,_,_,rfl⟩ := ins
  let U := (setData T D).toTower
  have old (Z : Wd m) : U.cls (k+1) (T.can k Z) = U.cls (k+1) Z :=
    Eq.symm (QuotientGroup.eq.mpr (old_subgroup T D (T.toTower.can_equiv le_rfl _)))
  have e : U.cls (k+1) (List.replicate n a).flatten = 1 := by
    apply (U.cls_eq_one_iff _ _).mpr
    have h : (List.replicate n a).flatten ∈ U.Rel (k+1) := by
      rw [show U.Rel (k+1) = Selection.nextRel T k from (setData_rel_succ T D).trans sel]
      exact ⟨a,ra,rfl⟩
    exact Subgroup.subset_normalClosure (Set.mem_image_of_mem _ ⟨k+1,le_rfl,h⟩)
  rw [old]
  simp only [Tower.cls_append,Tower.cls_invRev,e,inv_one,mul_one]
  rfl

/-- The complementary segment survives old-rank normalization with loss
strictly less than twenty periods. The old triangles also give a reverse
insertion, with a root in the phase of the surviving segment. -/
theorem reverse_core (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) :
    ∃ L U R a S X V Y b : Wd m,
      A = L++U++R ∧ Selection.Root T k a ∧ U++S = (List.replicate n a).flatten ∧
      (n-c)*a.length ≤ 2*U.length ∧ T.can k (L++FreeGroup.invRev S++R) = B ∧
      B = X++V++Y ∧ Selection.Root T k b ∧ b.length = a.length ∧
      V <+: (List.replicate n b).flatten ∧
      n*a.length < U.length + V.length + 20*a.length ∧
      T.can k (X++FreeGroup.invRev (List.replicate n b).flatten++V++Y) = A := by
  obtain ⟨L,U,R,a,S,rfl,ra,hm,eq,len,rfl⟩ := turn
  let T' := setData T D
  have hn : 1 ≤ n := by omega
  have h3 := selected_ih3 T D hn sel
  have hs := T'.toTower.sideFree_zero k h3
  have ar := (at_root sel hn).mpr ra
  have ar' : (List.replicate n a).flatten ∈ T'.Rel (k+1) := ar
  have ac : L++U++R ∈ T'.Can k := by rw [setData_Can_of_le T D le_rfl]; exact ha.1
  have l₁ : 10*a.length ≤ U.length := by
    have := Nat.mul_le_mul_right a.length (show 20 ≤ n-c by omega)
    omega
  have l₂ : U.length+2*(10*a.length) ≤ n*a.length := by
    have r : a ∈ roots D n := by rw [← rt_eq T D]; exact ar
    have bound := ha.2 a r U ⟨L,R,rfl⟩ ⟨n,(show U <+: _ from ⟨S,eq⟩).isInfix⟩
    have := Nat.mul_le_mul_right a.length hq
    rw [Nat.add_mul] at bound this
    omega
  obtain ⟨L',d₁,d₂,d₃,V,e₁,e₂,e₃,R',hl,hr,ev,out,_,td,te⟩ :=
    T'.lemma_4_25_tw le_rfl h3 hs ar' ac
      (fun l x ex f => by
        have bad := (hm.2 [x] [] l R ex rfl ⟨a,ar,by simpa using f⟩).1
        contradiction)
      (fun r x ex f => by
        have bad := (hm.2 [] [x] L r (by simp) ex ⟨a,ar,by simpa using f⟩).2
        contradiction) eq l₁ l₂
  rw [setData_can_of_le T D le_rfl] at out
  have ri := ra.inverse le_rfl
  have inv : (List.replicate n (FreeGroup.invRev a)).flatten =
      d₂++V++e₁++FreeGroup.invRev U := by
    rw [← S41.invRev_pow,← eq,FreeGroup.invRev_append,ev]
  let b := (FreeGroup.invRev a).rotate d₂.length
  have bpow : (List.replicate n b).flatten = V++e₁++FreeGroup.invRev U++d₂ := by
    unfold b
    rw [← L515.pow_rotate ri.prim.length_pos n d₂.length,inv]
    simp only [List.append_assoc]
    rw [List.rotate_append_length_eq]
    simp only [List.append_assoc]
  have invrt : FreeGroup.invRev a ∈ Rt T'.toTower (k+1) := (at_root sel hn).mpr ri
  have fv : FracPower (FreeGroup.invRev a) (d₂++V++e₁) :=
    ⟨n,[],FreeGroup.invRev U,inv.symm⟩
  have short {J : Wd m} (fj : T'.toTower.Free k J) (sub : J <:+: d₂++V++e₁) :
      J.length < 10*a.length := by
    have h := Sec72.Free.bnd (rt_rot _ h3) invrt ((tfree_iff _ _ _).mp fj)
      J List.infix_rfl (Sec72.fracPower_infix fv sub)
    rwa [FreeGroup.invRev_length] at h
  have ld := short (hs _ _ _ td).2.1 (List.infix_append_left.trans List.infix_append_left)
  have le := short (hs _ _ _ te).1 List.infix_append_right
  refine ⟨L,U,R,a,S,L'++d₃,V,e₃++R',b,rfl,ra,eq,len,rfl,by rw [out,List.append_assoc (L'++d₃++V)],
    ri.rotate hn le_rfl _,by simp [b],?_,?_,?_⟩
  · rw [bpow]; exact ⟨e₁++FreeGroup.invRev U++d₂,by simp [List.append_assoc]⟩
  · have h := congrArg List.length inv
    simp only [length_flatten_replicate,FreeGroup.invRev_length,List.length_append] at h
    omega
  · have ed := T'.toTower.triAt_cls td
    have ee := T'.toTower.triAt_cls te
    rw [← T.ih6 k le_rfl _ ha.1,← setData_can_of_le T D le_rfl]
    apply (T'.toTower.cls_eq_iff le_rfl).mp
    rw [hl,hr,bpow]
    simp only [T'.toTower.cls_append,T'.toTower.cls_invRev,← ed,← ee]
    group


/-- In one direction the edge has a reading of at least H−10 periods. -/
theorem orient (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) :
    Insertion T 20 A B ∨ Insertion T 20 B A := by
  obtain ⟨L,U,R,a,S,X,V,Y,b,ea,ra,eq,_,eb,ev,rb,lb,pv,lt,ret⟩ :=
    reverse_core sel hc hq ha turn
  by_cases big : (n-20)*a.length ≤ 2*U.length
  · left
    refine ⟨L,U,R,a,ea,ra,⟨S,eq⟩,big,?_⟩
    rw [← eb,← eq]
    apply (T.toTower.cls_eq_iff le_rfl).mp
    simp only [T.toTower.cls_append,T.toTower.cls_invRev]
    group
  · right
    refine ⟨X,V,Y,b,ev,rb,pv,?_,ret⟩
    rw [lb,Nat.sub_mul]
    rw [Nat.sub_mul] at big
    omega

theorem insertion_source (hc : c < n) (ins : Insertion T c A B) : A ≠ [] := by
  obtain ⟨L,V,Y,a,rfl,ra,_,len,_⟩ := ins
  have := Nat.mul_pos (show 0 < n-c by omega) ra.prim.length_pos
  intro e
  have eq := congrArg List.length e
  simp only [List.length_append,List.length_nil] at eq
  omega

theorem turn_target (sel : D.Rel = Selection.nextRel T k)
    (hc : c+20 ≤ n) (hq : q+40 ≤ n)
    (ha : Strip T D q A) (turn : FullTurn T D c A B) : B ≠ [] := by
  obtain ⟨L,U,R,a,S,X,V,Y,b,ea,ra,eq,_,_,ev,_,_,_,lt,_⟩ :=
    reverse_core sel hc hq ha turn
  have ar : a ∈ roots D n := by
    change (List.replicate n a).flatten ∈ D.Rel
    rw [sel]; exact ⟨a,ra,rfl⟩
  have bound := ha.2 _ ar U ⟨L,R,ea.symm⟩ ⟨n,(show U <+: _ from ⟨S,eq⟩).isInfix⟩
  have := Nat.mul_le_mul_right a.length hq
  rw [Nat.add_mul] at bound this
  intro bad
  rw [bad] at ev
  have ed := congrArg List.length ev
  simp only [List.length_append,List.length_nil] at ed
  omega

variable (T D)

/-- Both endpoints in the specified domain, at least eleven whole
periods on the starting side. -/
def Move (q : ℕ) (A B : Wd m) : Prop :=
  Strip T D q A ∧ Strip T D q B ∧ FullTurn T D (n-22) A B

def Connected (q : ℕ) := Relation.EqvGen (Move T D q)

variable {T D}

theorem invariant (sel : D.Rel = Selection.nextRel T k)
    (hq : q+40 ≤ n) (path : Connected T D q A B) :
    (setData T D).toTower.cls (k+1) B = (setData T D).toTower.cls (k+1) A ∧
    (A ≠ [] ↔ B ≠ []) := by
  induction path with
  | rel a b h =>
    have ins := forget h.2.2
    exact ⟨insert_class sel ins,iff_of_true (insertion_source (by omega) ins)
      (turn_target sel (by omega) hq h.1 h.2.2)⟩
  | refl => exact ⟨rfl,Iff.rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih'.1.trans ih.1,ih.2.trans ih'.2⟩

end Burnside253.Paths
