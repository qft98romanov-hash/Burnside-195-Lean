-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.NearFork
namespace Burnside253.Paths.WindowTurn
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub Track
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
  {F H R a S X Y C W b P V Q : Wd m}

def ForkPay (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ {a b C W I : Wd m}, Selection.Root T k a → Selection.Root T k b →
    a.length < b.length → C++W <+: (List.replicate n a).flatten →
    115*a.length < C.length+W.length → FracPower b W →
    I <+: (List.replicate n a).flatten → I.length < 2*a.length →
    C.length < I.length + 103*a.length →
    (∀ {L R P Q : Wd m}, L++I++R ∈ T.Can k → P++I++Q ∈ T.Can k →
      FreeGroup.mk (L++I++Q) ∉ relN T.Rel k) ∨
    (∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U))))

private theorem pair_cut (P Q : Wd m) : ∃ L I R, P = L++I ∧ Q=invRev I++R ∧
    ∀ c X Y, L=X++[c] → R=invRev [c]++Y → False := by
  by_cases step : ∃ c X Y, P=X++[c] ∧ Q=invRev [c]++Y
  · obtain ⟨c,X,Y,rfl,rfl⟩ := step
    obtain ⟨L,I,R,h,g,test⟩ := pair_cut X Y
    exact ⟨L,I++[c],R,by rw [h,List.append_assoc],by rw [FreeGroup.invRev_append,g,List.append_assoc],test⟩
  exact ⟨P,[],Q,by simp,by simp [invRev], fun c X Y u v => step ⟨c,X,Y,u,v⟩⟩
termination_by P.length
decreasing_by simp_all only [List.length_append,List.length_singleton];omega

theorem near_limit (one : 1 ≤ n) (ha : Selection.Root T k a) (hb : Selection.Root T k b)
    (ne : a.length < b.length) (fa : FracPower a W) (fb : FracPower b W) :
    W.length < 11*a.length := by
  obtain ⟨r,x⟩ := (frac_iff ha.prim [] W []).mp fa
  obtain ⟨s,y⟩ := (frac_iff hb.prim [] W []).mp fb
  have cx : (nextRoots T one).family.current (lineOf a ha.prim r) := ⟨_,ha,r,rfl⟩
  have cy : (nextRoots T one).family.current (lineOf b hb.prim s) := ⟨_,hb,s,rfl⟩
  have diff : lineOf a ha.prim r ≠ lineOf b hb.prim s := fun e =>
    ne.ne (congrArg Line.p e)
  have z := (overlap cx cy diff (x.common y le_rfl le_rfl le_rfl le_rfl)).1
  rw [Nat.add_sub_cancel_left] at z
  exact z

private theorem pair_join {J U Z : Wd m} (fv : 0 < V.length) (fj : 0 < J.length)
    (test : ∀ c X Y, Z++V=X++[c] → J=invRev [c]++Y → False) :
    ∀ c X Y, F++Z++V=X++[c] → J++U=invRev [c]++Y → False := by
  intro c X Y u v
  rw [List.append_assoc] at u
  have lt : [c] <:+ Z++V := List.suffix_of_suffix_length_le
    (show [c] <:+ F++(Z++V) from ⟨X,u.symm⟩) (List.suffix_append _ _)
    (by rw [List.length_singleton,List.length_append];omega)
  have rt : invRev [c] <+: J := List.prefix_of_prefix_length_le
    (show invRev [c] <+: J++U from ⟨Y,v.symm⟩) (List.prefix_append _ _)
    (by rw [FreeGroup.invRev_length,List.length_singleton];omega)
  obtain ⟨L,l⟩ := lt
  obtain ⟨R,r⟩ := rt
  exact test c L R l.symm r.symm

theorem RecoverArm.no_high (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 115*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 10*a.length < W.length)
    (sh : H.length ≤ 95*a.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take 1 <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := pair_cut C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large
  have ls : L <+: (List.replicate n a).flatten := (List.prefix_append L I).trans
    ((List.prefix_append _ _).trans (by rw [← c];exact sub))
  obtain ⟨V,hv⟩ := List.prefix_of_prefix_length_le
    (show H <+: (List.replicate n a).flatten from ⟨S,ready.eq⟩) ls (by omega)
  have size := congrArg List.length hv
  rw [List.length_append] at size
  have pv : FracPower a V := ⟨n,(show V <:+: L by rw [←hv];exact List.infix_append_right).trans ls.isInfix⟩
  have pJ : FracPower (invRev b) J' := Sec72.fracPower_infix (fracPower_invRev pow) (by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,j]
    exact List.infix_append_right.trans List.infix_append_right)
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have before := back pv (by omega) pJ (by omega) old other (pair_join (by omega) (by omega) test)
  rw [eq] at before
  obtain ⟨Z,z⟩ := before
  have rv : V.take 1++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have suffix : H++V.take 1 <+: L := ⟨V.drop 1,by rw [List.append_assoc,List.take_append_drop,hv]⟩
  have yes : FracPower a (H++V.take 1) := ⟨n,(suffix.trans ls).isInfix⟩
  have vanish := (ready.maximal.2 [] (V.take 1) F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl ready.pos).mpr ready.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_take,List.length_nil] at bad
  omega

theorem RecoverArm.no_five (h : RecoverArm T (F++H++R) (F++C) W b)
    (ready : Ready T (withRoots T) F H R a S)
    (sub : C++W <+: (List.replicate n a).flatten)
    (large : 111*a.length < C.length+W.length)
    (hb : Selection.Root T k b) (lt : a.length < b.length)
    (a1 : 10*a.length < W.length)
    (sh : H.length ≤ 95*a.length)
    (back : ∀ {F V J K U : Wd m}, FracPower a V → 8*a.length < V.length →
      FracPower (invRev b) J → 9*b.length ≤ J.length →
      F++V++K ∈ T.Can k → invRev K++(J++U) ∈ T.Can k →
      (∀ c X Y, F++V=X++[c] → J++U=invRev [c]++Y → False) →
      F++V.take (3*a.length+1) <+: T.can k ((F++V++K)++(invRev K++(J++U)))) : False := by
  obtain ⟨K,J,U,old,other,pow,wide,eq⟩ := h
  obtain ⟨L,I,J',c,j,test⟩ := pair_cut C J
  have fis : I++W <:+: C++W := by rw [c,List.append_assoc];exact List.infix_append_right
  have pf : FracPower a (I++W) := ⟨n,fis.trans sub.isInfix⟩
  have pg := Sec72.fracPower_infix pow (show I++W <:+: invRev J++W by
    rw [j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc];exact List.infix_append_right)
  have cap := near_limit ready.pos ready.root hb lt pf pg
  rw [List.length_append] at cap
  rw [j,List.length_append,FreeGroup.invRev_length] at wide
  rw [c,List.length_append] at large
  have ls : L <+: (List.replicate n a).flatten := (List.prefix_append L I).trans
    ((List.prefix_append _ _).trans (by rw [← c];exact sub))
  obtain ⟨V,hv⟩ := List.prefix_of_prefix_length_le
    (show H <+: (List.replicate n a).flatten from ⟨S,ready.eq⟩) ls (by omega)
  have size := congrArg List.length hv
  rw [List.length_append] at size
  have pv : FracPower a V := ⟨n,(show V <:+: L by rw [←hv];exact List.infix_append_right).trans ls.isInfix⟩
  have pJ : FracPower (invRev b) J' := Sec72.fracPower_infix (fracPower_invRev pow) (by
    rw [FreeGroup.invRev_append,FreeGroup.invRev_invRev,j]
    exact List.infix_append_right.trans List.infix_append_right)
  let T₀ := I++W++invRev K
  have eL : F++C++W++invRev K = F++H++V++T₀ := by simp only [T₀,c,←hv,List.append_assoc]
  have eR : K++invRev W++(J++U) = invRev T₀++(J'++U) := by
    simp only [T₀,j,FreeGroup.invRev_append,FreeGroup.invRev_invRev,List.append_assoc]
  rw [eL,eR] at eq
  rw [eL] at old
  rw [eR] at other
  rw [←hv] at test
  have lower := ready.large
  let H₀ := H.take (H.length-3*a.length)
  let H₁ := H.drop (H.length-3*a.length)
  have split : H₀++H₁=H := List.take_append_drop ..
  have len₁ : H₁.length = 3*a.length := by unfold H₁;rw [List.length_drop];omega
  have len₀ := congrArg List.length split
  rw [List.length_append] at len₀
  have piece : H₁++V <:+ L := by
    refine ⟨H₀,?_⟩
    rw [←List.append_assoc,split,hv]
  have pv' : FracPower a (H₁++V) := ⟨n,piece.isInfix.trans ls.isInfix⟩
  have adj : F++H₀++(H₁++V) = F++H++V := by rw [←List.append_assoc,List.append_assoc F,split]
  have ban := pair_join (F:=F) (U:=U) (by omega) (by omega) test
  rw [←adj] at old ban
  have before := back pv' (by rw [List.length_append];omega) pJ (by omega) old other ban
  rw [adj,show 3*a.length+1=H₁.length+1 by omega,List.take_length_add_append,
    ←List.append_assoc,List.append_assoc F H₀,split] at before
  rw [eq] at before
  obtain ⟨Z,z⟩ := before
  have rv : V.take 1++Z = R := by rw [List.append_assoc] at z;exact List.append_cancel_left z
  have suffix : H++V.take 1 <+: L := ⟨V.drop 1,by rw [List.append_assoc,List.take_append_drop,hv]⟩
  have yes : FracPower a (H++V.take 1) := ⟨n,(suffix.trans ls).isInfix⟩
  have vanish := (ready.maximal.2 [] (V.take 1) F Z (by simp) rv.symm
    ⟨a,(at_root (D:=withRoots T) rfl ready.pos).mpr ready.root,by simpa using yes⟩).2
  have bad := congrArg List.length vanish
  rw [List.length_take,List.length_nil] at bad
  omega

#print axioms RecoverArm.no_five
end Burnside253.Paths.WindowTurn
