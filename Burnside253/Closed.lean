-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.WindowWords
import Burnside253.Lyndon

namespace Burnside253.Windows
open BurnsideOdd Burnside253.Geometry
variable {α : Type} {x y : Line α} {w b L M R : List α} {s t B : Nat}
  {D : Roots α} {C : RankCtx α}

def Closed (D : Roots α) (w : List α) (s t : ℕ) : Prop :=
  ∀ {y : Line α} {l r : ℕ}, D.family.current y → Reads w y l r →
    l ≤ s → t ≤ r → l = s ∧ t = r

theorem Closed.of_clean (hx : D.family.current x) (h : Run w x s t)
    {a : ℕ} (l : s ≤ a) (r : a+10*x.p ≤ t) (good : x.clean a) : Closed D w s t := by
  intro y u v hy q L R
  have eq : x = y := by
    by_contra ne
    have mt := h.common q (l:=a) (r:=a+10*x.p) l (by omega) r (by omega)
    apply mt.no_clean_left hx hy ne le_rfl _ good
    omega
  subst y
  constructor
  · by_contra! bad
    exact h.left (s-1) (by omega) (q.at_pos _ (by omega) (by omega))
  · by_contra! bad
    exact h.right (q.at_pos _ (by omega) (by omega))

theorem Closed.of_long (hx : D.family.current x) (h : Run w x s t)
    (long : s + 11*x.p ≤ t) : Closed D w s t := by
  obtain ⟨a,l,r,c⟩ := x.exists_clean_at s
  exact Closed.of_clean hx h l (by omega) c

theorem Closed.of_maxOcc (eqRoots : D.set = C.Root)
    (occ : C.MaxOcc L M R) : Closed D (L++M++R) L.length (L.length+M.length) := by
  rintro _ l r ⟨y,hy,i,rfl⟩ read le ge
  let U := L.drop l
  let V := R.take (r-(L.length+M.length))
  let P := L.take l
  let Q := R.drop (r-(L.length+M.length))
  have e : L = P++U := (List.take_append_drop ..).symm
  have f : R = V++Q := (List.take_append_drop ..).symm
  have fr : FracPower y (U++M++V) := by
    apply (frac_iff (D.primitive _ hy) P _ Q).mpr
    have a : P.length = l := by simp [P,Nat.min_eq_left le]
    have bd := read.bound
    simp only [List.length_append] at bd
    have b : P.length+(U++M++V).length = r := by
      simp only [a,U,V,List.length_append,List.length_take,List.length_drop]
      omega
    refine ⟨i,?_⟩
    rw [b,a,show P++(U++M++V)++Q = L++M++R by rw [e,f];simp only [List.append_assoc]]
    exact read
  obtain ⟨a,b⟩ := occ.2 U V P Q e f ⟨y,eqRoots ▸ hy,fr⟩
  have z := congrArg List.length a
  have z' := congrArg List.length b
  have := read.bound
  simp only [U,V,List.length_append,List.length_nil,List.length_take,List.length_drop] at *
  omega

theorem maxOcc_of_closed (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run (L++M++R) x L.length (L.length+M.length))
    (closed : Closed D (L++M++R) L.length (L.length+M.length)) : C.MaxOcc L M R := by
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
  obtain ⟨l,t⟩ := closed hy read (by omega) (by omega)
  exact ⟨List.eq_nil_of_length_eq_zero (by omega),List.eq_nil_of_length_eq_zero (by omega)⟩

theorem split_closed (eqRoots : D.set = C.Root) (hx : D.family.current x)
    (run : Run w x s (s+B)) (closed : Closed D w s (s+B)) :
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
  have maxOcc := maxOcc_of_closed eqRoots hx run' (by rw [←hw,left,middle];exact closed)
  obtain ⟨b,hb,r,rfl⟩ := hx
  exact ⟨L,M,R,b,hw,left,middle,eqRoots ▸ hb,rfl,
    (frac_iff (D.primitive _ hb) L M R).mpr ⟨r,run'.toReads⟩,maxOcc⟩

end Burnside253.Windows
