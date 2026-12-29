-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.RepeatSlope

/-!
Sharper cyclic descent.  The estimate uses a fixed ten-period
reserve and turns simultaneously in successive old periods.
The condition k>d+50 permits n≥195 with k=n-72, or n≥193 with
k=n-71.  No choice mechanism in the next rank is needed.
-/
namespace Burnside253.Repeat
open BurnsideOdd BurnsideOdd.S72 BurnsideOdd.S72c BurnsideOdd.Ind
open FreeGroup (invRev)
open Pack10 Paths
variable {m n i : ℕ} {T : TowerFull m n 10 0 (i : ℕ∞)} {D : RankData m}
variable {a b A B E F H J L P Q R U V W X Y Z : Wd m}
variable {k d budget : ℕ}

/-- Uniform cyclic bound on the old period representing X. -/
theorem descent (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i)
    (hn : 188 ≤ n) (sum : k+d=n) (spare : 42 ≤ d) (gap : d+50 < k) :
    ShortPeriod (Vw T D) i k := by
  intro X live
  let S := Vw T D
  have small : 110 ≤ n := by omega
  have pos : 1 ≤ n := by omega
  have rel : S.Rel (i+1) = Selection.nextRel T i := (setData_rel_succ T D).trans sel
  have h3 := Selection.next_ih3 S pos le_rfl (fun _ hj => setData_rel_of_le T D hj) rel
  have h5 := root_independent pos sel
  obtain ⟨A,cy,again,c,low⟩ := minimum small sel live
  have a : FreeGroup.mk A ^ n ∉ relN S.Rel (i+1) := fun h => live (conj_pow_mem c h)
  have cheap (q : ℕ) (Y : Wd m) (g : Conj (relN S.Rel (i+1)) (A.rotate q) Y)
      (z : score (current T D) (S.can i Y)+20 < score (current T D) (A.rotate q)) :
      False :=
    z.not_ge (low q Y _ g (Slope.of_word small sel Y))
  have bound (j : ℕ) : Bounded S (i+1) (n-42) (prod A j) := by
    intro b W hb f sub
    by_contra! bad
    obtain ⟨q,b,hb,h⟩ := rotation_cases S h3 a hb f sub bad
    rcases h with ⟨Z,full⟩|⟨pref,len⟩
    · obtain ⟨Y,h,t⟩ := coarse S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 (d:=42) (by omega) (by decide) (by omega) cy hb full
      exact cheap _ _ h t
    · obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 (d:=42) (by omega) (by decide) (by omega) cy hb (pref.trans (S41.pow_prefix_pow _ (by omega))) len
      exact cheap _ _ h t
  refine ⟨A,cy,c,?_⟩
  intro j b W hb f sub
  by_contra! bad
  obtain ⟨q,b,hb,h⟩ := rotation_cases S h3 a hb f sub bad
  rcases h with ⟨Z,full⟩|⟨pref,len⟩
  · let H := prod b 10
    let U := prod b (k-10)
    have e : H++U++Z=A.rotate q := by
      unfold H U prod
      rw [←flatten_replicate_add,show 10+(k-10)=k by omega,full]
    have r : Selection.Root T i b := by
      change (List.replicate n b).flatten ∈ S.Rel (i+1) at hb
      rwa [rel,Selection.root_iff pos] at hb
    have aq : FreeGroup.mk (A.rotate q) ^ n ∉ relN S.Rel (i+1) :=
      fun h => a (conj_pow_mem (conj_rot A q) h)
    have proper : ¬ FracPower b (H++U++Z) := by
      rw [e]
      intro all
      obtain ⟨v,N,pre⟩ := S44b.frac_prefix_rot r.prim.length_pos all
      have cap := bound 2 b _ hb all (by rw [prod,S41.pow_two];exact rotate_infix_sq A q)
      have size := Nat.mul_le_mul_right b.length (show n-42 ≤ n by omega)
      have pref : A.rotate q <+: prod (b.rotate v) n :=
        S44b.prefix_pow_comparable pre (List.prefix_refl _)
          (by rw [length_flatten_replicate,List.length_rotate b v];exact cap.trans size)
      have len : (k-1)*(b.rotate v).length ≤ (A.rotate q).length := by
        rw [← full,List.length_append,length_flatten_replicate,List.length_rotate]
        exact (Nat.mul_le_mul_right b.length (Nat.sub_le k 1)).trans (Nat.le_add_right ..)
      obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
        small h3 h5 sum (by omega) (by omega) cy (rt_rot S h3 _ hb v) pref len
      exact cheap _ _ h t
    have w : Frame T D b H U Z k d := by
      refine ⟨hn,sel,r,sum,spare,gap,rfl,rfl,proper,by rwa [e],fun j => ?_⟩
      rw [e]
      exact bounded_infix (bound (j+1)) (rotation_infix A q j)
    have cy' := again.rotate q
    rw [←e] at cy'
    have upper := low q
    rw [←e] at upper
    exact w.cheap.not_ge (upper _ _ w.translated (w.repeated cy'))
  · obtain ⟨Y,h,t⟩ := wrap S (setData T D).ih7 (setData T D).ih12 le_rfl
      small h3 h5 sum (by omega) (by omega) cy hb (pref.trans (S41.pow_prefix_pow _ (by omega))) len
    exact cheap _ _ h t

theorem descent73 (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 195 ≤ n) :
    ShortPeriod (Vw T D) i (n-72) :=
  descent T D sel (by omega) (d:=72) (by omega) (by decide) (by omega)

theorem descent71 (T : TowerFull m n 10 0 (i : ℕ∞)) (D : RankData m)
    (sel : D.Rel = Selection.nextRel T i) (hn : 193 ≤ n) :
    ShortPeriod (Vw T D) i (n-71) :=
  descent T D sel (by omega) (d:=71) (by omega) (by decide) (by omega)

#print axioms descent73
#print axioms descent71
end Burnside253.Repeat
