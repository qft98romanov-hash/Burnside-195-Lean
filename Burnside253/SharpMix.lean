-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.SharpBase
import Burnside253.Extension

/-! At a turn, the common prefix cannot carry two fresh periods through
the start of either intervening occurrence. The old canonical product
can be prolonged by one complete relator using IH11. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows
open FreeGroup (invRev)
variable {m n k i f : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)} {D : RankData m}
    {hn : 1 ≤ n} {b K F G A B C L U R a S X V Y P Q : Wd m}
local notation "cv" => T.toTower.cls k

theorem collision (mix : PairMix T) (hb : Selection.Root T k b) (pos : 1 ≤ n)
    (fk : FracPower b K) (lk : 2*b.length ≤ K.length)
    (c1 : F++K++G ∈ T.Can k) (c2 : L++K++R ∈ T.Can k)
    (eq : cv (L++K++R) * cv F = cv L) : False := by
  obtain ⟨j,M,e⟩ := S44.rot_pow_prefix (k:=2) hb.prim.length_pos fk lk
  have r := hb.rotate pos le_rfl j
  obtain ⟨Z,cz,hz⟩ := r.short pos
  have one : F++(List.replicate 2 (b.rotate j)).flatten++(M++G) ∈ T.Can k := by
    rw [←e] at c1
    simpa only [List.append_assoc] using c1
  have two : L++(List.replicate 2 (b.rotate j)).flatten++(M++R) ∈ T.Can k := by
    rw [←e] at c2
    simpa only [List.append_assoc] using c2
  apply mix r.prim r.red r.fresh cz hz one two
  apply (T.toTower.cls_eq_one_iff _ _).mp
  rw [←List.append_assoc,List.append_assoc F _ M,e]
  rw [List.append_assoc L K R,T.toTower.cls_append,mul_assoc] at eq
  have gone : cv (K++R) * cv F = 1 := mul_left_cancel (a:=cv L) (by rwa [mul_one])
  rw [List.append_assoc,T.toTower.cls_append]
  exact mul_left_cancel (a:=cv (K++R)) (by rw [←mul_assoc,gone,one_mul,mul_one])

theorem prefix_collision (mix : PairMix T) (ca : A ∈ T.Can k)
    (cf : F++G++R ∈ T.Can k) (eq : cv A * cv F = cv X)
    {x : Line (Fin m × Bool)} (cx : (nextRoots T hn).family.current x)
    (same : SamePrefix A (X++G++Y) f) (run : Reads (X++G++Y) x i f)
    (early : i ≤ X.length) (late : X.length+2*x.p ≤ f) (big : 2*x.p ≤ G.length) :
    False := by
  obtain ⟨b,hb,t,rfl⟩ := cx
  change X.length+2*b.length ≤ f at late
  change 2*b.length ≤ G.length at big
  let K := G.take (2*b.length)
  have size : K.length = 2*b.length := by rw [List.length_take,Nat.min_eq_left big]
  have read : Reads (X++K++(G.drop (2*b.length)++Y))
      (lineOf b ((nextRoots T hn).primitive _ hb) t) i f := by
    unfold K
    simpa only [List.append_assoc,←List.append_assoc (G.take (2*b.length)),
      List.take_append_drop] using run
  have fk : FracPower b K := (frac_iff ((nextRoots T hn).primitive _ hb) X K _).mpr
    ⟨t,read.restrict early (by omega) (by omega)⟩
  have pre : X++K <+: X++G++Y :=
    ⟨G.drop (2*b.length)++Y,by
      unfold K
      rw [←List.append_assoc,List.append_assoc X,List.take_append_drop]⟩
  have old : X++K <+: A := by
    have kept : (X++G++Y).take f = A.take f := by
      apply List.ext_getElem?
      intro u
      by_cases lt : u < f
      · rw [List.getElem?_take_of_lt lt,List.getElem?_take_of_lt lt,same u lt]
      · rw [List.getElem?_eq_none (by rw [List.length_take];omega),
          List.getElem?_eq_none (by rw [List.length_take];omega)]
    have pref : X++K <+: (X++G++Y).take f :=
      List.prefix_of_prefix_length_le pre (List.take_prefix ..)
        (by rw [List.length_take,List.length_append,List.length_append,List.length_append];omega)
    rw [kept] at pref
    exact pref.trans (List.take_prefix ..)
  obtain ⟨C,e⟩ := old
  rw [←e] at ca eq
  have c1 : F++K++(G.drop (2*b.length)++R) ∈ T.Can k := by
    unfold K
    rw [←List.append_assoc,List.append_assoc F,List.take_append_drop]
    exact cf
  exact collision mix hb hn fk size.ge c1 ca eq

end Burnside253.Paths.Track
