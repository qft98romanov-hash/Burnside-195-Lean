-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.FastOrigin
import Burnside253.FastLast
import Burnside253.FastRank
import Burnside253.CheapSeam

/-! Closing the rank induction and the free Burnside group theorem.
The possible failure of the product axiom supplies a donor. Either
orientation forces exactly the prefix ruled out by the preceding rank. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}


open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
theorem FastFault.impossible [Burnside253.Paths.Hub.Stable T] [Burnside253.Paths.Track.FlipGuard T] [NarrowBound T] {hn : 195 ≤ n} (z : FastFault T hn)
    (cap : PreciseOrigin T (T.dec k z.X z.Z).A' (T.dec k z.X z.Z).D₃
      (T.dec k z.X z.Z).B' z.U z.M z.V)
    (extra : DonorShape T (by omega) z.X z.Z z.U z.M z.V)
    (guard : OneSafe T (by omega) z.X z.Z z.U z.M z.V)
    (typed : Protect.DetailedShape T (by omega) z.X z.Z z.U z.M z.V) : False := by
  have shape := extra.soft
  obtain ⟨st,a,P,Q,i,mark⟩ := z.soft_mark (z.soft cap)
  obtain ⟨j,t,s,h⟩ := z.exposed shape mark
  have old : z.O.w ∈ T.Can k := by rw [z.word];exact z.prep.band.1
  obtain ⟨c,π,c',π',d,e,b,b',spread⟩ := h.spread st
  have zero := spread.only_zeroFast hn z.left z.right z.pre z.suf shape typed guard
  rcases spread.no_returnFast hn z.left z.right z.pre z.suf zero with ⟨donor,fail⟩|⟨donor,fail⟩
  · exact fail (spread.receive_rightFast hn z.left z.right z.pre old extra zero donor
      (fun hit early late => z.donor_left_ne shape typed guard st spread zero donor hit early late))
  exact fail (spread.receive_leftFast hn z.left z.right z.suf old extra zero donor
    (fun hit early late => z.donor_right_ne shape typed guard st spread zero donor hit early late))


theorem product_fast {T : TowerFull 2 n 10 0 (k : ℕ∞)} (hn : 195 ≤ n) (ho : n%2 = 1)
    (hs : Selection.UpTo T k) (hk : 0 < k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    IH10At (by omega) T := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have lb : 195 ≤ n := by omega
  have old := (Decided.fixed_spec227 lb ho hs hk).1
  apply (products_iff_ih10 (by omega) ho hs hk).mp
  intro X Z ha hb change
  apply (product_iff_inherited (by omega)
    (T.toTower.mem_can_isReduced le_rfl ((Decided.spec227 lb T (X++Z)).result227 lb).1.1)).mpr
  intro W hw hm F G eq
  by_contra! miss
  let d := T.dec k X Z
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨I,J,K,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,px,yq,prep,precise,extra,guard,typed⟩ := p.reshape_precise_product hn cap ha hb
  have ml : ¬ ReachesLeft (rule227 lb T (X++Z)) d.A' F :=
    fun ⟨P,h,q,e⟩ => miss.1 ⟨P,h,q.trans (List.prefix_append _ _),e⟩
  have mr : ¬ ReachesRight (rule227 lb T (X++Z)) d.B' G :=
    fun ⟨P,h,q,e⟩ => miss.2 ⟨P,h,q.trans (List.suffix_append _ _),e⟩
  have window := prep.origin.clear201 (one:=by omega) mix (by omega) pre suf tri.2.2.1
  have short : Stream32 T (by omega) W := prep.stream32_233 (.inl mix) (by omega) ha hb pre suf ml mr eq hw window typed.splitCenter
  have ml' : ¬ ReachesLeft (rule227 lb T (X++Z)) U F := fun ⟨P,h,q,e⟩ => ml ⟨P,h,q.trans prep.left,e⟩
  have mr' : ¬ ReachesRight (rule227 lb T (X++Z)) V G := fun ⟨P,h,q,e⟩ => mr ⟨P,h,q.trans prep.right,e⟩
  have comp := prep.output
  generalize word : U++M++V = B at comp
  generalize out : rule227 lb T (X++Z) = D at comp
  obtain @⟨N,p,O,_,A,g,ix,h,tg⟩ := comp
  rw [out] at prep ml' mr'
  rw [show Decided.normalize227 lb T (X++Z) = _ from out] at eq miss
  have none := h.inner_empty_233 ix tg (by omega) ha hb px yq word.symm prep.seam
    (Stream32.to53 short) eq ml' mr' ((Stream32.to53 short).2 eq) (.inl mix) hw.1 (by rwa [word.symm])
  let z : FastFault T hn := ⟨X,Z,ha,hb,change,W,hw,hm,short,F,G,U,M,V,px,yq,N,p,O,A,g,ix,h,tg,
    word.symm,out,prep,eq,miss.1,miss.2,none⟩
  exact z.impossible precise extra guard typed
end Burnside253.Paths.Hub

namespace Burnside253
open BurnsideOdd
def Local195 : Prop := ∀ (j : ℕ) (T : TowerFull 2 195 10 0 ((j+1 : ℕ) : ℕ∞)),
    Selection.UpTo T (j+1) → Paths.Hub.Mix T → Paths.Hub.Splice6 T → Paths.WindowTurn.NearPay T

theorem at195_of_local (h : Local195) : Infinite (BurnsideOdd.Burnside 2 195) :=
  Paths.Hub.via_six (by decide) (by decide) (fun j T hs mix six =>
    Paths.Hub.product_fast (by decide) (by decide) hs (Nat.succ_pos j) mix six (h j T hs mix six))

#print axioms at195_of_local
end Burnside253
