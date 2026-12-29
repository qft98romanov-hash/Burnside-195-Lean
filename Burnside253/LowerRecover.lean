import Burnside253.LowerTrail
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Descending (Chain entry live site next silent)
open Burnside253.Step (withRoots)
open Square (Span Bar)
variable {m n k N i j q : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {hn : 1 ≤ n} {p : ℕ → ℕ} {O : Config m} {A : Chain}
    {g : Cube T (withRoots T) hn N p O} {L Z R : Wd m} {I : Span}

/-- Once the retained column reaches 92 periods, both comparison
endpoints have their literal widths.  Below this threshold the full
twelve-period estimate still holds, including in the adjusted band. -/
theorem Records.column_price (h : Records g A) (fixed : Incoming.ZeroTest A n)
    (hi : On N i) {a b : Bool} (best : Incoming.Best A n i a b) {s : ℕ}
    (col : (s : ℤ) ≤ (entry A i).F false false b)
    (base : (s : ℤ) ≤ (entry A i).F false false false) :
    (s : ℤ) ≤ (entry A i).F false true false + 12*p i ∧
    (a = false → (s : ℤ) ≤ (entry A i).F false true false ∨ s < 92*p i) := by
  have v := h.force_valid
  have li := h.isOn.mpr hi
  have act (d) : Incoming.Usable A n i d false := by
    have use := v.actual i d
    rwa [Incoming.zero_iff.mpr fixed] at use
  have lo := (v.rectangle li (act false) (act true) best).2.1 true
  have row := v.cheap li (act false) (.inr best.left) b false
  have bestPay := (v.pay_rectangle li (act false) (act true) best).2.1 true
  have rowPay := v.pay_cheap li (act false) (.inr best.left) b false
  rw [Incoming.pay_flip A i false b false false,Incoming.pay_flip A i false b false a] at rowPay
  have tail := Incoming.pay_band A i true false true false
  have front := Incoming.pay_band A i true false false b
  rw [Incoming.zero_iff.mpr fixed] at lo bestPay
  have per : (Incoming.paySite A i false).p = p i := h.period _ li
  simp only [site,Bool.false_eq_true,↓reduceIte,zero,Bool.not_false,Bool.not_true,
    h.period _ li,per] at lo row bestPay rowPay tail front
  constructor
  · omega
  rintro rfl
  omega

end Burnside253.Paths.Track
