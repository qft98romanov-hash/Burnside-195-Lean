-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.ViewFinish

/-! Exactly one missing induction hypothesis. Products227 uses only
literal cuts, while IH10At is the original decomposition statement. -/
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Action
open Burnside253.Step (withRoots)
open Decided (fixedWords rule227)
variable {m n k : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}

def Products227 (lb : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ A B, A ∈ fixedWords T → B ∈ fixedWords T → T.can k (A++B) ∉ fixedWords T →
    ProductCut T A B (rule227 lb T (A++B))

def IH10At (lb : 195 ≤ n) (T : TowerFull m n 10 0 (k : ℕ∞)) : Prop :=
  ∀ A B, A ∈ fixedWords T → B ∈ fixedWords T →
    ∃ d : Dec10 m, d.Holds n 10 0 (setData T (withRoots T)).Rel (rule227 lb T) (k+1) A B

theorem products_local_iff [Splice6 T] [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (odd : n%2 = 1) (sel : Selection.UpTo T k)
    (pos : 0 < k) (gate : Mix T ∨ 210 ≤ n) :
    Products227 lb T ↔ Local T {carrier T (fixedWords T) with can := rule227 lb T} := by
  have c := (Decided.fixed_spec227 lb odd sel pos).1
  constructor
  · intro pr
    constructor
    · intro A B ha hb bad
      exact (middle_iff_old _ _ (c.ih2 ha) (c.ih2 hb)).mpr (pr A B ha hb bad)
    · rintro A P mem ⟨Q,rfl⟩ _
      exact tail_free_iff.mpr (prefix_normal227 lb odd sel pos mem gate)
    · intro a pa cy fresh
      have ha : NewFree T a := ⟨pa,cy,fresh⟩
      exact ⟨fun _ _ _ _ x y _ => fixed_join227 lb ha x y le_rfl,
        fun _ _ x _ => fixed_join227 (d:=11) lb ha x x (by decide)⟩
  · intro loc A B ha hb bad
    exact (middle_iff_old _ _ (c.ih2 ha) (c.ih2 hb)).mp (loc.middle A B ha hb bad)

theorem products_iff_ih10 [Burnside253.Paths.Hub.Stable T] (lb : 195 ≤ n) (odd : n%2 = 1) (sel : Selection.UpTo T k)
    (pos : 0 < k) : Products227 lb T ↔ IH10At lb T := by
  have c := (Decided.fixed_spec227 lb odd sel pos).1
  constructor
  · intro pr A B ha hb
    refine c.three ?_ ha hb
    intro X Y hx hy
    by_cases old : T.can k (X++Y) ∈ fixedWords T
    · exact Middle.of_holds (c.product_old hx hy old)
    exact (middle_iff_old _ _ (c.ih2 hx) (c.ih2 hy)).mpr (pr X Y hx hy old)
  · intro ih A B ha hb _
    obtain ⟨d,h⟩ := ih A B ha hb
    exact (middle_iff_old T {carrier T (fixedWords T) with can := rule227 lb T}
      (c.ih2 ha) (c.ih2 hb)).mp (Middle.of_holds (d:=d) h)

end Burnside253.Paths.Hub
