-- SPDX-License-Identifier: GPL-3.0-only
import Burnside253.QuietPiece
import Burnside253.QuietClear
import Burnside253.FastProduct
namespace Burnside253.Paths.Hub
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Windows Geometry Track WindowTurn
variable {n k : ℕ} {T : TowerFull 2 n 10 0 (k : ℕ∞)}

theorem quiet_product (hn : 195≤n) (ho : n%2=1)
    (hs : Selection.UpTo T k) (hk : 0<k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    QuietPrevious T hn := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have old := (Decided.fixed_spec227 hn ho hs hk).1
  intro X Z ha hb
  let d := T.dec k X Z
  obtain ⟨_,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨_,_,_,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,_,_,prep,_,_,_,typed⟩ := p.reshape_precise_product hn cap ha hb
  exact ⟨d.A',d.D₃,d.B',U,M,V,pre,suf,prep,typed.quietCenter⟩

#print axioms quiet_product

theorem quiet_clear (hn : 195≤n) (ho : n%2=1)
    (hs : Selection.UpTo T k) (hk : 0<k) (mix : Mix T) (six : Splice6 T) (fork : NearPay T) :
    QuietClear T hn := by
  letI : ForkActive T := ⟨fork⟩
  letI : Stable T := ⟨mix,hn,ho,hs,hk⟩
  letI : Splice6 T := six
  letI : NarrowBound T := ⟨mix,ho⟩
  letI : FlipGuard T := ⟨six,mix⟩
  have old := (Decided.fixed_spec227 hn ho hs hk).1
  intro X Z ha hb
  let d := T.dec k X Z
  obtain ⟨tri,ea,eb,_,_⟩ := T.ih10 _ le_rfl _ _ (old.ih2 ha) (old.ih2 hb)
  have pre : d.A' <+: X := ⟨d.D₁++d.X,by rw [← List.append_assoc];exact ea.symm⟩
  have suf : d.B' <:+ Z := ⟨_,eb.symm⟩
  obtain ⟨_,_,_,p,cap⟩ := prepare_product229_strong mix hn ho hs hk ha hb
  obtain ⟨U,M,V,_,_,_,prep,_,_,_,typed⟩ := p.reshape_precise_product hn cap ha hb
  exact ⟨d.A',d.D₃,d.B',U,M,V,pre,suf,prep,typed.quietCenter,
    prep.origin.clear201 (one:=by omega) mix (by omega) pre suf tri.2.2.1⟩

#print axioms quiet_clear
end Burnside253.Paths.Hub
