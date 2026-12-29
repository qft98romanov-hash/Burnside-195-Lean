import Burnside253.SoftProtectTurn
import Burnside253.SoftOneResult
-- SPDX-License-Identifier: GPL-3.0-only

/-! The refined cuts also certify the one-sided tests. -/
namespace Burnside253.Paths.Track
open BurnsideOdd BurnsideOdd.Ind LocalGeometry Geometry Windows Hub WindowTurn
open Burnside253.Step (withRoots)
open FreeGroup (invRev)
variable {m n k i : ℕ} {T : TowerFull m n 10 0 (k : ℕ∞)}
    {one : 1 ≤ n} {L R U V W F G P Q D x y a E X Z M A B C : Wd m}
namespace Protect

theorem DetailedShape.exact_shape (h : DetailedShape T one X Z U M V) :
    ExactShape T one X Z U M V := by
  rcases h with free|⟨P,x,E,y,Q,a,i,px,yq,fit,rt,pre,old,occ,_,det⟩
  · exact .inr (.inl ⟨[],M,[],by simp,soft_nil,free,soft_nil⟩)
  rcases det with ⟨_,_,fr⟩ | ⟨v,d₁,d₂,d₃,H,e₁,e₂,e₃,v₀,Y,mid,hv,cut,_⟩ |
    ⟨H,B,Y,mid,_,hf,bf,yf,_⟩
  · exact .inl (.inr ⟨_,rt,fr⟩)
  · have eq := cut.hv
    subst v
    exact .inr (.inr ⟨P,x,E,y,Q,a,i,px,yq,fit,rt,pre,old,occ,_,_,_,_,_,_,_,hv,cut,mid⟩)
  exact .inr (.inl ⟨_,_,_,mid,hf,bf,yf⟩)

end Protect
end Burnside253.Paths.Track
