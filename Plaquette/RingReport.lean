module

public import Plaquette.RingLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A continuous, strictly increasing equation of state selects the canonical width uniquely. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open Track Square Cellar Cellar.Wire Coarse.Choices

theorem same_width : Equivalence := by
  unfold Equivalence
  filter_upwards [Track.suitable,fixed_electrons] with c hc hC
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Cable.lengths (Track.capacity_big hc))
  filter_upwards [eventually_ge_atTop N,hC] with a ha hA
  let r := 4*a+3
  let q := (a+1)*c
  filter_upwards [Track.provisions hc r q,Tide.thick c r q,hA] with m hm ht hM
  obtain ⟨B⟩ := hm
  obtain ⟨hc',_,g₁,_,hg₁,_,_,hcan⟩ := hM
  refine ⟨hc',B.population,min g₁ (min B.cutoff (Hydro.cap (Label m))),
    lt_min hg₁ (lt_min B.positive (Hydro.cap_pos _)),?_⟩
  intro U d hu hU hd hD
  obtain ⟨l,hl⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  have hb : |Local.bias l U d| ≤ 3 := by
    rw [Local.bias,abs_le]
    constructor <;> linarith only [hl.bound22.1,hl.bound22.2,hl.bound44.1,hl.bound44.2]
  refine ⟨l.X,l.Y,Local.J l U d,Local.anis l U d,Local.bias l U d,chemical_center hl,
    hl.exchange.1,hl.J_upper,hl.exchange.2.1,hl.exchange.2.2,hb,?_⟩
  intro g lam β hg hg' h₁ h₂ hβ hv hv'
  obtain ⟨w,s,hs⟩ := Crown.settings hl hv hv' (γ:=0) (by norm_num)
  obtain ⟨hcut,hcap⟩ := le_min_iff.mp (le_min_iff.mp hg').2
  let P : Tuning := ⟨l,U,d,0,lam,β,g,s,B.p⟩
  have hreg : Regular P (Label m) (ShiftSet q) B.δ B.R₀ w :=
    B.prepared.regular hl hs (by rw [abs_of_nonneg (by linarith : 0 ≤ lam)];linarith)
      hg.le (le_min_iff.mp hcut).1 hβ.le hv hv'
  have hw : Window P B w :=
    ⟨hc,by unfold r;omega,hN _ (by unfold r;omega),by unfold r q;ring,h₁,h₂,hcut,hβ,rfl,hreg⟩
  apply reservoir hw hcap ht
  intro ρ hρ hρ' j hj
  exact ((hcan U d g lam hu hU hd hD hg (le_min_iff.mp hg').1 h₁ h₂ ρ hρ hρ' j hj β hβ).1 hv hv').2


end Result
end Plaquette
