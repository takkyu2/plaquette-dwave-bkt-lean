module

public import Plaquette.WillowReport
public import Plaquette.CrystalBridge
public import Plaquette.WillowEnvelope
public import Plaquette.GleamDimer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Uniform thermal and ground-state bounds for arbitrary seams. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Willow
open Crystal Mol.Dimer Filter Topology
open Spec.Result (lengthFactor minimumEnergy thermalCurvature groundCurvature)
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem uniform_rigidity {n : ℕ} {g : ℝ} {r : ℕ → ℝ} {A : ℕ → Type}
    [∀ d, Fintype (A d)] [∀ d, DecidableEq (A d)]
    {H : ∀ d, Fin n → Crystal.Cycle d → ℝ → CM (A d)}
    (hp : 0 < g)
    (hu : ∀ d, 10^25 ≤ d → Even d → ∀ a b, ∀ β : ℝ, 0 < β → r d ≤ β*g^2 →
      thermalCurvature (H d a b) β ≤ 10^9*g^2*lengthFactor n d)
    (h : ∀ d, 10^25 ≤ d → Even d → ∀ a b, Floor (H d a b) g (r d)
      (1/10^44*g^2*lengthFactor n d)) :
    Spec.Result.UniformRigidity n g r H := by
  have h₀ (d : ℕ) (hl : 10^25 ≤ d) (he : Even d) (a : Fin n) (b : Cycle d) :
      let f := H d a b
      (∀ t, IsLeast (spectrum ℝ (f t)) (minimumEnergy f t)) ∧ AnalyticAt ℝ (minimumEnergy f) 0 ∧
      (∀ β : ℝ, 0 < β → r d ≤ β*g^2 → Spec.Result.inBand g (thermalCurvature f β / lengthFactor n d)) ∧
      Tendsto (thermalCurvature f) atTop (𝓝 (groundCurvature f)) ∧
      Spec.Result.inBand g (groundCurvature f / lengthFactor n d) := by
    obtain ⟨hβ,E,heq,ha,_,_,hg,ht⟩ := h d hl he a b
    have hE : minimumEnergy (H d a b) = E := funext fun t => (heq t).csInf_eq
    dsimp only [groundCurvature]
    rw [hE]
    have hs : 0 < lengthFactor n d := by unfold lengthFactor; positivity
    have hx := hu d hl he a b
    exact ⟨heq,ha,fun β hb hr => normalized hs (hβ β hb hr) (hx β hb hr),ht,
      normalized hs hg (upper_ground ht hp hx)⟩
  refine ⟨h₀,?_⟩
  intro d hd he a b
  have hv := hd.eventually (eventually_ge_atTop (10^25:ℕ))
  constructor
  · apply two_limits
    filter_upwards [hv,he] with i hi hj
    exact (h₀ _ hi hj (a i) (b i)).2.2.2.2
  intro β hb
  apply two_limits
  filter_upwards [hv,he,hb] with i hi hj hk
  exact (h₀ _ hi hj (a i) (b i)).2.2.1 _ hk.1 hk.2

theorem square_uniform : Spec.Result.SquareRigidity := by
  intro δ hδ g hg hi
  rw [Result.root_value hδ]
  constructor
  · apply uniform_rigidity hg
    · intro d hl _ a b β hb hc
      exact square_upper (n:=2) le_rfl (by decide) hl hg hb hc a b
    intro d hl he a b
    simp only [lengthFactor,Nat.sub_self,pow_zero,mul_one]
    exact (square_floor hl he hg hi).1 a b
  apply uniform_rigidity hg
  · intro d hl _ a b β hb hc
    exact square_upper (n:=3) (by decide) le_rfl hl hg hb hc a b
  intro d hl he a b
  simp only [lengthFactor,show (3:ℕ)-2 = 1 from rfl,pow_one]
  exact (square_floor hl he hg hi).2 a b

open scoped Plaquette.Spec.Dimer in
theorem molecular_uniform : Spec.Result.MolecularRigidity := by
  intro n U D μ t α r ξ ζ hp g hg hi
  apply uniform_rigidity hg
  · intro d hl _ a b β hb hc
    obtain ⟨S,hs,_,hx,hz⟩ := (Direct.genuine hp).realize
    rw [twist_direct,Direct.direct_h,← hs d g,← hx,← hz]
    have hh : Light.Aurora.start n d ≤ β*g^2 := hc
    exact LightGauge.response S (by omega) hg hb (by linarith only [Light.Aurora.hot n d,hh]) a b
  intro d hl he a b
  rw [twist_direct,Direct.direct_h]
  exact Fold.Frost.dimer_floor (Direct.genuine hp) hg hi hl he a b

end Willow
end Plaquette
