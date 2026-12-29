module

public import Plaquette.Threshold
public import Plaquette.Normal

/-! The full grand-canonical normal region reaches a fixed positive
value of β g², including for g arbitrarily small. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace Plaquette
namespace Square
set_option synthInstance.maxSize 4096

theorem square_normal (r m q : ℕ) (U d : ℝ) (hu : 3/2 ≤ U) (hU : U ≤ 3)
    (hd : -(1/10) ≤ d) (hD : d ≤ 13/20) :
    0 < threshold r m q ∧ ∃ l : Local.Levels, Local.Matches l U d ∧
      ∀ (g lam γ β : ℝ), 0 ≤ g → |lam| ≤ 11/10 → |γ| ≤ 201/500 →
      0 < β → β*g^2 ≤ threshold r m q →
      let c := model r m q U d g lam (Local.potential l U d g γ)
      (∀ (n : ℕ) (x y : Site n),
        (∀ i j, |corr c none β (corner r i) (corner r j) x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
        |avgCorr c (corner r) none β x y| ≤ 96 * (1/2 : ℝ)^R (y-x)) ∧
      (∀ (n : ℕ) (i : Bool), |stiffness c n none β i| ≤ residual β n) ∧
      (∀ i, Tendsto (fun n => stiffness c n none β i) atTop (𝓝 0)) := by
  obtain ⟨l,h⟩ := Local.exists_levels ((Local.box_eq _ _).mpr ⟨hu,hU,hd,hD⟩)
  refine ⟨threshold_pos _ _ _,l,h,?_⟩
  intro g lam γ β hg hlam hγ hβ hb c
  have hk (n : ℕ) : valid (Modes n r m) none := by intro j hj; contradiction
  have hh := scaled_control h hlam hγ hg hβ.le hb
  have hd' (n : ℕ) := stiffness_of_control c (hk n) hβ (hh n)
  refine ⟨?_,hd',?_⟩
  · intro n x y
    have he := exponential_of_control c (hk n) (hh n)
    exact ⟨fun i j => he _ _ x y,average_bound c _ _ _ x y fun i j => he _ _ x y⟩
  · intro i
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun n => hd' n i) (residual_zero _)

end Square
end Plaquette
