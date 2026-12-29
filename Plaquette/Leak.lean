module

public import Plaquette.Drop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Each estimate below uses the actual Gibbs state at fixed couplings.
It does not require a product Gibbs state or a gap of the coupled crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open Tensor
namespace Gibbs

theorem absorb {δ : ℝ} (hd : 0 < δ) (r : ℝ) {q : ℝ} (h : 0 ≤ q) :
    2 * r * Real.sqrt q ≤ δ / 4 * q + 4 * r^2 / δ := by
  field_simp
  nlinarith [sq_nonneg (δ * Real.sqrt q - 4*r),
      congrArg (fun x => δ^2*x) (Real.sq_sqrt h)]

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty ι]
    {K H D W R : Sq ι} {A : α → Sq ι} {r β δ : ℝ}

theorem active_bound (hK : K.IsSymm) (hR : Projection R) (hw : Bound W r)
    (hr : 0 ≤ r) (hz : (1 - R) * W * (1 - R) = 0) :
    |avg K W| ≤ 2*r*Real.sqrt (avg K R) := by
  have he : W = R * W + (1 - R) * W * R := by
    rw [mul_sub,mul_one,sub_mul,one_mul] at hz
    rw [sub_mul,one_mul,← sub_eq_zero.mp hz]
    abel
  have h₁ := proj_cross hK hR hw hr
  have h₂ := cross hK hw hr (1-R) R
  rw [hR.compl.square,hR.square,hR.compl.symm.eq] at h₂
  have h₃ := (root_bound hK hR.compl).2.2
  rw [he,map_add]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h₃ (mul_nonneg hr (Real.sqrt_nonneg (avg K R)))]

theorem leakage (hh : H.IsSymm) (hβ : 0 ≤ β)
    (hR : Projection R) (hA : ∑ i, (A i)ᵀ * A i = R)
    (ha : ∀ i, D * A i = 0) (hc : ∀ i, Commute (H - D - W) (A i))
    (hd : R * D = D) (hw : Bound W r) (hr : 0 ≤ r)
    (hδ : 0 < δ) (hg : ∀ x : ι → ℝ, δ * (x ⬝ᵥ (R *ᵥ x)) ≤ x ⬝ᵥ (D *ᵥ x)) :
    β * δ * avg ((-β) • H) R ≤
      16 * β * r^2 / δ + 4 * Fintype.card α * Real.exp (-(β * δ / 2)) := by
  let ω := avg ((-β) • H)
  have hs := hh.smul (-β)
  have hm : δ * ω R ≤ ω D := by
    rw [← smul_eq_mul δ,← map_smul]
    exact mono hs fun x => by simpa [smul_mulVec,dotProduct_smul] using hg x
  have ht := drop_sum hh hβ hR hA ha hc hd hw (β * δ / 2)
  have hf := (abs_le.mp (proj_cross hs hR hw hr)).1
  obtain ⟨hp,hq,_⟩ := root_bound hs hR
  have hu := absorb hδ r hp
  have he : δ * ω R - (δ / 4 * ω R + 4 * r^2 / δ) ≤
      ω D + ω (R * W) - r * ω R := by
    linarith [mul_le_mul_of_nonneg_left hq hr]
  have hi := mul_le_mul_of_nonneg_left he hβ
  dsimp only at ht
  simp only [div_eq_mul_inv _ δ] at hi ⊢
  linarith only [ht,hi]

end Gibbs
end Plaquette
