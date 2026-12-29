module

public import Plaquette.Aligned
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The aligned trial controls the expected sum of the physical
two-doublet energies, with explicit errors per square. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype E] (G : Net κ I E)


def trialGain (e : E) :=
  gainPoly (bondGain (G.p e) (G.q e)) (alignedPair (G.p e) (G.q e)) / 4

variable {G} {μ : Sq κ →ₗ[ℝ] ℝ} (ha : G.Aligned μ)
include ha

theorem Aligned.pair (h : Law μ) (e : E) (i j : Labels) :
    μ (axes (G.l e) (G.r e) i j) =
      alignedPair (G.p e) (G.q e) i * alignedPair (G.p e) (G.q e) j / 4 := by
  rw [axes,ha.factor h (G.left e) _ _ ((G.apart e).left (pointing_even _) _),
    ha (G.right e) (unit_even _ _),ray_unit,ray_unit]
  unfold alignedPair p q
  ring

theorem Aligned.gain (h : Law μ) :
    μ G.gain = ∑ e, G.trialGain e := by
  rw [Net.gain,map_sum]
  apply sum_congr rfl
  intro e _
  simp only [W,reward,fromPair,map_sum,map_smul,smul_eq_mul,ha.pair h,trialGain,gainPoly,
    Finset.sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable [Fintype I]

theorem Aligned.reserve (h : Law μ) (g : ℝ) : μ (G.reserve g) = 0 := by
  have hr := G.total_R h
  have hz (i : I) : μ (G.site i).Q = 0 := by
    rw [Rep.Q,map_sub,Rep.P,ha i sieve_even,ray_sieve,ray_norm,h.one,sub_self]
  simp only [hz,sum_const_zero,mul_zero,abs_nonpos_iff] at hr
  rw [Net.reserve,map_add,map_smul,hr,smul_zero,add_zero,initial,map_sum]
  exact sum_eq_zero fun i _ => by rw [Rep.H,ha i H_even,ray_ground,dotProduct_zero]

omit ha
variable (G) [DecidableEq E] {g β : ℝ}

theorem energy_upper (h : Law μ) (ha : G.Aligned μ) (hg : 0 ≤ g) :
    rotated μ G.rotation g (G.ham g) ≤
      -(g^2 * ∑ e, G.trialGain e) + Fintype.card E * 4000000000000 * g^3 := by
  have ht := (h.bound _).trans (G.forward hg)
  have hv := G.second_bound h le_rfl (ha.cold h)
  rw [ha.gain h,mul_zero,mul_zero,abs_nonpos_iff] at hv
  rw [map_sub,map_add,map_smul,ha.reserve h,smul_eq_mul,zero_add,
    eq_neg_of_add_eq_zero_left hv,mul_neg] at ht
  rw [rotated_apply _ G.rotation_skew]
  linarith only [(abs_le.mp ht).2]

theorem energy_lower (h : Law μ) (hc : G.Cold μ (200000*g))
    (hg : 0 ≤ g) (hi : g ≤ 10^(-18:ℤ)) :
    -(g^2 * μ G.gain) - Fintype.card E * 6000000000000 * g^3 ≤ μ (G.ham g) := by
  have hs : (-G.rotation)ᵀ = -(-G.rotation) := by rw [transpose_neg,G.rotation_skew]
  have ht := (h.bound _).trans (G.backward hg)
  have he := G.reserve_nonneg (h.rotated hs g) hg hi
  rw [rotated_apply _ hs] at he
  rw [map_sub,map_sub,map_smul,smul_eq_mul] at ht
  have hv := G.second_bound h (by positivity) hc
  linarith only [he,(abs_le.mp ht).2,mul_le_mul_of_nonneg_left
    (abs_le.mp hv).1 (sq_nonneg g)]

theorem trial_energy [Nonempty κ] (hd : (Fintype.card κ : ℝ) ≤ Real.exp (8*Fintype.card I))
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    β*g^2 * ((∑ e, G.trialGain e) - G.avg g β G.gain) ≤
      8 * Fintype.card I + β*g^2 * (0.001*Fintype.card I) := by
  obtain ⟨ν,hν,ha⟩ := G.exists_aligned
  have hl := G.energy_lower (G.law g β) (G.cold hg.le hb hc) hg.le hi
  have hu := energy_trial (G.ham_sym g) (hν.rotated G.rotation_skew g) hd β
  change β * G.avg g β (G.ham g) ≤ _ at hu
  have ht := G.energy_upper hν ha hg.le
  have he : (Fintype.card E:ℝ) * 10000000000000*g ≤ 0.001*Fintype.card I := by
    norm_num at hi
    have hp : 0 ≤ (Fintype.card I : ℝ) := by positivity
    linarith only [hp,mul_le_mul (G.edge_count) hi hg.le
      (by positivity : 0 ≤ (Fintype.card I:ℝ)*35)]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hb.le,mul_le_mul_of_nonneg_left ht hb.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ β*g^2)]

end Net
end Lattice
end Plaquette
