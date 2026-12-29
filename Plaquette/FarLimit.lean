module

public import Plaquette.FarAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Every locally flat symmetric kernel with an affine lower bound has an all-directions limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crystal
namespace Far
open Surface Plaquette.Lattice Time Layer Filter Topology
open Crystal (step)
set_option synthInstance.maxSize 4096
variable {n d : ℕ}

variable {G : Space n → Space n → ℝ} {p : ℝ} {J : Type} [Fintype J]

theorem flat_mix (hh : ∀ x y, Flat G x y) (x : J → Space n)
    {w : J → ℝ} (hw : ∑ i, w i = 1) (a : Space n) :
    Tendsto (fun y => G a y - mixAt G x w y) cofinite (𝓝 0) := by
  have he : (fun y => G a y - mixAt G x w y) =
      fun y => ∑ i, w i * (G a y - G (x i) y) := by
    funext y
    simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hw,one_mul,mixAt]
  have ht (i : J) : Tendsto (fun y => w i * (G a y - G (x i) y)) cofinite (𝓝 0) := by
    have hf := hh a (x i)
    unfold Flat at hf
    simpa only [mul_zero] using hf.const_mul (w i)
  rw [he]
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun i _ => ht i)

theorem flat_limit (h : Good G p) (hp : 0 ≤ p) (hh : ∀ x y, Flat G x y) :
    ∃ q : ℝ, p ≤ q ∧ q ≤ 1 ∧ ∀ a, Tendsto (G a) cofinite (𝓝 q) := by
  have hi := one_energy h.2.1 0
  have hb : BddBelow (energies G) := ⟨p,h.2.2⟩
  let q := sInf (energies G)
  have hq : p ≤ q := le_csInf ⟨1,hi⟩ h.2.2
  have hd : q ∈ lowerBounds (energies G) := fun _ he => csInf_le hb he
  refine ⟨q,hq,hd hi,?_⟩
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := min (1/4) (ε/8)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1/4 := min_le_left _ _
  have ht₂ : t ≤ ε/8 := min_le_right _ _
  obtain ⟨e,hm,hc⟩ := exists_lt_of_csInf_lt (show (energies G).Nonempty from ⟨1,hi⟩)
    (show sInf (energies G) < q+t^2 from lt_add_of_pos_right _ (sq_pos_of_pos ht))
  have hd' := hd hm
  have h₀ := hp.trans (h.2.2 hm)
  rcases hm with ⟨I,hI,x,w,hw,rfl⟩
  have hk := flat_mix hh x hw a
  filter_upwards [Metric.tendsto_nhds.mp hk t ht] with y hy
  rw [Real.dist_eq,sub_zero] at hy
  have hz := tight ht ht₁ h₀ hc (z:=mixAt G x w y) (fun r => hd (perturb h x hw y r))
  rw [Real.dist_eq]
  have hs := mul_le_mul_of_nonneg_right ht₁ ht.le
  exact abs_lt.mpr ⟨by linarith only [ht₂,(abs_lt.mp hy).1,(abs_le.mp hz).1,hd',he],
    by linarith only [ht₂,(abs_lt.mp hy).2,(abs_le.mp hz).2,hc,he,hs]⟩

end Far
end Crystal
end Plaquette
