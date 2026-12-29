module

public import Plaquette.AirUltra
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An analytic logarithm on a zero-free disk with prescribed value at the origin. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cloud
open Filter Topology Metric Coarse.Sky
variable {F f g p : ℂ → ℂ} {x y z : ℂ} {R M A B S t : ℝ} {k n : ℕ}

theorem cut (hf : ContinuousAt f x) :
    ∀ᶠ z in 𝓝 x, Complex.log (Complex.exp (f z - f x)) = f z - f x := by
  have hh : Tendsto (fun z => (f z - f x).im) (𝓝 x) (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_im.continuousAt.tendsto.comp
      (hf.tendsto.sub (tendsto_const_nhds (x:=f x))))
  filter_upwards [hh.eventually (lt_mem_nhds (neg_lt_zero.mpr Real.pi_pos)),
    hh.eventually (gt_mem_nhds Real.pi_pos)] with z hl hu
  exact Complex.log_exp hl hu.le

theorem takeLog (hr : 0 < R) (hd : DifferentiableOn ℂ F (disk R))
    (hn : ∀ z ∈ disk R, F z ≠ 0) :
    ∃ f, DifferentiableOn ℂ f (disk R) ∧ f 0 = 0 ∧
      ∀ z ∈ disk R, Complex.exp (f z) = F z / F 0 := by
  have h₀ : (0:ℂ) ∈ disk R := mem_ball_self hr
  have hs : IsSimplyConnected (disk R) := by
    let _ : ContractibleSpace (disk R) := (convex_ball _ _).contractibleSpace ⟨0,h₀⟩
    exact (inferInstance : SimplyConnectedSpace (disk R))
  obtain ⟨g,hg,he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs isOpen_ball hd.continuousOn
    (by rintro ⟨x,hx,h⟩; exact hn x hx h)
  have eq (x) (hx : x ∈ disk R) : Complex.exp (g x) = F x := he hx
  have hv : DifferentiableOn ℂ g (disk R) := by
    intro x hx
    have hu : disk R ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    have h₁ := (hd.differentiableAt hu).div_const (F x)
    have h₂ : F x / F x ∈ Complex.slitPlane := by
      rw [div_self (hn _ hx)]
      exact Complex.one_mem_slitPlane
    refine (((h₁.clog h₂).add_const (g x)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hu,cut (hg.continuousAt hu)] with z hz hl
    rw [Complex.exp_sub,eq _ hz,eq _ hx] at hl
    exact (eq_sub_iff_add_eq.mp hl).symm
  refine ⟨fun z => g z - g 0,hv.sub_const _,sub_self _,fun z hz => ?_⟩
  rw [Complex.exp_sub,eq _ hz,eq _ h₀]

end Cloud
end Plaquette
