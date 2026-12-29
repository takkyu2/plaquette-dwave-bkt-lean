module

public import Plaquette.ElbowCompare
public import Plaquette.GrowTsum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Convergence for each winding with no assumption that the limiting response is nonzero. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable {w : Winding} {W : ℕ → Winding → ℝ} {V : ∀ n, Mark n → Winding → ℝ}
  {α ε m : ℕ → ℝ} {c : ℝ} {U : ∀ n, Family n}

def Fits (a b : ℝ) (l : Form) (U : ∀ n, Family n) (W : ℕ → Winding → ℝ)
    (V : ∀ n, Mark n → Winding → ℝ) (α ε : ℕ → ℝ) :=
  ∀ᶠ n in atTop, Ready a b (U n) ∧ (∀ X, Summable (U n X univ)) ∧
    ∃ z, Readout l (U n) (W n) (V n) (α n) z (ε n)

theorem Fits.pointwise (h : Fits a b l U W V α ε) (ha : Big a) (hb : 2*a ≤ b)
    (he : Tendsto ε atTop (𝓝 0))
    (hm : Tendsto (fun n => α n*signal a l (U n)) atTop (𝓝 c)) (w : Winding) :
    Tendsto (fun n => gap (V n) (W n) (α n*signal a l (U n)) w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hv : Tendsto (fun n => 16*ε n + (1+ε n)*noise a (radius b l) n +
      |α n*signal a l (U n)| * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,add_zero] using ((he.const_mul 16).add
      ((he.const_add 1).mul (noise_limit a (radius b l)))).add (hm.abs.mul he)
  refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hv
  filter_upwards [h,Track.Rain.stage ha,Horizon.reaches w] with n hn h₁ h₂
  obtain ⟨hr,hs,z,hz⟩ := hn
  exact hz.error hr ha hb hs h₁ h₂

def Decay (K : ℝ) (C : Winding → ℝ) (M : Mark n → Winding → ℝ) :=
  (∀ w, |C w| ≤ K*Real.exp (-2*size w)) ∧
    ∀ w p, |M p w| ≤ K*Real.exp (-2*size w)

theorem Decay.cap {K s : ℝ} {C : Winding → ℝ} {M : Mark n → Winding → ℝ}
    (h : Decay K C M) (hs : |s| ≤ r) (w : Winding) :
    ‖gap M C s w‖ ≤ ((16+r)*K)*Real.exp (-2*size w) := by
  rw [gap,Real.norm_eq_abs]
  have hx := mul_le_mul hs (h.1 w) (abs_nonneg _) ((abs_nonneg s).trans hs)
  rw [← abs_mul] at hx
  exact (abs_sub ..).trans ((add_le_add (mean_bound (h.2 w)) hx).trans_eq (by ring))

theorem total_gap (h : Fits a b l U W V α ε) (ha : Big a) (hb : 2*a ≤ b)
    (he : Tendsto ε atTop (𝓝 0))
    (hm : Tendsto (fun n => α n*signal a l (U n)) atTop (𝓝 c)) {K : ℝ}
    (ht : ∀ᶠ n in atTop, Decay K (W n) (V n)) :
    Tendsto (fun n => ∑' w, gap (V n) (W n) (α n*signal a l (U n)) w) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∑' _ : Winding, (0:ℝ) by simp]
  refine tendsto_tsum_of_dominated_convergence
    ((shell_sum (s:=2) (by norm_num)).summable.mul_left ((16+(|c|+1))*K))
    (h.pointwise ha hb he hm) ?_
  filter_upwards [ht,hm.abs.eventually (ge_mem_nhds (lt_add_one |c|))] with n hn hs w
  exact hn.cap hs w

end Elbow
end Plaquette
