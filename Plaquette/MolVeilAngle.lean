module

public import Plaquette.MolVeilSign
public import Plaquette.VeilAngle
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Absolute convergence of the current sum after removing long odd clusters. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Flux Harmonic
variable {P : Cellar.Wire.Tuning} {c₀ : ℝ}

open scoped Classical
open Veil
variable (c : Cell (Molecule.Orb r m) (Inside r m) (Molecule.Channel m)) (n : ℕ) (β : ℝ)
    (B : Sq (RealIndex n r m))

theorem run_twist {p : AnglesR} (hp : placed c none β B p)
    (s : Finset (Bond n)) (t : AnglesR) :
    run c n β t s B = Complex.exp (extra p (inR t)) *
      twin c none β B (marking s + traceField (inR t)) := by
  have hk : valid (Mode n (Molecule.Orb r m)) none := by intro j h;contradiction
  rw [show run c n β t s B = twin c none β B (marking s + sweep (inR t)) by
    rw [run,twin,linkTrace,linkTrace,gen_sign]]
  have hh := electronic c none β hk B
  refine (hh _).unique (((hh (marking s + traceField (inR t))).mul_left _).congr_fun ?_)
  intro j
  by_cases he : coeff c none β B j = 0
  · simp [he]
  rw [phase_plus,phase_plus,spread_degree,funext (hp j he),← add_assoc,Complex.exp_add]
  ring

theorem mob_twist {p : AnglesR} (hp : placed c none β B p)
    (A : Finset (Bond n)) (t : AnglesR) :
    ‖mob (fun s => twin c none β B (marking s + traceField (inR t))) A‖ =
      ‖mob (fun s => run c n β t s B) A‖ := by
  simp_rw [run_twist c n β B hp]
  have he (s : Finset (Bond n)) : Complex.exp (extra p (inR t)) *
      twin c none β B (marking s + traceField (inR t)) =
      twin c none β B (marking s + traceField (inR t)) * Complex.exp (extra p (inR t)) := mul_comm _ _
  simp_rw [he]
  rw [Beads.mob_mul,norm_mul,unit_extra,mul_one]

def residual (v : Angles) (j : Current n) :=
  (keep (stains j)-1) * (Complex.exp (phase j (traceField (angles v))) * (coeff c none β B j:ℂ))

def cutCoeff (j : Current n) :=
  if Clear (stains j) then coeff c none β B j else 0

def cutRecord (w : Winding) :=
  ∑' j : {j : Current n // dir j = w}, cutCoeff c n β B j.val

theorem cut_sum : Summable (cutCoeff c n β B) := by
  have hk : valid (Mode n (Molecule.Orb r m)) none := fun _ h => by contradiction
  refine Summable.of_norm_bounded (total c none β hk B).summable.norm fun j => ?_
  unfold cutCoeff
  split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _

theorem residual_series : Laurent (fun v => ∑' j, residual c n β B v j)
    (fun w => (↑(cutRecord c n β B w - record c none β B w):ℂ)) := by
  intro v
  have h := spectrum c n β B (traceField (angles v))
  let f := fun j => (↑(cutCoeff c n β B j - coeff c none β B j):ℂ)
  have h₁ (j : Current n) : residual c n β B v j = Complex.exp (phase (dir j) v) * f j := by
    by_cases h : Clear (stains j) <;> simp [residual,degree_trace,f,cutCoeff,keep,h]
  have h₂ := h.miss.congr_fun (g:=residual c n β B v)
    (fun j => by simp only [cleared,residual,sub_mul,one_mul])
  dsimp only
  rw [h₂.tsum_eq]
  refine (combine_mul (dir (n:=n)) f (fun j => Complex.exp (phase j v))
    (h₂.congr_fun (fun j => (h₁ j).symm))).congr_fun fun w => ?_
  have hk : valid (Mode n (Molecule.Orb r m)) none := fun _ h => by contradiction
  have he := ((cut_sum c n β B).subtype (fun j => dir j = w)).tsum_sub
    ((total c none β hk B).summable.subtype _)
  unfold cutRecord Harmonic.record
  erw [← he,Complex.ofReal_tsum]
  rfl

end Seam
end Mol
end Plaquette
