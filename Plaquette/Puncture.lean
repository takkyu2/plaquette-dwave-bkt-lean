module

public import Plaquette.SectorHeight
public import Plaquette.JacTheta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Remove the constant direction with a single pinned height. The dual embedding is neutral, not pinned. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Height
open Tensor

variable {n : ℕ}

abbrev Hole (n : ℕ) := {x : Site n // x ≠ 0}
abbrev Reduced (n : ℕ) := Hole n → ℝ
abbrev Embed (n : ℕ) := Matrix (Site n) (Hole n) ℝ

def pin (n : ℕ) : Embed n := Matrix.of fun x i => dot i.val x
def neutral (n : ℕ) : Embed n := Matrix.of fun x i => source i.val 0 x
def read (f : Face n) : Reduced n := fun i => f i.val
def gauge (f : Face n) := f - f 0 • (1 : Face n)

theorem pin_read (f : Face n) : (pin n)ᵀ *ᵥ f = read f := by
  funext i
  exact dot_eq i.val f

theorem neutral_read (f : Face n) : (neutral n)ᵀ *ᵥ f = read (gauge f) := by
  funext i
  change source i.val 0 ⬝ᵥ f = _
  rw [drop_at,read,gauge,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]

theorem pin_at (f : Reduced n) (i : Hole n) : (pin n *ᵥ f) i.val = f i := by
  simp [pin,dot,Pi.single_apply,mulVec,dotProduct,Subtype.val_inj]

theorem pin_origin (f : Reduced n) : (pin n *ᵥ f) 0 = 0 := by
  unfold pin
  refine sum_eq_zero fun i _ => ?_
  simp [dot,Pi.single_apply,Ne.symm i.property]

theorem neutral_at (f : Reduced n) (i : Hole n) : (neutral n *ᵥ f) i.val = f i := by
  have h : neutral n i.val = pin n i.val := by
    funext j
    simp [neutral,source,pin,dot,i.property]
  rw [mulVec,h]
  exact pin_at f i

theorem no_mass (f : Reduced n) : ∑ x, (neutral n *ᵥ f) x = 0 := by
  have he : (1:Face n) ⬝ᵥ (neutral n *ᵥ f) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,neutral_read]
    have h : read (gauge (1:Face n)) = 0 := by funext i; simp [read,gauge]
    rw [h,zero_dotProduct]
  simpa [dotProduct] using he

theorem gauge_zero (f : Face n) : gauge f 0 = 0 := by simp [gauge]

theorem pin_gauge (f : Face n) : pin n *ᵥ read (gauge f) = gauge f := by
  funext x
  by_cases h : x = 0
  · rw [h,pin_origin,gauge_zero]
  exact pin_at _ ⟨x,h⟩

theorem gauge_lap (f : Face n) : lap n *ᵥ gauge f = lap n *ᵥ f := by
  rw [gauge,mulVec_sub,mulVec_smul,lap_uniform,smul_zero,sub_zero]

theorem gauge_q (f : Face n) : Jacobi.q (lap n) (gauge f) = Jacobi.q (lap n) f := by
  rw [Jacobi.q,gauge_lap,gauge,sub_dotProduct,smul_dotProduct,
    dotProduct_mulVec (1:Face n),← mulVec_transpose,(lap_symm n).eq,lap_uniform,
    zero_dotProduct,smul_zero,sub_zero]
  rfl

def form (n : ℕ) := (pin n)ᵀ * lap n * pin n
def invForm (n : ℕ) := (neutral n)ᵀ * inverseL n * neutral n

theorem mul_form (A : Op n) (M : Embed n) (f : Reduced n) :
    Jacobi.q (Mᵀ*A*M) f = Jacobi.q A (M *ᵥ f) := by
  rw [Jacobi.q,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  rfl

theorem punctured (n : ℕ) : Jacobi.Nice (form n) := by
  refine ⟨?_,fun f hf => ?_⟩
  · simp only [form,Matrix.IsSymm,transpose_mul,transpose_transpose,(lap_symm n).eq,
      Matrix.mul_assoc]
  rw [form,mul_form,Jacobi.q]
  by_contra! he
  have hh := harmonic (zero_lap he)
  have ht := congrFun hh 0
  rw [pin_origin,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one] at ht
  rw [← ht,zero_smul] at hh
  apply hf
  funext i
  rw [← pin_at f i,hh]
  rfl

theorem inverse_punctured (n : ℕ) : Jacobi.Inverts (form n) (invForm n) := by
  intro x
  simp only [form,invForm,← mulVec_mulVec,neutral_read,pin_gauge,gauge_lap,
    green_solve,never_flat (no_mass _),pin_read]
  funext i
  exact neutral_at x i

end Height
end Plaquette
