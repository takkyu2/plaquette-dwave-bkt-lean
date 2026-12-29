module

public import Plaquette.CZPhase
public import Plaquette.SignedAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The interpolating matrix and the trace character at the physical signs. Intra-cell terms preserve all cell parities. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Odd
open scoped symmDiff

open Tensor NormedSpace Net
open scoped Matrix.Norms.Operator
variable {κ : Type} {n : ℕ}

structure Board (κ : Type) (n : ℕ) where
  p : κ → Site n → Bool
  h : Sq κ
  v : Bond n → Sq κ
  home : h.IsSymm
  edge : ∀ f, (v f).IsSymm
  rest : ∀ i j, h i j ≠ 0 → p i = p j
  hop : ∀ f i j, v f i j ≠ 0 → Moves p f i j

namespace Board
variable (C : Board κ n) (s A : Finset (Bond n))

def on (f : Bond n) := tag s f • C.v f

def base := C.h + ∑ f, C.on s f

def tint (f : Bond n) (w : LinkField n) : CM κ :=
  Matrix.of fun i j => poly C.p f i j A w * (C.on s f i j : ℂ)

def dressed (w : LinkField n) := liftR C.h + ∑ f, C.tint s A f w

theorem on_symm (f : Bond n) : (C.on s f).IsSymm := (C.edge f).smul _

theorem on_hop (f : Bond n) (i j : κ) (h : C.on s f i j ≠ 0) : Moves C.p f i j :=
  C.hop f i j (right_ne_zero_of_mul h)

theorem base_symm : (C.base s).IsSymm :=
  C.home.add (symm_sum _ _ (C.on_symm s))

theorem tint_symm (f : Bond n) (w : LinkField n) :
    (C.tint s A f w)ᵀ = C.tint s A f w := by
  ext i j
  simp only [tint,transpose_apply,of_apply]
  rw [symmetric_poly,show C.on s f j i = C.on s f i j from congrFun
    (congrFun (C.on_symm s f).eq i) j]

theorem dressed_symm (w : LinkField n) :
    (C.dressed s A w)ᵀ = C.dressed s A w := by
  have h₀ : (liftR C.h)ᵀ = liftR C.h := congrArg liftR C.home.eq
  simp only [dressed,transpose_add,h₀,transpose_sum,tint_symm]

def twist (t : Finset (Bond n)) : Signed κ κ :=
  ⟨Equiv.refl _, cz C.p t, cz_sq C.p t⟩

variable [Fintype κ] [DecidableEq κ]
theorem corner (t : Finset (Bond n)) (ht : t ⊆ A) :
    C.dressed s A (setBits A t 0) = liftR ((C.twist t).push (C.base (s ∆ t))) := by
  have hh : (C.twist t).push C.h = C.h := by
    ext i j
    change cz C.p t i * cz C.p t j * C.h i j = _
    by_cases h : C.h i j = 0
    · rw [h,mul_zero]
    rw [cz_same (C.rest i j h),cz_sq,one_mul]
  rw [dressed,base,map_add,hh,map_sum,liftR_add,liftR_sum]
  refine congrArg _ (sum_congr rfl fun f _ => ?_)
  ext i j
  rw [tint,of_apply,poly_corner _ _ _ _ ht,liftR_apply]
  change _ = ((cz C.p t i * cz C.p t j * (C.on (s ∆ t) f i j) : ℝ) : ℂ)
  rw [← Complex.ofReal_mul]
  simp only [on,Matrix.smul_apply,smul_eq_mul,tag_toggle]
  congr 1
  ring

def value (β : ℝ) : ℂ := ((exp ((-β) • C.base s)).trace : ℂ)

def varied (β : ℝ) (w : LinkField n) : ℂ := (exp ((-β) • C.dressed s A w)).trace

theorem interpolate (β : ℝ) :
    diffAt A (C.varied s A β) 0 = probe (fun u => C.value u β) A s := by
  apply mob_congr
  intro t ht
  have he (X : Sq κ) : (-β) • liftR X = liftR ((-β) • X) := by ext; simp
  rw [varied,corner _ _ _ _ ht,he,← liftR_exp,liftR_trace,← map_smul,
    ← Signed.push_exp,Signed.traceR]
  rfl

end Board
end Odd
end Plaquette
