module

public import Plaquette.MolHeatTouch
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Finite-volume Gibbs endpoint comparison on the original electronic Fock space. -/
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

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


namespace Cheap
variable (h : Cheap P r m c)
include h

theorem compare [Nonempty (Labels n r m)] (hβ : 0 ≤ β)
    {B : Bond n → Sq (Labels n r m)} {t : Bond n → ℝ}
    (hb : ∀ e, Incident e (B e) (t e * (P.g * (enlarged m/2))))
    (ht : ∀ e, 0 ≤ t e) (ht' : ∀ e, t e ≤ 1) (hs : (∑ e, B e).IsSymm) :
    let Y := (doubled n r m).op (H (hub P r m c) n)
    let p := meter r m β (P.g*reachCost r m)
    (exp ((-β) • (Y + ∑ e, B e))).trace ≤
      Real.exp ((∑ e, t e) * p) * (exp ((-β) • Y)).trace := by
  intro Y p
  have h₀ : Y.IsSymm := by
    rw [IsSymm]
    unfold Y
    rw [← Amplify.adj,(H_symm _ _).eq]
  have h₁ := h₀.add hs
  have hy : Exposed P m r (Y + ∑ e, B e) := by
    have he := h.expose (V:=fun e =>
      (doubled n r m).op (both (transfer (hub P r m c) e)) + B e)
      (fun e => h.combined (hb e) (ht' e))
    rw [sum_add_distrib,← add_assoc,Flux.home,← doubled_op] at he
    unfold Y
    rw [H,map_add,map_sum,map_sum]
    rw [map_sum] at he
    exact he
  refine Gibbs.endpoint (h₁.smul _) (h₀.smul _) ?_
  rw [smul_add,add_sub_cancel_left,← smul_add,map_smul,map_sum,smul_eq_mul,Finset.mul_sum,Finset.sum_mul]
  exact sum_le_sum fun e _ => hy.touch h.matchL h.pos h₁ hβ (hb e) (ht e)

theorem scaled_pressure (hβ : 0 ≤ β)
    (hp : meter r m β (P.g*reachCost r m) ≤ 1/4) (n : ℕ) :
    control (hub P r m c) n none β := by
  let : Nonempty (RealIndex n r m) := ⟨∅, Or.inl rfl⟩
  intro x s w a hw ho ha
  let G := hub P r m c
  let φ := doubled n r m
  let t (e : Bond n) := loss x s e / 32768
  have hb (e : Bond n) : Incident e (Square.changeEdge G w a e)
      (t e * (P.g * (enlarged m/2))) :=
    h.modified e (amp hw ho e (a e) (ha e)) (amp hw ho e (-a e) (by rw [norm_neg];exact ha e))
  have he := h.compare hβ hb (fun e => (Square.scaled_loss x s e).1)
    (fun e => (Square.scaled_loss x s e).2) (Square.change_symm G w a)
  rw [physical_gen,dbl_real,Square.real_delta,← smul_add,← doubled_op]
  have hy : (φ.op (H G n)).IsSymm := by rw [IsSymm,← Amplify.adj,(H_symm _ _).eq]
  refine he.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (exp_trace_pos (hy.smul _)).le)
  exact (mul_le_mul (Square.total_loss x s) hp (meter_nn r m hβ _)
    (by positivity)).trans (by linarith)

end Cheap

end Seam
end Mol
end Plaquette
