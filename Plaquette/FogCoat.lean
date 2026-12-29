module

public import Plaquette.FogCoarse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The signed finite differences have a common exponential bound per marked edge. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

theorem base_cap (ha : Big a) (hab : a ≤ b) (hM : Real.exp (50*b^2) ≤ M)
    (A : Seed.Coat.Part n) (u : Current n) :
    |∏ e ∈ A, pairBase a (u e)| ≤ M^A.card * decay A u := by
  rw [Finset.abs_prod,decay,← prod_const,← prod_mul_distrib]
  refine Polymer.prod_cost (fun _ _ => abs_nonneg _) (fun e _ => (Fog.cap ha.one hab _).trans ?_)
  exact le_trans (b:=Real.exp (50*b^2)*Real.exp (-2*|(u e:ℝ)|)) (by
    rw [← Real.exp_add,Real.exp_le_exp];linarith [abs_nonneg (u e:ℝ)]) (by gcongr)

def Loose (R M : ℝ) (p : ℝ → Errors n) :=
  ∀ (A : Seed.Coat.Part n) (u : Current n), Air.Box R (M^A.card * decay A u) (fun t => (p t A (cut A u):ℂ))

theorem Loose.subtract {p : ℝ → Errors n} (h : Loose R M p) (ha : Big a) (hab : a ≤ b)
    (hM : Real.exp (50*b^2) ≤ M) (A : Seed.Coat.Part n) (u : Current n) :
    Air.Box R ((2*M)^A.card * decay A u) (fun t => (coat a (p t) A u:ℂ)) := by
  let g := fun (D : Seed.Coat.Part n) (t : ℝ) => (((-1:ℝ)^(A.card-D.card) *
    (p t D (cut D u) * ∏ e ∈ A \ D, pairBase a (u e)) : ℝ):ℂ)
  have hm := (Real.exp_pos _).trans_le hM
  have hx (D) (hD : D ∈ A.powerset) : Air.Box R (M^A.card * decay A u) (g D) := by
    have hh := mem_powerset.mp hD
    have h₀ := base_cap ha hab hM (A \ D) u
    have hb := ((Air.Box.const (R:=R) (((-1:ℝ)^(A.card-D.card) *
      ∏ e ∈ A \ D, pairBase a (u e) : ℝ):ℂ))).mul (h D u)
    refine (hb.mono le_rfl ?_).congr (fun t _ => by simp only [g,Complex.ofReal_mul];ring)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine (mul_le_mul_of_nonneg_right h₀ (mul_nonneg (by positivity) (decay_pos ..).le)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,card_sdiff_add_card_eq_card hh,decay,decay,decay,prod_sdiff hh]
  have hy := Fog.sum hx
  simpa only [g,coat,Complex.ofReal_sum,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc,← mul_pow] using hy

end Fog
end Plaquette
