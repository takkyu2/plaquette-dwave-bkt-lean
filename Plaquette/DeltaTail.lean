module

public import Plaquette.DeltaRot
public import Plaquette.RushFinal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The inverse-square charge bound for each individual joint winding. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Bank
open Matrix NormedSpace Harmonic Filter Topology Tensor
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {n j k : ℕ} {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E]

open Track Cloud
open Flux hiding angle
set_option synthInstance.maxSize 4096
variable (c : Cell P I E) (β : ℝ) (X : Op (Mode n P)) (w : Winding)
  (s : AnglesR) (t : ℝ)

theorem scalar {F : Angles → ℂ} {v : Winding → ℂ} {R A : ℝ} (hR : 0 ≤ R)
    (hf : Laurent F v) (hh : ∀ s, R*‖F (irot s)‖ ≤ A) :
    R*‖v w‖ ≤ A := by
  have hc : Laurent (fun z => (R:ℂ)*F z) (fun u => (R:ℂ)*v u) := by
    intro z
    exact ((hf z).mul_left _).congr_fun fun u => mul_left_comm _ _ _
  have he := hc.estimate 0 w fun s => by
    rw [norm_mul,Complex.norm_of_nonneg hR,zero_add];exact hh s
  rwa [phase_zero,Complex.zero_re,Real.exp_zero,one_mul,norm_mul,Complex.norm_of_nonneg hR] at he

def toll (p K : ℝ) := 5*(64*Charge.ceiling K ^4)*Real.exp (32*Real.pi*p)

theorem toll_pos (p K : ℝ) : 0 < toll p K := by
  have h : 0 < Charge.ceiling K := by linarith [(Charge.costs K).1]
  unfold toll
  positivity

theorem field_cost (hβ : 0 ≤ β) :
    Charge.massT (Charge.field c β (seamArg s : Bond n → ℝ)) ≤
      Real.exp (32*Real.pi*bare c β)*Z none (H c n) β := by
  have h := real_cover c n none β (full_ok _) hβ s
  rw [baseZ_eq c n none β (full_ok _),← field_unit] at h
  linarith

def Visible (X : Op (Mode n P)) : Prop :=
  X = 1 ∨ ∃ (u v : Fin 4 → P) (x y : Site n), X = observable u v x y

open scoped Matrix.Norms.L2Operator
variable [Nonempty P] {K : ℝ}

theorem field_fee (hK : Charge.rate c β ≤ K) (hβ : 0 ≤ β) (hx : Visible X) (ht : |t| ≤ Real.pi) :
    Charge.count (Mode n P) * t^2 *
      ‖rotated c β X t (traceField (inR s))‖ ≤ toll (bare c β) K * Z none (H c n) β := by
  rw [rotated_eq,toll,mul_assoc _ (Real.exp _)]
  have h := (Charge.field_load c β (seamArg s : Bond n → ℝ)).weaken hK
  have hf : Charge.Fast (Charge.field c β (seamArg s : Bond n → ℝ)) Charge.basic K :=
    ⟨Charge.basics _,Charge.field_herm ..,h.nn,h.speed,h.rate⟩
  have he : ‖liftR X‖ + Charge.variation Charge.basic false (liftR X) ≤ 5 := by
    rcases hx with rfl|⟨u,v,x,y,rfl⟩
    · norm_num [Charge.variation]
    exact (add_le_add (Charge.pay_obs u v x y).1 (Charge.pay_obs u v x y).2).trans_eq
      (by norm_num)
  refine (hf.tail (Charge.tag_twist _ _ _ _) (Charge.tag_charged t) ht _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (field_cost (n:=n) c β s hβ) (by positivity))
  have ha : 0 ≤ Charge.massT (Charge.field c β (seamArg s : Bond n → ℝ)) := norm_nonneg _
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

theorem jet_fee (hK : Charge.rate c β ≤ K) (hβ : 0 ≤ β) (hx : Visible X) (ht : |t| ≤ Real.pi) :
    Charge.count (Mode n P) * t^2 * ‖jet c β X false w (angle t)‖ ≤
      toll (bare c β) K * Z none (H c n) β := by
  refine scalar w (by unfold Charge.count;positivity) (rotated_laurent c β X t) ?_
  intro s
  rw [angles_irot]
  exact field_fee _ _ _ _ _ hK hβ hx ht

end Bank
end Plaquette
