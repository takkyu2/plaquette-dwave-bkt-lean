module

public import Plaquette.CrownGibbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Pressure lower bound for the actual two-group exponential. The longitudinal shift is retained explicitly. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Crown
open Filter Topology
variable {t w v u x y r q n γ : ℝ}

open Matrix NormedSpace Tensor
open scoped Matrix.Norms.L2Operator
variable {κ : Type} [Fintype κ] [DecidableEq κ]
  {A C R S Z P Q X Y : Sq κ} {f : Sq κ →ₗ[ℝ] ℝ}

variable {J : Type} [Fintype J] [DecidableEq J] {i j : J}

def cross (A C Z S : Sq κ) (t q γ : ℝ) :=
  (t/2) • (A * Cᵀ + Aᵀ * C) - q • (Z*S) +
    ((t+q)*γ) • (Z+S) - ((t+q)*γ^2) • (1:Sq κ)

theorem cross_sym (ha : Commute A Cᵀ) (hb : Commute Aᵀ C) (hc : Commute Z S)
    (hz : Z.IsSymm) (hs : S.IsSymm) (t q γ : ℝ) : (cross A C Z S t q γ).IsSymm := by
  simp only [IsSymm,cross,transpose_sub,transpose_add,transpose_smul,transpose_mul,
    transpose_transpose,hz.eq,hs.eq,transpose_one]
  rw [← hb.eq,← ha.eq,← hc.eq,add_comm (Aᵀ*C)]

theorem Pays.sub (hx : Pays A X x) (hy : Pays A Y y) : Pays A (X-Y) (x-y) := by
  rw [Pays,mul_sub,trace_sub,sub_mul]
  exact congrArg₂ (·-·) hx hy

variable (J)
def group (b : Bool) (A : Sq Bool) : Double J := wing b (mean J A)

def engine (t q γ : ℝ) := pop J • cross (group J false up) (group J true up)
  (group J false axial) (group J true axial) t q γ

theorem group_tr (b : Bool) (A : Sq Bool) : (group J b A)ᵀ = group J b Aᵀ := by
  rw [group,wing_tr,mean,transpose_smul,total_tr];rfl

theorem engine_sym (t q γ : ℝ) : (engine J t q γ).IsSymm := by
  refine (cross_sym ?_ ?_ ?_ ?_ ?_ t q γ).smul _
  · rw [group_tr]; exact wing_comm ..
  · rw [group_tr]; exact wing_comm ..
  · exact wing_comm ..
  · rw [IsSymm,group_tr,axial_tr]
  · rw [IsSymm,group_tr,axial_tr]

theorem RingPoint.exchange_cost [Nonempty J] (h : RingPoint t w r γ) (q : ℝ) :
    Gibbs.avg (trial J t r γ) (engine J t q γ) = pop J * (t*w^2) := by
  obtain ⟨hu,hd,hz⟩ := h.means J
  have ha := ((hu.pair hd).add (hd.pair hu)).scale (t/2)
  have hb := ha.sub ((hz.pair hz).scale q)
  have hc := hb.add (((hz.wing false).add (hz.wing true)).scale ((t+q)*γ))
  have he := hc.sub ((pays_one _).scale ((t+q)*γ^2))
  rw [show t/2*(r*r+r*r)-q*(γ*γ)+(t+q)*γ*(γ+γ)-(t+q)*γ^2*1=t*w^2 by
    rw [← h.circle];ring] at he
  rw [engine,cross,group_tr,group_tr,up_tr]
  exact (he.scale (pop J)).gibbs (trial_sym ..)

theorem RingPoint.lower [Nonempty J] (h : RingPoint t w r γ) (q : ℝ) :
    Real.exp (2*pop J*gain t w) ≤ (exp (engine J t q γ)).trace := by
  have hh : Gibbs.avg (trial J t r γ) (trial J t r γ - engine J t q γ) = pop J*(t*w^2) := by
    rw [map_sub,h.trial_cost J,h.exchange_cost J];ring
  have hv := Gibbs.endpoint (trial_sym ..) (engine_sym ..) hh.le
  rw [h.bill J,mul_comm (Real.exp (pop J * (t*w^2))),← div_le_iff₀ (Real.exp_pos _),← Real.exp_sub,
    show 2*pop J * Real.log (mass (t*w)) - pop J * (t*w^2) = 2*pop J*gain t w by
      rw [gain];ring] at hv
  exact hv

end Crown
end Plaquette
