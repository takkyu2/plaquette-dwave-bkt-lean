module

public import Plaquette.CrownSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! One choice of all physical coefficients for the spin estimate and a uniform root-mean-square error. -/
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

open Plaquette.Lattice
variable {μ : Sq κ →ₗ[ℝ] ℝ} {a b c d ε : ℝ}

structure Setting (t q w r γ : ℝ) : Prop extends RingPoint t w r γ where
  cap : t ≤ 728
  pos : 0 ≤ q
  easy : 1/10 ≤ t-q

theorem settings {l : Local.Levels} {U d b γ : ℝ} (hl : Local.Matches l U d)
    (hb : 1 ≤ b) (hb' : b ≤ 2) (hγ : |γ| ≤ 201/500) :
    ∃ w r, Setting (b*Local.J l U d) (b*Local.anis l U d) w r γ := by
  obtain ⟨he,ha,hz⟩ := hl.exchange
  obtain ⟨w,r,hr⟩ := ring_exists (show 38 ≤ b*Local.J l U d by nlinarith) hγ
  exact ⟨w,r,hr,by nlinarith [hl.J_upper],by nlinarith,
    by linarith [mul_le_mul_of_nonneg_left hz.le (by linarith : 0 ≤ b)]⟩

theorem Setting.lt (h : Setting t q w r γ) : r < 1/2 :=
  by nlinarith [h.right,h.left,h.circle,sq_nonneg γ]

def width (m : ℝ) := Real.sqrt (40 * (excess m 728 / m))

theorem width_nn (m : ℝ) : 0 ≤ width m := Real.sqrt_nonneg _

theorem width_sq (hm : 1 ≤ n) : width n ^ 2 = 40 * (excess n 728 / n) := by
  have hl := Real.log_nonneg (show 1 ≤ n+1 by linarith)
  unfold width excess
  exact Real.sq_sqrt (by positivity)

variable (J)
def law (t q γ : ℝ) := Gibbs.avg (engine J t q γ)

theorem law_ok [Nonempty J] (t q γ : ℝ) : Law (law J t q γ) :=
  gibbs_law (engine_sym ..)

def liftDiff := group J false up - group J true up
def axDiff := group J false axial - group J true axial
def axSum (γ : ℝ) := group J false axial + group J true axial - (2*γ) • (1:Double J)

theorem Setting.limit [Nonempty J] (h : Setting t q w r γ) :
    law J t q γ (losses J t q w γ) ≤ excess (pop J) 728 / pop J :=
  (h.concentrate J q).trans (div_le_div_of_nonneg_right (excess_mono J h.cap) (pop_pos J).le)

theorem Setting.pieces [Nonempty J] (h : Setting t q w r γ) :
    let m := law J t q γ
    m (square (liftDiff J)) + m (square (liftDiff J)ᵀ) +
      m (square (axSum J γ)) + m (square (axDiff J)) +
      m (square (away J false w)) + m (square (away J true w)) ≤ width (pop J)^2 := by
  let m := law J t q γ
  have hl := law_ok J t q γ
  have hn (A) : 0 ≤ m (square A) := hl.square A
  have he := h.limit J
  unfold losses extra penalty at he
  simp only [map_add,map_smul,smul_eq_mul] at he
  change t/4*(m (square (liftDiff J))+m (square (liftDiff J)ᵀ)) +
    (t+q)/4*m (square (axSum J γ)) + (t-q)/4*m (square (axDiff J)) +
    1/4*(m (square (away J false w))+m (square (away J true w))) ≤ _ at he
  dsimp only
  rw [width_sq (pop_one J)]
  have hh := h.high
  have hp := h.pos
  have hm : (1:ℝ)/10 ≤ t := by linarith
  have ht : (1:ℝ)/10 ≤ t+q := by linarith
  linarith only [he, mul_le_mul_of_nonneg_right hm
    (add_nonneg (hn (liftDiff J)) (hn (liftDiff J)ᵀ)), mul_le_mul_of_nonneg_right ht
    (hn (axSum J γ)),mul_le_mul_of_nonneg_right h.easy (hn (axDiff J)),
    hn (away J false w),hn (away J true w)]

end Crown
end Plaquette
