module

public import Plaquette.PulseLaws
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Transport the dipole quadratic by an even stencil that is covariant also under reflections. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Test
open Height

variable {n : ℕ} {X Y : Label n} {a j k : ℕ} {s h M N : ℝ} {z w : Tagged n}
variable {m l : ℤ} {I J : Flow n} {η ξ : Face n} {p q u v : ℝ}
variable {o : Site n} {b : ℝ} {T : Tagged n → ℂ}


def pairDefect (T : Tagged n → ℂ) (U : Z n) :=
  act (pulse U) T - curve (neutralPart T) U

theorem act_response (P : Packet n) (T : Tagged n → ℂ) (o : Site n) :
    act P (neutralOnly (response o T)) =
      let a := curve (neutralPart T) (basis o false);
      let b := curve (neutralPart T) (basis o true);
      let c := curve (neutralPart T) (basis o false + basis o true);
      amplitude P o false false * a + amplitude P o true true * b +
      amplitude P o false true * (c-a-b) := by
  dsimp only [amplitude]
  induction P using packet_induction with
  | atom z =>
    simp only [act_mon,second,neutralOnly,response_split]
    split <;> ring
  | add P Q ih ik => simp only [act_add,ih,ik]; ring
  | scale c P ih => simp only [act_smul,ih]; ring

theorem response_gap (P : Packet n) (T : Tagged n → ℂ) (o : Site n) :
    act (project P o) T - act P (neutralOnly (response o T)) =
      amplitude P o false false * pairDefect T (basis o false) +
      amplitude P o true true * pairDefect T (basis o true) +
      amplitude P o false true * ((1/2:ℂ) *
        (pairDefect T (basis o false + basis o true) - pairDefect T (basis o false - basis o true))) := by
  simp only [project,cross,act_add,act_sub,act_smul,pairDefect,act_response,act_curve]
  ring

theorem three_price {u v w x y z : ℂ} {A B : ℝ} (ha : 0 ≤ A)
    (hu : ‖u‖ ≤ A) (hv : ‖v‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) (hz : ‖z‖ ≤ B) :
    ‖u*x+v*y+w*z‖ ≤ 3*A*B := by
  have he (p q : ℂ) (hp : ‖p‖ ≤ A) (hq : ‖q‖ ≤ B) : ‖p*q‖ ≤ A*B := by
    rw [norm_mul]; exact mul_le_mul hp hq (norm_nonneg _) ha
  exact (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add (he _ _ hu hx) (he _ _ hv hy))) (he _ _ hw hz)).trans_eq
      (by ring))

theorem half_diff {x y : ℂ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖(1/2:ℂ)*(x-y)‖ ≤ M := by
  rw [norm_mul,norm_div,norm_one]
  norm_num
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add hx hy))
    (by norm_num)).trans_eq (by ring)

variable {P : Packet n}

theorem Bound.gap_le (d : Bound s h j X P N) (g : Zoom n j k b)
    (hh : 0 < h) (hu : h ≤ 1) (hX : SmallAt j X o) (H : Guard s h k X T M) :
    let Q := Test.evolve (part n j k) P;
    ‖act (project Q o) T - act Q (neutralOnly (response o T))‖ ≤
      3*(price2 (lengthR j) h*N)*(8*(M*Real.exp 1)*dial k^3) := by
  dsimp only
  rw [response_gap]
  have hm := d.amplitude_le g.scale_lt.le hh hX g.fits_moment
  have he {U : Z n} (hu' : UnitMode o U) := hu'.third g hh.le hu hX.root H
  exact three_price (mul_nonneg (sq_nonneg _) d.nonneg) (hm ..) (hm ..) (hm ..)
    (he (mode_basis ..)) (he (mode_basis ..)) (half_diff (he (mode_add ..)) (he (mode_sub ..)))
end Test
end Plaquette
