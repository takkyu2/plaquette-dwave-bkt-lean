module

public import Plaquette.Assembly
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Leakage and the cost of perturbing the bonds. The term multiplying
β in the pressure bound is quadratic in the local perturbation. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Square
open Tensor
set_option synthInstance.maxSize 4096

def payment (β b : ℝ) :=
  8 * β * b^2 / Local.gap + 1024 * Real.exp (-(β * Local.gap / 2))

theorem payment_nonneg {β : ℝ} (hb : 0 ≤ β) (b : ℝ) : 0 ≤ payment β b := by
  unfold payment Local.gap
  positivity

theorem pay {β q b : ℝ} (hb : 0 ≤ β) (hq : 0 ≤ q)
    (he : β * Local.gap * q ≤ 16 * β * b^2 / Local.gap +
      1024 * Real.exp (-(β * Local.gap / 2))) :
    β * (2*b*Real.sqrt q) ≤ payment β b := by
  have h := mul_le_mul_of_nonneg_left (Gibbs.absorb
    (show 0 < Local.gap by norm_num [Local.gap]) b hq) hb
  unfold payment
  simp only [div_eq_mul_inv _ Local.gap] at h he ⊢
  linarith [Real.exp_pos (-(β*Local.gap/2))]

variable {n r m q : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] [Nonempty τ]
    {f : Amplify (Space n r m) τ} {U d g lam μ β : ℝ}
    {l : Local.Levels} {V : Bond n → Sq τ} {Y : Sq τ}

theorem escape (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (hY : Y = center f q U d g lam μ + ∑ e, V e) (hy : Y.IsSymm)
    (x : Site n) (z : Face r m) :
    let b := contact r m q g lam (Local.mu l.X l.Y - μ)
    β * Local.gap * Gibbs.avg ((-β) • Y) (Local.ambient (place x z) f (Local.high l)) ≤
      16 * β * b^2 / Local.gap + 1024 * Real.exp (-(β * Local.gap / 2)) := by
  refine h.estimate (place x z) f hy hβ (exposed_bound hv x z)
    (contact_nonneg _ _ _ _ _ _) ?_
  rw [hY]
  exact exposed_away hv x z

theorem touch (h : Local.Matches l U d) (hβ : 0 ≤ β)
    (hv : ∀ e, Across f e (V e) (outerBudget m q g lam))
    (hY : Y = center f q U d g lam μ + ∑ e, V e) (hy : Y.IsSymm)
    {e : Bond n} {B : Sq τ} {a c : ℝ} (hB : Across f e B c)
    (ha : 0 ≤ a) (hc : c ≤ a * contact r m q g lam (Local.mu l.X l.Y - μ)) :
    β * |Gibbs.avg ((-β) • Y) B| ≤ a * payment β
      (contact r m q g lam (Local.mu l.X l.Y - μ)) := by
  let K := (-β) • Y
  let R := fun z => Local.ambient (place e.1 z) f (Local.high l)
  let w := fun z => Real.sqrt (Gibbs.avg K (R z))
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image univ w univ_nonempty
  have hs := hy.smul (-β)
  have hi := hB.test hs (l := l) (Real.sqrt_nonneg (Gibbs.avg K (R z))) (fun i => hz i (mem_univ _))
  have hp := Gibbs.positive hs (Local.ambient_high (place e.1 z) f l).nonneg
  have ht := pay hβ hp (escape h hβ hv hY hy e.1 z)
  refine (mul_le_mul_of_nonneg_left hi hβ).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht ha)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg _)) hβ).trans_eq
      (by ring)

end Square
end Plaquette
