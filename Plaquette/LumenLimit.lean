module

public import Plaquette.LumenAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Positive large-distance profile for the canonical or unrestricted thermal correlation. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

variable {q s : ℕ → ℝ} {a : ℝ} {X W : (n : ℕ) → Site n}

variable {A : ArrayOf Z} {k : ℕ → Option ℕ}

def scaleAt (G : Cell O I B) (k : Option ℕ) (β K : ℝ) (x y : Site n) :=
  renorm (ratio G k β n) x y * theta K^2 / (Horizon.mass K x y * lattice K)

theorem raw_pos {k : Option ℕ} (hK : 1344000 ≤ K) (hb : 0 < β)
    (hv : valid (Mode n O) k) (hc : 0 ≤ corr G k β (V i) (V j) x y) :
    0 ≤ raw G V k β K x y i j :=
  div_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hc (center_pos G k β hv hb.le).le))
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (mass_lower hK ..))

theorem raw_scale {k : Option ℕ} (hb : 0 < β) (hv : valid (Mode n O) k) :
    raw G V k β K x y i j / zeroW G k β n * (theta K^2 / lattice K) =
      scaleAt G k β K x y * corr G k β (V i) (V j) x y := by
  have hz := center_pos G k β hv hb.le
  have he (a b r t : ℝ) :
      (a * (b / emptyW G k β n 0) / r) / (1 / emptyW G k β n 0) * t = a*b/r*t := by
    simp only [div_eq_mul_inv,one_mul,inv_inv]
    field_simp
  unfold raw read zeroW scaleAt
  rw [he]
  ring

theorem Slice.physical (h : Slice G k Y V β p) (hc : Coverage Y V β p M)
    (hK : 134400000 < K) (hβ : 0 < β) (hr : Reads Y β K) (ha : 0 < a)
    (hs : Tracks Y V β A) (hl : ∀ i, Leads K (A i i) a) (hxy : Remote X W)
    (hp : ∀ᶠ n in atTop, 0 ≤ corr G (k n) β (V i) (V j) (X n) (W n)) :
    Tendsto (fun n => scaleAt G (k n) β K (X n) (W n) *
      corr G (k n) β (V i) (V j) (X n) (W n)) atTop (𝓝 a) := by
  have hk : 0 < K := by linarith
  have hm : 1344000 ≤ K := by linarith
  obtain ⟨hz,hq⟩ := hc.common hk hβ hr
  have hh := h.magnitude (a:=lattice K*a) hK (mul_nonneg (Real.exp_pos _).le ha.le) hq hxy
    (hc.square hm hβ hr hs hl hxy i j)
  have ht := theta_pos hk
  have he := (hh.div (h.zero hz) (pow_ne_zero 2 ht.ne')).mul_const (theta K^2/lattice K)
  have hw : 0 < lattice K := Real.exp_pos _
  rw [show lattice K * a / theta K ^ 2 * (theta K ^ 2 / lattice K) = a by field_simp] at he
  refine he.congr' ?_
  filter_upwards [hp,h] with n hn hv
  rw [Pi.div_apply,abs_of_nonneg (raw_pos hm hβ hv.1 hn),raw_scale hβ hv.1]

end Lumen
end Plaquette
