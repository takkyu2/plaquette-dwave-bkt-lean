module

public import Plaquette.LumenRef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The factor converting the raw determinant entry to a ratio of electronic Fourier coefficients. -/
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

def read (G : Cell O I B) (k : Option ℕ) (β K : ℝ) (x y : Site n) (v : ℝ) :=
  renorm (ratio G k β n) x y * v / Horizon.mass K x y

def raw (G : Cell O I B) (V : Z → Fin 4 → O) (k : Option ℕ) (β K : ℝ)
    (x y : Site n) (i j : Z) :=
  read G k β K x y (corr G k β (V i) (V j) x y / emptyW G k β n 0)

def factor (G : Cell O I B) (β K L : ℝ) (x y : Site n) :=
  (renorm (ratio G none β n) x y / Horizon.gain L x y) *
  (Horizon.mass L x y / Horizon.mass K x y)

theorem raw_eq {L : ℝ} (hL : 1344000 ≤ L) :
    raw G V none β K x y i j =
      factor G β K L x y * value G V β L x y i j := by
  have hg := gain_pos L x y
  have hm := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (mass_lower hL x y)
  have hx (a b m : ℝ) : a*b/m = (a/Horizon.gain L x y)*(Horizon.mass L x y/m)*
      (Horizon.gain L x y*b/Horizon.mass L x y) := by
    rw [div_eq_mul_inv _ m,div_eq_mul_inv _ m]
    field_simp
  exact hx _ _ _

theorem Fits.factor_limit (h : Fits Y V β p M t u κ D) (hf : Fades u)
    (hK : 1344000 ≤ K) (hk : Tendsto κ atTop (𝓝 K)) (X W : (n : ℕ) → Site n) :
    Tendsto (fun n => factor (Y n) β K (κ n) (X n) (W n)) atTop (𝓝 1) := by
  have he := (normalization hf (by linarith : 0 < K) hk h).2 X W
  simpa only [factor,one_mul] using he.mul (shift_ratio hK hk X W)

end Lumen
end Plaquette
