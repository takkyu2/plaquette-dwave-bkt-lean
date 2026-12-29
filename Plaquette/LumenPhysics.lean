module

public import Plaquette.LumenLimit
public import Plaquette.LumenSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The measured Fourier coefficient and the resistor network use only the physical definitions. -/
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

theorem network : Network (fun _ => resistance) := by
  intro n x y
  refine ⟨voltage x y,drop_at ..,fun z => ?_⟩
  rw [← lap_at,charge_solve,source,Pi.sub_apply]
  simp only [dot,Pi.single_apply]

theorem displaced_eq (x y : Site n) : displaced K x y = Horizon.mass K x y := by
  rw [Horizon.mass,profile,all_pairs]
  rfl

theorem correct_eq (G : Cell O I B) (j : Option ℕ) (β K : ℝ) (x y : Site n) :
    correct K (ratio G j β n) (resistance x y) x y = scaleAt G j β K x y := by
  rw [correct,displaced_eq]
  rfl

theorem Slice.wound (h : Slice G k Y V β p) (hβ : 0 < β) :
    Wound G k β (fun n => ratio G (k n) β n) := by
  filter_upwards [h] with n hn
  let c := record G (k n) β (1:RealOp O n (k n))
  have hh := center_pos G (k n) β hn.1 hβ.le
  have hz := Z_pos G hn.1 β
  have he : c 0 / Plaquette.Z (k n) (H G n) β = emptyW G (k n) β n 0 := rfl
  rw [← he] at hh
  have he' : twice once = fun i => if i then 0 else 2 := by
    funext i;cases i <;> norm_num [twice,once]
  refine ⟨c,(div_pos_iff_of_pos_right hz).mp hh,?_,projected G _ β hn.1 (1:RealOp O n (k n))⟩
  simp only [ratio,closedRatio,he',emptyW,joint,c,div_div_div_cancel_right₀ hz.ne']

end Lumen
end Plaquette
