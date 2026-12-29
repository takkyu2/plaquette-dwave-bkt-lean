module

public import Plaquette.DawnEnergy
public import Plaquette.WaveDecay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Separation of the lattice constant from the Euclidean power in the ordered limit. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Alder
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height
set_option synthInstance.maxSize 4096
variable {u v : SpinWave.Point} {κ : ℕ → ℝ} {φ : ℕ → ℕ}

open Height.Slate
variable {U W : ℕ → SpinWave.Point}

def scale (K : ℝ) (u v : SpinWave.Point) := Real.exp (Real.log (Slate.length u v) * SpinWave.eta K)

def lattice (K : ℝ) := Real.exp (Slate.constant * SpinWave.eta K)

theorem far.gain (h : far U W) (hK : 0 < K)
    (hκ : Tendsto κ atTop (𝓝 K)) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun i : ℕ × ℕ =>
      Horizon.gain (κ i.2) (place (φ i.2) (U i.1)) (place (φ i.2) (W i.1)) /
        scale K (U i.1) (W i.1)) grid (𝓝 (lattice K)) := by
  have he := eta_limit hK hκ
  let f (i : ℕ) := Real.log (Slate.length (U i) (W i))
  have hh : Tendsto (fun i : ℕ × ℕ => f i.1 * (SpinWave.eta (κ i.2) - SpinWave.eta K)) grid (𝓝 0) := by
    refine along_grid (f:=fun j k => f j * (SpinWave.eta (κ k) - SpinWave.eta K)) (Eventually.of_forall fun j => ?_)
    simpa only [sub_self,mul_zero] using (he.sub_const (SpinWave.eta K)).const_mul (f j)
  have hi := ((((h.rest hφ).add_const Slate.constant).mul (he.comp along_second)).add hh).rexp
  rw [zero_add,add_zero] at hi
  refine hi.congr' ?_
  filter_upwards [(hκ.comp along_second).eventually (lt_mem_nhds hK)] with i hpos
  change 0 < κ i.2 at hpos
  simp only [Function.comp_def,Alder.rest,f,Horizon.gain,scale,← Real.exp_sub]
  apply congrArg Real.exp
  unfold SpinWave.eta
  have hpi := Real.pi_pos
  field_simp
  ring

end Alder
end Plaquette
