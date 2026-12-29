module

public import Plaquette.LumenVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A reference separation with its volume limit taken before its length grows. -/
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

def Tracks (Y : ℕ → Cell O I B) (V : Z → Fin 4 → O) (β : ℝ) (A : ArrayOf Z) :=
  ∀ i j u v, u ≠ v → Tendsto (fun n => corr (Y n) none β (V i) (V j) (place n u) (place n v))
    atTop (𝓝 (A i j u v))

def std (Y : ℕ → Cell O I B) (V : Z → Fin 4 → O) (β : ℝ) (κ : ℕ → ℝ)
    (i : Z) (k : ℕ × ℕ) :=
  value (Y k.2) V β (κ k.2) (place k.2 (axis k.1)) 0 i i

theorem at_axis (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K))
    (hv : Tendsto (fun i => zeroW (Y i) none β i) atTop (𝓝 (theta K ^ 2)))
    (hs : Tracks Y V β A) (ht : Leads K (A i i) a) :
    Tendsto (std Y V β κ i) grid (𝓝 (lattice K*a)) := by
  have hg := along_axis.gain hK hk (φ:=id) tendsto_id
  have hc := iterated (f:=fun k l => scale K (axis k) 0 *
    corr (Y l) none β (V i) (V i) (place l (axis k)) (place l 0))
    (along_axis.apart.mono fun k h => (hs i i _ _ h).const_mul _) (ht _ _ along_axis)
  have hm : Tendsto (fun k : ℕ × ℕ => Horizon.mass (κ k.2) (place k.2 (axis k.1))
      (place k.2 0)) grid (𝓝 (theta K ^ 2)) :=
    along_grid (f:=fun k l => Horizon.mass (κ l) (place l (axis k)) (place l 0))
      (Eventually.of_forall fun _ => mass_limit hK hk (φ:=id) tendsto_id _ _)
  have hp := pow_ne_zero 2 (theta_pos hK).ne'
  have hh := (((hg.mul hc).mul (hv.comp along_second)).div hm hp)
  rw [mul_div_cancel_right₀ _ hp] at hh
  refine hh.congr (fun k => ?_)
  have hu : scale K (axis k.1) 0 ≠ 0 := (Real.exp_pos _).ne'
  have he : place k.2 0 = 0 := by simp [place]
  simp only [Pi.div_apply,Function.comp_apply,id_eq,std,value,Alder.weight,he,zeroW]
  rw [← mul_assoc,div_mul_cancel₀ _ hu]
  ring

end Lumen
end Plaquette
