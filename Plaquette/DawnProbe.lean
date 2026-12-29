module

public import Plaquette.DawnGain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transfer any subsequential amplitude to the normalized finite-volume probes. -/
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

abbrev ArrayOf (Z : Type) := Z → Z → SpinWave.Point → SpinWave.Point → ℝ

def Samples (G : Cell O I B) (V : Z → Fin 4 → O) (β : ℝ) (A : ArrayOf Z) :=
  ∀ i j u v, u ≠ v → Tendsto (fun n => corr G none β (V i) (V j) (place n u) (place n v))
    atTop (𝓝 (A i j u v))

def scaled (K : ℝ) (f : SpinWave.Point → SpinWave.Point → ℝ) (u v : SpinWave.Point) :=
  scale K u v * f u v

def probe (G : Cell O I B) (V : Z → Fin 4 → O) (β : ℝ) (κ : ℕ → ℝ)
    (φ : ℕ → ℕ) (i j : Z) (U W : ℕ → SpinWave.Point) (k : ℕ × ℕ) :=
  value G V β (κ k.2) (place (φ k.2) (U k.1)) (place (φ k.2) (W k.1)) i j

variable {A : ArrayOf Z} {a : ℝ}

theorem Tests.probe (h : Tests G V β K α t D κ φ)
    (hs : Samples G V β A) (hd : far U W)
    (ht : Tendsto (fun k => scaled K (A i j) (U k) (W k)) atTop (𝓝 a)) :
    Tendsto (Alder.probe G V β κ φ i j U W) grid (𝓝 (lattice K*a)) := by
  have hg := hd.gain h.pos h.width h.grows
  have hc := iterated (f:=fun k l => scale K (U k) (W k) *
    corr G none β (V i) (V j) (place (φ l) (U k)) (place (φ l) (W k)))
    (hd.apart.mono fun k hk => ((hs i j _ _ hk).comp h.grows).const_mul _) ht
  have hm : Tendsto (fun k : ℕ × ℕ => Horizon.mass (κ k.2) (place (φ k.2) (U k.1))
      (place (φ k.2) (W k.1))) grid (𝓝 (theta K ^ 2)) :=
    along_grid (f:=fun k l => Horizon.mass (κ l) (place (φ l) (U k)) (place (φ l) (W k)))
      (Eventually.of_forall fun _ => mass_limit h.pos h.width h.grows _ _)
  have hp := pow_ne_zero 2 (theta_pos h.pos).ne'
  have hh := (((hg.mul hc).mul (h.mass.comp along_second)).div hm hp)
  rw [mul_div_cancel_right₀ _ hp] at hh
  refine hh.congr (fun k => ?_)
  have hv : scale K (U k.1) (W k.1) ≠ 0 := (Real.exp_pos _).ne'
  simp only [Pi.div_apply,Function.comp_apply,Alder.probe,value,weight]
  rw [← mul_assoc,div_mul_cancel₀ _ hv]
  ring

end Alder
end Plaquette
