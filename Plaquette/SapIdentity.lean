module

public import Plaquette.SapTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Cancel all scalar trace factors between two volumes before taking the field derivative. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

namespace Tide
open Angular


open Cellar.Wire.Vapor
variable {s s' : ℝ}

variable {k : ℕ} {T v ρ x₀ y₀ : ℝ} {f : ℕ → Copy m}

variable {δ₀ K M L : ℝ} {i D : ℕ}
  (Z₀ : Rain.Zone P B σ δ₀ K M L) (hf : Fresh f P.p)
  (hs : |s-P.γ| < δ₀)

include hf Z₀ hs in
theorem scalar_balance (n : ℕ) {t : ℝ} (ht : |t| < L) :
    chargedPressure P σ n r m q (s+t) =
      (fee (vary P σ (s+t)) r m q +
        Bough.value (Track.width P c) (tubeLine Z₀.valid.length B.population P σ f) n s t) /
          densityFactor r m := by
  have ht' := ht.trans Z₀.half.2.1
  have hw := (Z₀.within hs ht').1
  obtain ⟨U,hU⟩ := Z₀.cost (n:=n) (fun _ => f) hs (fun _ => hf)
  have hz : zero (vary P σ (s+t)) n r m q = common hw.length (vary P σ (s+t)) n m q *
      Arbor.bulk (Track.width P c) (tubeLine Z₀.valid.length B.population P σ f n s t) :=
    Z₀.center_eq (fun _ => f) hs hU t ht
  have hp := ((tube Z₀ hf hs n).cost ht).bulk_pos Z₀.valid.rate
  rw [chargedPressure,protectedLog,hz,Real.log_mul (common_pos hw.length hw.ok n).ne' hp.ne',
    scalar_fee hw,size_eq,Bough.value,Arbor.pressure]
  have hv := Flux.side_pos n
  have he : 0 < densityFactor r m := by unfold densityFactor; have := pop_pos (Label m); positivity
  field_simp

include hf Z₀ hs in
theorem slope_balance (hn : Large (expense P r m q) n r m) (hi : Large (expense P r m q) i r m)
    (hsn : Rain.Stage n (Track.width P c)) (hsi : Rain.Stage i (Track.width P c)) :
    let A := tubeLine Z₀.valid.length B.population P σ f
    deriv (chargedPressure P σ n r m q) s - deriv (chargedPressure P σ i r m q) s =
      (Bough.slope (Track.width P c) A n s - Bough.slope (Track.width P c) A i s) /
        densityFactor r m := by
  intro A
  let W (j : ℕ) := Bough.value (Track.width P c) A j s
  let H (j : ℕ) := chargedPressure P σ j r m q
  have he : (fun t => H n (s+t) - H i (s+t)) =ᶠ[𝓝 0]
      (fun t => (W n t-W i t)/densityFactor r m) := by
    filter_upwards [Bough.abs_small Z₀.half.1] with t ht
    unfold H W A
    rw [scalar_balance Z₀ hf hs n ht,scalar_balance Z₀ hf hs i ht]
    ring
  have hh (j : ℕ) (hj : Rain.Stage j (Track.width P c)) :
      HasDerivAt (W j) (Bough.slope (Track.width P c) A j s) 0 :=
    ((tube Z₀ hf hs j).sample Z₀.valid.rate Z₀.half.1 hj).1
  have hv := ((((hh n hsn).sub (hh i hsi)).div_const _).congr_of_eventuallyEq he).deriv
  have hx (j : ℕ) (hj : Large (expense P r m q) j r m) :
      HasDerivAt (fun t => H j (s+t)) (deriv (H j) s) 0 := by
    have hd := ((differentiable_charge Z₀.valid hj (Z₀.center hs).ok.setting.inside).differentiableAt
      one_ne_zero).hasDerivAt
    have hd' : HasDerivAt (H j) (deriv (H j) s) (s+0) := by rw [add_zero]; exact hd
    simpa only [Function.comp_def,mul_one] using hd'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add s)
  exact ((hx n hn).sub (hx i hi)).deriv.symm.trans hv

end Tide
end Track
end Plaquette
