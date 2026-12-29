module

public import Plaquette.WaveLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! A converging width on a local subsequence gives the sharp infinite-volume exponent. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology PairLimit Height
set_option synthInstance.maxSize 4096


variable {X : Type} {n : ℕ} {V : Boxes X} {φ : ℕ → ℕ} {G : Kernel X}
variable {κ : ℕ → ℝ} {K L : ℝ}

theorem eta_pos (hK : 0 < K) : 0 < eta K := by unfold eta;positivity

theorem eta_limit (hK : 0 < K) (h : Tendsto κ atTop (𝓝 K)) :
    Tendsto (fun n => eta (κ n)) atTop (𝓝 (eta K)) :=
  tendsto_const_nhds.div (tendsto_const_nhds.mul h) (by positivity)

theorem factor_limit (hK : 0 < K) (h : Tendsto κ atTop (𝓝 K)) (d : ℕ) :
    Tendsto (fun n => (1+(d:ℝ))^(-eta (κ n))) atTop (𝓝 ((1+(d:ℝ))^(-eta K))) := by
  simp only [Real.rpow_def_of_pos (show 0 < 1+(d:ℝ) by positivity)]
  exact (tendsto_const_nhds.mul (eta_limit hK h).neg).rexp

theorem Power.limit {z : ℕ → ℝ} {s : ℝ} {d : ℕ} (hK : 0 < K)
    (h : Tendsto κ atTop (𝓝 K)) (hz : Tendsto z atTop (𝓝 s))
    (hp : ∀ᶠ i in atTop, Power (κ i) d (z i)) : Power K d s :=
  ⟨le_of_tendsto_of_tendsto ((factor_limit hK h d).const_mul _) hz
      (hp.mono fun _ h => h.1),
   le_of_tendsto_of_tendsto hz ((factor_limit hK h d).const_mul _)
      (hp.mono fun _ h => h.2)⟩

theorem Local.sub (h : Local V φ G) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    Local V (φ ∘ ψ) G :=
  fun x y hxy a => (h x y hxy a).comp hψ.tendsto_atTop

theorem Local.decay (h : Local V φ G) (hφ : StrictMono φ)
    (hV : ∀ᶠ n in atTop, Bounds V n (κ n)) (hK : 0 < K)
    (hκ : Tendsto (κ ∘ φ) atTop (𝓝 K)) : Decay G K := by
  have ht : ∀ x y, x ≠ y → ∀ a, Power K (radius x y) (G a x y) := by
    intro x y hxy a
    apply Power.limit hK hκ (h x y hxy a)
    filter_upwards [hφ.tendsto_atTop.eventually hV,hφ.tendsto_atTop.eventually (radius_eq x y),
      hφ.tendsto_atTop.eventually (place_ne hxy)] with n hn he hh
    rw [← he]
    exact hn _ _ hh a
  refine ⟨ht,?_⟩
  intro x y a hd
  have hb : ∀ᶠ i in atTop, Power K (radius (x i) (y i)) (G (a i) (x i) (y i)) := by
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
    exact ht _ _ (fun e => by simp [e,radius] at hi) _
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_zero] using (ratio_limit (κ:=fun _ => K) hd hb).norm

theorem unique_decay [Nonempty X] (hK : 0 < K) (hL : 0 < L)
    (h : Decay G K) (g : Decay G L) : K = L := by
  let x : ℕ → Point := fun i => (i,0)
  have hd : Tendsto (fun i => radius (x i) 0) atTop atTop := by
    simp [radius,x]
    exact tendsto_id
  obtain ⟨a⟩ := ‹Nonempty X›
  have he := tendsto_nhds_unique (h.2 x (fun _ => 0) (fun _ => a) hd)
    (g.2 x (fun _ => 0) (fun _ => a) hd)
  unfold eta at he
  have hp := Real.pi_pos
  field_simp at he
  exact he.symm

end SpinWave
end Plaquette
