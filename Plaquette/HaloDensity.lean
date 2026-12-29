module

public import Plaquette.HaloInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Uniform Euclidean asymptotics and continuous dependence on the physical density. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    {G : ℝ → Cell P I E} {v : Copy m → Fin 4 → P} {β c : ℝ} {K a : ℝ → ℝ} {S : Set ℝ}
    {W : ℝ → Kernel (Option (Copy m × Copy m))} {s : ℝ} {u : ℕ → ℝ}
    {X Y : ℕ → Point} {i j : Copy m}

def ByDensity {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
    (G : ℝ → Cell P I E) (v : Copy m → Fin 4 → P) (β : ℝ) (K ρ : ℝ → ℝ) (S B : Set ℝ)
    (W : ℝ → SpinWave.Kernel (Option (Copy m × Copy m))) :=
  ∃ A q : ℝ → ℝ, ContinuousOn A S ∧ ContinuousOn q B ∧
    ContinuousOn (K ∘ q) B ∧ ContinuousOn (A ∘ q) B ∧ (∀ b ∈ B, q b ∈ S ∧ ρ (q b) = b) ∧
    (∀ s ∈ S, 0 < A s ∧ SpinWave.Local (values (G s) v (fun _ => none) β) id (W s)) ∧
    ∀ x y : ℕ → SpinWave.Point, Tendsto (fun n => SpinWave.radius (x n) (y n)) atTop atTop →
      ∀ i, TendstoUniformlyOn (fun n s =>
        SpinWave.euclid (x n) (y n) ^ SpinWave.eta (K s) * W s i (x n) (y n)) A atTop S

theorem by_density {ρ : ℝ → ℝ} {B : Set ℝ} (hS : IsCompact S)
    (hρ : ContinuousOn ρ S) (he : ∀ b ∈ B, ∃! s, s ∈ S ∧ ρ s = b)
    (h : UniformPhase G v β K S) (hen : Envelope G v β K S) :
    ∃ W, ByDensity G v β K ρ S B W := by
  obtain ⟨A,W,hA,hw,ht⟩ := hen
  obtain ⟨q,hq,hh⟩ := inverse_field hS hρ he
  have hm : Set.MapsTo q B S := fun b hb => (hh b hb).1
  exact ⟨W,A,q,hA,hq,h.1.comp hq hm,hA.comp hq hm,hh,hw,ht⟩

theorem ByDensity.share {ρ : ℝ → ℝ} {B : Set ℝ} {F : Cell P I E} {k : ℕ → Option ℕ}
    (h : ByDensity G v β K ρ S B W) (hs : s ∈ S)
    (hx : ∃ U, SpinWave.Local (values (G s) v (fun _ => none) β) id U ∧
      SpinWave.Local (values F v k β) id U) :
    SpinWave.Local (values F v k β) id (W s) := by
  obtain ⟨A,q,_,_,_,_,_,hw,_⟩ := h
  obtain ⟨U,hU,hU'⟩ := hx
  intro x y hxy i
  rw [tendsto_nhds_unique ((hw s hs).2 x y hxy i) (hU x y hxy i)]
  exact hU' x y hxy i

end Result
end Plaquette
