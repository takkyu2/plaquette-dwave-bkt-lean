module

public import Plaquette.DawnVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Comparison sequences with identified width, mass and a fixed distance threshold. -/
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

structure Tests (G : Cell O I B) (V : Z → Fin 4 → O) (β K α t : ℝ) (D : ℕ)
    (κ : ℕ → ℝ) (φ : ℕ → ℕ) : Prop where
  pos : 0 < K
  width : Tendsto κ atTop (𝓝 K)
  grows : Tendsto φ atTop atTop
  mass : Tendsto (fun i => 1 / emptyW G none β (φ i) 0) atTop (𝓝 (theta K ^ 2))
  test : ∀ i, Test G V β α t (κ i) D (φ i)

theorem Boxes.extract (h : Alder.Boxes G V β p M α) (hK : 0 < K) (hβ : 0 < β)
    (hr : Reads G β K) (ht : 0 < t) (ht' : t ≤ 1/100) :
    ∃ D κ φ, Tests G V β K α t D κ φ := by
  obtain ⟨D,δ,hd,hd',hb⟩ := h t ht ht'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  have hh (i : ℕ) := hN (i+N) (by omega)
  choose k hk using hh
  have hv (i : ℕ) : k i ∈ Set.Icc 1344000 M := ⟨(hk i).lower,(hk i).higher⟩
  obtain ⟨L,hL,ψ,hψ,he⟩ := isCompact_Icc.tendsto_subseq hv
  have hu : Tendsto (fun i => ψ i + N) atTop atTop :=
    (tendsto_add_atTop_nat N).comp hψ.tendsto_atTop
  have hh' := identify hK hβ hr (by linarith only [hL.1]) he hu hd hd' (fun i => hk (ψ i))
  subst L
  exact ⟨D,k ∘ ψ,_,hK,he,hu,vacuum hK he hu hd (fun i => hk (ψ i)),fun i => (hk (ψ i)).test⟩

end Alder
end Plaquette
