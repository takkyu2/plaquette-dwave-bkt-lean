module

public import Plaquette.StemMeans
public import Plaquette.WavePick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniqueness of the stiffness on the unrestricted sequence of square tori. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

open SpinWave PairLimit

def Signature (u : ℕ → ℝ) (K : ℝ) :=
  ∀ D, 13440000 ≤ D+1 → Power K (D+1) (u D/64)

theorem Signature.decay {K : ℝ} {u : ℕ → ℝ} (h : Signature u K) :
    Tendsto (fun D => ratio (D+1) (u D/64)) atTop (𝓝 (SpinWave.eta K)) := by
  have hd : Tendsto (fun D : ℕ => D+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id
  have hp : ∀ᶠ D in atTop, Power K (D+1) (u D/64) :=
    (hd.eventually (eventually_ge_atTop 13440000)).mono (fun D hD => h D hD)
  have ht := ratio_limit (κ:=fun _ => K) (z:=fun D => u D/64) hd hp
  simpa using ht.add_const (SpinWave.eta K)

theorem Signature.unique {K J : ℝ} {u : ℕ → ℝ} (h : Signature u K) (h' : Signature u J)
    (hk : 0 < K) (hj : 0 < J) : K = J := by
  have he := tendsto_nhds_unique h.decay h'.decay
  unfold SpinWave.eta at he
  have hp := Real.pi_pos
  field_simp at he
  exact he.symm

variable {c β : ℝ} {S : ℕ → ℕ → ℝ} {F₀ : ℕ → ℝ}

theorem identify {κ : ℕ → ℝ} (hc : 0 < c)
    (hs : ∀ D, ∃ u, Tendsto (fun n => S n D) atTop (𝓝 u))
    (hk : ∀ᶠ n in atTop, c ≤ κ n ∧ κ n ≤ 4000*c ∧ Samples n (κ n) (S n)) :
    ∃ K, c ≤ K ∧ K ≤ 4000*c ∧ Tendsto κ atTop (𝓝 K) := by
  choose u hu using hs
  have hr : ∀ᶠ n in atTop, κ n ∈ Set.Icc c (4000*c) :=
    hk.mono fun _ h => ⟨h.1,h.2.1⟩
  have hh : ∀ K, c ≤ K → K ≤ 4000*c → ∀ ψ : ℕ → ℕ,
      StrictMono ψ → Tendsto (κ ∘ ψ) atTop (𝓝 K) → Signature u K := by
    intro K hl _ ψ hψ ht D hd
    refine Power.limit (hc.trans_le hl) ht (((hu D).comp hψ.tendsto_atTop).div_const 64) ?_
    filter_upwards [hψ.tendsto_atTop.eventually hk,
      hψ.tendsto_atTop.eventually (eventually_ge_atTop (2*(D+1)))] with i hi ht
    exact hi.2.2 D hd (by unfold side;omega)
  obtain ⟨K,hl,hu,_,ht⟩ := pin (P:=Signature u) hr hh (fun _ _ h₁ h₂ h g =>
    h.unique g (hc.trans_le h₁) (hc.trans_le h₂))
  exact ⟨K,hl,hu,ht⟩

end Stem
end Plaquette
