module

public import Plaquette.DawnRectangle
public import Plaquette.DawnSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Isotropic leading coefficient for every ordered pair of internal indices. -/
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

variable {A : ArrayOf Z} {f : SpinWave.Point → SpinWave.Point → ℝ}

def FormOf (K : ℝ) (f : SpinWave.Point → SpinWave.Point → ℝ) :=
  ∀ u v, u ≠ v → Power K (radius u v) (f u v)

def Leads (K : ℝ) (f : SpinWave.Point → SpinWave.Point → ℝ) (a : ℝ) :=
  ∀ U W, far U W → Tendsto (fun k => scaled K f (U k) (W k)) atTop (𝓝 a)

theorem far.sub (h : far U W) (hφ : Tendsto φ atTop atTop) : far (U ∘ φ) (W ∘ φ) :=
  Tendsto.comp h hφ

def axis (k : ℕ) : SpinWave.Point := (k,0)
theorem along_axis : far axis (fun _ => 0) := by
  simp only [far,axis,SpinWave.radius,Prod.fst_zero,Prod.snd_zero,sub_zero,
    Int.natAbs_natCast,Int.natAbs_zero,Nat.max_zero]
  exact tendsto_id

theorem FormOf.cluster (h : FormOf K f) (hK : 0 < K) (hd : far U W) :
    ∃ a, 0 < a ∧ ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Tendsto (fun k => scaled K f (U (φ k)) (W (φ k))) atTop (𝓝 a) := by
  have hv : ∀ᶠ k in atTop, scaled K f (U k) (W k) ∈ Set.Icc (low K) (high K) :=
    hd.apart.mono fun k hk => compact_value hK hk (h _ _ hk)
  obtain ⟨a,ha,φ,hφ,he⟩ := isCompact_Icc.tendsto_subseq' hv.frequently
  exact ⟨a,(low_pos K).trans_le ha.1,φ,hφ.tendsto_atTop,he⟩

theorem Singular.limit (h : Singular K A) (he : EvenPairs A) (hK : 0 < K)
    (hf : FormOf K (A i j)) : ∃ a, 0 < a ∧ Leads K (A i j) a := by
  obtain ⟨a,ha,φ,hφ,ht⟩ := hf.cluster hK along_axis
  refine ⟨a,ha,?_⟩
  intro U W hd
  by_contra hh
  obtain ⟨s,hs,hs'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨ψ,hψ,hψ'⟩ := frequently_iff_seq_forall.mp hs'
  obtain ⟨b,hb,τ,hτ,ht'⟩ := hf.cluster hK (hd.sub hψ)
  have hx := h.unique he (along_axis.sub hφ) ((hd.sub hψ).sub hτ) ht ht' ha hb
  rw [← hx] at ht'
  obtain ⟨k,hk⟩ := (ht'.eventually hs).exists
  exact hψ' (τ k) hk

end Alder
end Plaquette
