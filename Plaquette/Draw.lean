module

public import Plaquette.CircuitExpand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A compact choice of counterterms, followed along one subsequence for every source and twist. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Seed
open scoped Classical
open Matrix Finset Test Polymer Coarse
open Height hiding flat
variable {n j k : ℕ} {X Y : Label n} {o x y : Site n} {s h b p q r : ℝ}
    {I J : Flow n} {ψ φ : Face n} {m : Site n → ℤ}

open Coarse.Choices
variable {α β : Type} {a z : ℝ} {U : Finset ℤ} {T : ℝ → ℝ}
  {S : Set ℝ} {i : ℕ} {l : Bool} {π₀ : Picture n}

namespace Circuit
open Pool Coarse.Background Harmonic
variable {C : Circuit n α} {f g : α → ℝ} {σ : Equiv.Perm α} {ε : ℝ}

open Filter Topology
variable {u : ℕ → ℝ} {e : ℕ → ℕ} {w : Winding}

structure Draw (a z : ℝ) (u : ℕ → ℝ) : Prop where
  target : z ∈ Theta.interval a
  within : ∀ j, u j ∈ Theta.interval a
  lim : Tendsto u atTop (𝓝 z)

theorem pick {P : ℕ → ℝ → Prop} (h : ∀ i, ∃ z ∈ Theta.interval a, P i z) :
    ∃ (z : ℝ) (u : ℕ → ℝ) (e : ℕ → ℕ), Draw a z u ∧ Tendsto e atTop atTop ∧
      ∀ i, P (e i) (u i) := by
  choose v hv hp using h
  obtain ⟨z,hz,e,he,hl⟩ := isCompact_Icc.tendsto_subseq hv
  exact ⟨z,v ∘ e,e,⟨hz,fun j => hv _,hl⟩,he.tendsto_atTop,fun i => hp _⟩

theorem Draw.through (g : Draw a z u) : Tendsto u atTop (𝓝[Theta.interval a] z) :=
  tendsto_nhdsWithin_iff.mpr ⟨g.lim,Eventually.of_forall g.within⟩

theorem Draw.root (g : Draw a z u) (ha : Big a) :
    Tendsto (fun i => Theta.root a (u i)) atTop (𝓝 (Theta.root a z)) :=
  (Theta.Width.root_cont ha z g.target).tendsto.comp g.through

theorem Draw.width (g : Draw a z u) (ha : Big a) (i : ℕ) (v : Current n) :
    Tendsto (fun k => Pool.width a i (u k) v) atTop (𝓝 (Pool.width a i z v)) := by
  refine tendsto_finsetProd _ fun x _ => tendsto_const_nhds.add ?_
  exact (Theta.Width.coeff_cont ha i (v x) z g.target).tendsto.comp g.through

theorem Draw.mode (g : Draw a z u) (ha : Big a) (I : Flow n) (φ : Face n)
    (A : Flow n) (m : Site n → ℤ) :
    Tendsto (fun j => onScale (Theta.root a (u j)) I φ A 0 m) atTop
      (𝓝 (onScale (Theta.root a z) I φ A 0 m)) := by
  have h₀ := ha.pos.trans_le (Theta.Width.root_mem ha g.target).1
  have h₁ (j : ℕ) := ha.pos.trans_le (Theta.Width.root_mem ha (g.within j)).1
  by_cases h : ∑ x, m x = 0
  · let m' : NeutralZ n := ⟨m,h⟩
    rw [on_scale h₀ I φ A 0 m']
    have he (j : ℕ) : onScale (Theta.root a (u j)) I φ A 0 m = planeGas ((Theta.root a (u j))^2) I φ A m' := on_scale (h₁ j) I φ A 0 m'
    simp only [he]
    have ht := (g.root ha).pow 2
    have hw := (tendsto_const_nhds (x:=edge A I)).div ht (by positivity)
    have hv := (tendsto_const_nhds (x:=Height.cost (Height.free A))).div (ht.const_mul 2) (by positivity)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.sub hv)).cexp.mul
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((ht.const_mul (-2*Real.pi^2)).mul_const (Jacobi.q (inverseL n) (chargeZ m')))).sub
        tendsto_const_nhds).cexp
  simp only [scale_vanish h₀ I φ A 0 h,fun j => scale_vanish (h₁ j) I φ A 0 h]
  exact tendsto_const_nhds

end Circuit

end Seed
end Plaquette
