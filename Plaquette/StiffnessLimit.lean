module

public import Plaquette.CubicStiffness
public import Mathlib.Data.EReal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Thermodynamic, simultaneous, and zero-temperature lower limits of the equilibrium twist stiffness in the 3D 64-square crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
set_option synthInstance.maxSize 4096


variable {n d M : ℕ}


open Filter
variable {g β : ℝ}

abbrev Seams := (m : ℕ) → Cycle (2*m)

theorem cold_volume (β g : ℝ) :
    ∀ᶠ m : ℕ in atTop, β*g^2 ≤ 0.001 * volume 3 (2*m) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1000*(β*g^2))
  filter_upwards [eventually_ge_atTop k] with m hm
  have hh : (k:ℝ) ≤ m := by exact_mod_cast hm
  have hv : volume 3 (2*m) = Flow.length (2*m)^3 := Flow.count_cube _
  have h₁ : 1 ≤ Flow.length (2*m) := by
    unfold Flow.length; linarith only [Nat.cast_nonneg (α := ℝ) (2*m)]
  have h₂ : (m:ℝ) ≤ Flow.length (2*m) := by
    unfold Flow.length; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) m]
  rw [hv]
  linarith only [hk,hh,h₂,pow_le_pow_right₀ h₁ (by decide : (1:ℕ) ≤ 3)]

theorem stiffness_eventual (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    ∀ᶠ m : ℕ in atTop, ∀ a b, 10^(-8:ℤ)*g^2 < stiffness3 m tuned g β a b := by
  filter_upwards [eventually_ge_atTop (50000000:ℕ),cold_volume β g] with m hm hv
  exact cubic_stiffness (by omega) hg hi hb hc hv

theorem lower_extended {α : Type} {f : Filter α} [f.NeBot] {u : α → EReal}
    {c : EReal} (hc : ∀ᶠ i in f, c ≤ u i) : c ≤ liminf u f :=
  le_liminf_of_le (isBoundedUnder_of_eventually_le
    (Eventually.of_forall (fun i => (le_top : u i ≤ ⊤)))).isCoboundedUnder_ge hc

theorem stiffness_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (hb : 0 < β) (hc : 1/200 ≤ β*g^2) (a : Fin 3) (b : Seams) :
    ((10^(-8:ℤ)*g^2 : ℝ) : EReal) ≤
      liminf (fun m => (stiffness3 m tuned g β a (b m) : EReal)) atTop :=
  lower_extended ((stiffness_eventual hg hi hb hc).mono fun m h =>
    EReal.coe_le_coe_iff.mpr (h a (b m)).le)

theorem joint_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ))
    (B : ℕ → ℝ) (hb : ∀ᶠ m in atTop, 0 < B m ∧ 1/200 ≤ B m*g^2 ∧
       B m*g^2 ≤ 0.001 * volume 3 (2*m)) (a : Fin 3) (b : Seams) :
    ((10^(-8:ℤ)*g^2 : ℝ) : EReal) ≤
      liminf (fun m => (stiffness3 m tuned g (B m) a (b m) : EReal)) atTop := by
  apply lower_extended
  filter_upwards [eventually_ge_atTop (50000000:ℕ),hb] with m hm hh
  exact EReal.coe_le_coe_iff.mpr (cubic_stiffness (by omega) hg hi hh.1 hh.2.1 hh.2.2 a (b m)).le

theorem subsequent_liminf (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (a : Fin 3) (b : Seams) :
    ((10^(-8:ℤ)*g^2 : ℝ) : EReal) ≤
      liminf (fun β => liminf (fun m =>
        (stiffness3 m tuned g β a (b m) : EReal)) atTop) atTop := by
  apply lower_extended
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (1/200/g^2)] with β hb hc
  exact stiffness_liminf hg hi hb ((div_le_iff₀ (sq_pos_of_pos hg)).mp hc) a b

end Crystal
end Plaquette
