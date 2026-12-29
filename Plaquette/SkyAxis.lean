module

public import Plaquette.SkyTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Spatial symmetry alone makes the extracted tensor a complex scalar. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Coarse.Sky
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d m : ℕ} {X Y : Label n} {o x y : Site n}
    {P Q : Packet n} {F G : Batch n} {i l : Bool} {t u : ℝ}
    {a s h b r M N ρ E R T U V : ℝ} {z : ℂ} {v : State n} {D₀ : Background n}

open Picture

structure Spatial (j : ℕ) (F : Batch n) : Prop where
  trans : ∀ o, (frameOnly (relocate o)).Carries j F
  swap : (frameOnly (exchange n)).Carries j F
  mirror : (frameOnly (reverseX n)).Carries j F
  flip : (reverseAll n).Carries j F

theorem spatial (g : Uniform j F) : Spatial j F := ⟨g.trans,g.swap,g.mirror,g.flip⟩

structure Round (j k : ℕ) (F : Batch n) : Prop where
  off : ∀ o, tensor j k F o false true = 0
  equal : ∀ o i, tensor j k F o i i = tensor j k F 0 false false

def delta (j k : ℕ) (F : Batch n) :=
  tensor j k F 0 false false * (Test.factor k 0 (n:=n) false:ℂ)

theorem at_zero (g : Isotropic j k F) : delta j k F = ↑(changeT j k F) := by
  rw [delta,changeT,Complex.ofReal_mul,g.real]

theorem Spatial.round (g : Spatial j F) (k : ℕ) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : Round j k F := by
  have ht (o : Site n) (i l : Bool) :
      tensor j k F o i l = tensor j k F 0 i l := by
    have h := (frameOnly (relocate o)).moment_go k (g.trans o) ha hp 0 i l
    change tensor j k F (0+o) i l = (1:ℂ)*1*tensor j k F 0 i l at h
    simpa using h
  refine ⟨fun o => ?_,fun o i => ?_⟩
  · rw [ht]
    have h := (frameOnly (reverseX n)).moment_go k g.mirror ha hp 0 false true
    change tensor j k F (-(0:Coord n),0) false true = (-1:ℂ)*1*tensor j k F 0 false true at h
    rw [neg_zero,show ((0:Coord n), (0:Coord n)) = (0:Site n) by rfl] at h
    linear_combination h/2
  · rw [ht]
    cases i
    · rfl
    have h := (frameOnly (exchange n)).moment_go k g.swap ha hp 0 false false
    change tensor j k F 0 true true = (1:ℂ)*1*tensor j k F 0 false false at h
    simpa using h

theorem Round.direction (g : Round j k F) (z : ℂ) :
    (basic j k F z).direction j = mode k (delta j k F + z) := by
  funext o
  rw [direction_split,g.off,zero_smul,add_zero,g.equal o false,g.equal o true,mode,mode,
    add_smul,delta,marginal,smul_add]
  have hu : (Test.factor k (0:Site n) false:ℂ) ≠ 0 := by
    exact_mod_cast (factor_pos ..).ne'
  simp only [axis,axis_common k o false,axis_common k o true,smul_add,smul_smul,mul_assoc,
    mul_inv_cancel₀ hu,mul_one]


end Coarse.Sky
end Plaquette
