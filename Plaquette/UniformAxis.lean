module

public import Plaquette.UniformSave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two diagonal coefficients agree at every root, the mixed coefficient vanishes and the common value is real. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}


open Picture
open scoped ComplexConjugate

theorem axis_common (k : ℕ) (o : Site n) (i : Bool) :
    Test.factor k o i = Test.factor k (0:Site n) false := by
  have h : Test.factor k (0+o) i = Test.factor k (0:Site n) i := (relocate o).scalar k 0 i
  rw [zero_add] at h; rw [h]
  cases i
  · rfl
  exact (exchange n).scalar k 0 false

theorem Uniform.isotropic (g : Uniform j F) (k : ℕ) (ha : 1000*spanR j < side n)
    (hp : Supported j F) : Isotropic j k F := by
  have ht (o : Site n) (i l : Bool) :
      tensor j k F o i l = tensor j k F 0 i l := by
    have h := (frameOnly (relocate o)).moment_go k (g.trans o) ha hp 0 i l
    change tensor j k F (0+o) i l = (1:ℂ)*1*tensor j k F 0 i l at h
    simpa using h
  refine ⟨fun o => ?_,fun o i => ?_,?_,axis_common k⟩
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
  have h := (conjugate n).moment_go k g.real ha hp 0 false false
  change tensor j k F 0 false false = (1:ℂ)*1*conj (tensor j k F 0 false false) at h
  rw [one_mul,one_mul] at h
  apply Complex.ext
  · simp
  have hh := congrArg Complex.im h
  rw [Complex.conj_im] at hh
  rw [Complex.ofReal_im]
  linarith

end Coarse
end Plaquette
