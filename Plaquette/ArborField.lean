module

public import Plaquette.ArborMask
public import Plaquette.ArborStep
public import Plaquette.JadeProject
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Simultaneous projection onto conservation of charge and both zero seam currents. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}


abbrev Potential (n : ℕ) := Angular.Field n × ℝ × ℝ
def legal (j : Current n) := closed j ∧ dir j = 0
def detect (j : Current n) : Potential n →ₗ[ℝ] ℝ where
  toFun f := outflow j f.1 + f.2.1 * winding false j + f.2.2 * winding true j
  map_add' f g := by
    simp only [outflow,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_sub_add_comm,add_mul,
      sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [outflow,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      ← mul_sub,mul_assoc,← mul_sum,mul_add]

theorem detect_zero (j : Current n) : detect j = 0 ↔ legal j := by
  have ht (f : Potential n) : detect j f =
      outflow j f.1 + f.2.1 * winding false j + f.2.2 * winding true j := rfl
  constructor
  · intro h
    have hc : closed j := by
      intro f
      have he := ht (f,0,0)
      rw [h] at he
      simpa using he.symm
    refine ⟨hc,?_⟩
    funext b
    have hv := ht (0,1,0)
    have hw := ht (0,0,1)
    rw [h] at hv hw
    simp [hc _] at hv hw
    cases b
    · change winding false j = 0
      exact_mod_cast hv.symm
    change winding true j = 0
    exact_mod_cast hw.symm
  rintro ⟨hc,hd⟩
  have hu (b : Bool) : winding b j = 0 := congrFun hd b
  exact LinearMap.ext fun f => by rw [ht,hc _,hu,hu];simp

def probe (v : Potential n) (e : Bond n) :=
  (v.1 e.1 - v.1 (tip e)) + v.2.1 * cross false (e,false) + v.2.2 * cross true (e,false)

theorem painted (j : Current n) (v : Potential n) :
    Angular.tone (detect j) v = modulation (probe v) j := by
  change Complex.exp ((↑(outflow j v.1 + v.2.1 * winding false j +
    v.2.2 * winding true j):ℂ)*Complex.I) = _
  simp only [modulation,Angular.ray,outflow,winding,Int.cast_sum,Int.cast_mul,mul_sum,
    ← sum_add_distrib,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  refine prod_congr rfl fun e _ => ?_
  unfold probe
  congr 1
  push_cast
  ring

end Arbor
end Plaquette
