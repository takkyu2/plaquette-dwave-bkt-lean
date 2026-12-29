module

public import Plaquette.ArborField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The same positive functional enforces the constraints on every subgraph. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Arbor
open Filter Topology Harmonic Polymer Seed.Coat Coarse.Choices Veil Angular
open scoped Classical ComplexConjugate
variable {n N M D : ℕ} {a t b c r : ℝ} {F H : Errors n} {A B S T : Part n} {x y z : Site n}
  {j k : Current n} {e f : Bond n} {θ : Bond n → ℝ}

def finite (F : Errors n) (N : ℕ) (A : Part n) :=
  ∑ j ∈ box A (2*N), if legal j then F A j else 0

def draw (F : Errors n) (N : ℕ) (A : Part n) (v : Potential n) :=
  polynomial F (probe v) N A

theorem show_draw (F : Errors n) (N : ℕ) (A : Part n) :
    draw F N A = ∑ j ∈ box A (2*N), (↑(F A j):ℂ) • Angular.tone (detect j) := by
  funext v
  rw [draw,polynomial,Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply,smul_eq_mul,painted,mul_comm]

theorem quadrature (n N : ℕ) :
    ∃ L : Mean (Potential n), Helps L ∧
      ∀ (F : Errors n) (S : Part n), L (draw F N S) = (↑(finite F N S):ℂ) := by
  obtain ⟨L,hL,h₀,hs⟩ := selector ((box (univ : Part n) (2*N)).image detect)
  refine ⟨L,hL,fun F S => ?_⟩
  rw [show_draw,map_sum,finite,Complex.ofReal_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [map_smul,smul_eq_mul]
  split_ifs with h
  · rw [(detect_zero ..).mpr h,h₀,mul_one]
  have hu : j ∈ box univ (2*N) :=
    mem_box.mpr ⟨fun e h => (h (mem_univ e)).elim,(mem_box.mp hj).2⟩
  rw [hs _ (mem_image_of_mem _ hu) (mt (detect_zero ..).mp h),mul_zero,Complex.ofReal_zero]

theorem Costed.finite_ratio (h : Costed a F) (ha : Big a) (hn : Bright a N) (hA : A ⊆ S) :
    Ratio (((S.card:ℝ)-A.card)*rentSum a) (finite F N S) (finite F N A) := by
  obtain ⟨L,hl,he⟩ := quadrature n N
  have hh := Ratio.transfer (p:=draw F N S) (q:=draw F N A) hl
    (fun v => h.restrict ha hn (probe v) hA)
  rwa [he,he,Complex.ofReal_re,Complex.ofReal_re] at hh

end Arbor
end Plaquette
