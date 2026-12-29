module

public import Plaquette.BellDom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The fixed Gaussian result contains no frequency cutoff and no interpolation in the interaction. -/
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

variable {V : α → Current n}

def Gives (C : Circuit n α) (V : α → Current n) := ∀ i ∈ C.list, C.wire i = realJ (V i)
def fixed (a : ℝ) (x y : Site n) (w : Winding) (b : Current n) :=
  block x y w (fun e m => Theta.bell (Theta.target a) (m - b e))

def sums (C : Circuit n α) (a : ℝ) (V : α → Current n) (f : α → ℝ)
    (x y : Site n) (w : Winding) : ℝ :=
  ∑ A ∈ C.list.powerset, C.money f A * fixed a x y w (∑ i ∈ A, V i)

theorem array_real (V : α → Current n) (A : Finset α) :
    realJ (∑ i ∈ A, V i) = ∑ i ∈ A, realJ (V i) := by
  ext
  simp [realJ]

theorem Gives.total (h : C.Gives V) {A : Finset α} (hA : A ∈ C.list.powerset) :
    C.line A = realJ (∑ i ∈ A, V i) :=
  (sum_congr rfl fun i hi => h i (mem_powerset.mp hA hi)).trans (array_real ..).symm

theorem Draw.pile (h : Draw a z u) (ha : Big a) (he : Tendsto e atTop atTop)
    (x y : Site n) (w : Winding) (b : Current n) :
    Tendsto (fun i => Circuit.pile a (e i) (u i) x y w (realJ b)) atTop
      (𝓝 (fixed a x y w b:ℂ)) := by
  simp_rw [fun i => pile_eq ha (h.within i) b x y w (e i)]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (block_limit x y w (F:=fun i r k => crop a (e i) (u i) (k-b r))
      (fun r => toll_sum (decay_mem ha).1 (b r) 2)
      (fun i _ _ => crop_drop ha (h.within i) _ _) (fun r k => crop_limit h ha he (k-b r)))

theorem Gives.converge (hv : C.Gives V) (h : Draw a z u) (ha : Big a)
    (he : Tendsto e atTop atTop) (f : α → ℝ) (x y : Site n) (w : Winding) :
    Tendsto (fun i => C.stack a (e i) (u i) f x y w) atTop (𝓝 (C.sums a V f x y w:ℂ)) := by
  simp only [stack,tally,sums,Complex.ofReal_sum,Complex.ofReal_mul]
  refine tendsto_finsetSum _ fun A hA => ?_
  rw [hv.total hA]
  exact (h.pile ha he x y w _).const_mul _

theorem Localized.fixed [DecidableEq α] {d m₀ : ℕ} (h : C.Localized)
    (ha : Stretch a (lengthR d)) (hb : Calibrated n d m₀ w (Choices.tiny a) (other a) ε)
    (he : ε ≤ 1/100) (hf : C.Budget a f) (hp : C.Ensemble f) (hv : C.Gives V) :
    ∃ z ∈ Theta.interval a, C.Testable a ε (levels d m₀) f z
      (fun g x y w => (C.sums a V g x y w : ℂ)) := by
  obtain ⟨z,u,e,hz,ht,hk⟩ := pick (h.stack ha hb he hf hp)
  exact ⟨z,hz.target,hz.test ha.big hk (hv.converge hz ha.big ht)⟩

end Circuit

end Seed
end Plaquette
