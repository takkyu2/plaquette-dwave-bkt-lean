module

public import Plaquette.WaveSpec
public import Plaquette.Square
public import Plaquette.LaceAngle

/-! The isotropic asymptotic, including individual labels and their physical average. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace SpinWave
open Filter Topology

def euclid (x y : Point) :=
  Real.sqrt (((x.1:ℝ)-y.1)^2 + ((x.2:ℝ)-y.2)^2)
def Isotropic {m : ℕ} (W : Kernel (Option (Copy m × Copy m))) (K : ℝ) :=
  ∃ A : ℝ, 0 < A ∧ (1/512*((1:ℝ)/2)^eta K ≤ A ∧ A ≤ 1/3*(2:ℝ)^eta K) ∧
    ∀ x y : ℕ → Point, Tendsto (fun n => radius (x n) (y n)) atTop atTop →
      TendstoUniformly (fun n a => (euclid (x n) (y n))^eta K * W a (x n) (y n))
        (fun _ => A) atTop

end SpinWave
end Plaquette
