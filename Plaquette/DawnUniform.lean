module

public import Plaquette.IrisLeader
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Convergence uniform over all copies and their average, with the same two-sided constants. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

open SpinWave
variable {P I E : Type} [Fintype P] [DecidableEq P] [Fintype I] [Fintype E] {m : ℕ}
  {G : Cell P I E} {v : Copy m → Fin 4 → P} {k : ℕ → Option ℕ} {β c K α p M : ℝ}
  {W : Kernel (Option (Copy m × Copy m))} {b : Copy m → ℝ}

theorem isotropic (h : SpinWave.Local (values G v (fun _ => none) β) id W)
    (hs : Iris.EqualDiagonal G v β) (hK : 0 < K)
    (hd : Decay W K) (hp : Alder.PositiveFactors K (entries W)) : Isotropic W K := by
  obtain ⟨A,hA,he⟩ := common_leader h hs hp
  refine ⟨A,hA,?_,?_⟩
  · have hu := he none _ _ Alder.along_axis
    exact isClosed_Icc.mem_of_tendsto hu (Alder.along_axis.apart.mono fun n hn =>
      Alder.compact_value hK hn (hd.1 _ _ hn none))
  intro x y hx
  have hf : Alder.far x y := hx
  have hy (a) : Tendsto (fun n => euclid (x n) (y n) ^ SpinWave.eta K * W a (x n) (y n))
      atTop (𝓝 A) := by
    refine (he a x y hf).congr' ?_
    filter_upwards [hf.apart] with n hn
    rw [Alder.scaled,Alder.scale_eq hn]
    rfl
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  refine eventually_all.mpr fun a => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hy a) ε hε] with n hn
  exact (dist_comm ..).trans_lt hn

end Result
end Plaquette
