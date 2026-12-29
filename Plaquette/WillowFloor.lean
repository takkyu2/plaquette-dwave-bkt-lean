module

public import Plaquette.WillowCrystal
public import Plaquette.SquareCold

/-! Take the equilibrium curvature limit separately in each box. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Willow
open Filter Topology Crystal Tensor
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

variable {κ : Type} [Fintype κ] [DecidableEq κ] {H : ℝ → CM κ}
  {g r c : ℝ} {d : ℕ}

def Floor (H : ℝ → CM κ) (g r c : ℝ) :=
  (∀ β : ℝ, 0 < β → r ≤ β*g^2 → c ≤ deriv (deriv (fun t => Birch.price (H t) β)) 0) ∧
  ∃ E : ℝ → ℝ, (∀ t, IsLeast (spectrum ℝ (H t)) (E t)) ∧ AnalyticAt ℝ E 0 ∧
    HasDerivAt E 0 0 ∧ HasDerivAt (deriv E) (deriv (deriv E) 0) 0 ∧ c ≤ deriv (deriv E) 0 ∧
    Tendsto (fun β => deriv (deriv (fun t => Birch.price (H t) β)) 0) atTop (𝓝 (deriv (deriv E) 0))

theorem floor_of_cold (h : Birch.Curved H) (hg : 0 < g)
    (hp : ∀ β : ℝ, 0 < β → r ≤ β*g^2 → c ≤ deriv (deriv (fun t => Birch.price (H t) β)) 0) :
    Floor H g r c := by
  obtain ⟨E,hE,ha,hd,h₂,_,ht,_⟩ := h
  refine ⟨hp,E,fun t => (hE t).1,ha,hd,h₂,ge_of_tendsto ht ?_,ht⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (r/g^2)] with β hb hr
  exact hp β hb ((div_le_iff₀ (pow_pos hg 2)).mp hr)

open Local Surface.SquareBlock
theorem square_floor (hd : 10^25 ≤ d) (he : Even d) (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) :
    (∀ a : Fin 2, ∀ b : Cycle d, Floor (Crystal.H (squares 64 tuned g) g a b) g
      (Sheet.effort (d+1)) (1/10^44*g^2)) ∧
    ∀ a : Fin 3, ∀ b : Cycle d, Floor (Crystal.H (squares 64 tuned g) g a b) g
      (1/200) (1/10^44*g^2*Flow.length d) := by
  constructor
  · intro a b
    apply floor_of_cold (square_curved (M:=64) a b he tuned hg) hg
    intro β hb hc
    exact plane_bound hd he hg hi hb hc a b
  intro a b
  exact floor_of_cold (square_curved (M:=64) a b he tuned hg) hg fun _ hb hc =>
    space_bound hd he hg hi hb hc a b
end Willow
end Plaquette
