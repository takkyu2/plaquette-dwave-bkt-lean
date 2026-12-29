module

public import Plaquette.Crystal64
public import Plaquette.ElectronPair
public import Plaquette.WalkPrice
public import Plaquette.Resonance
public import Plaquette.Moment

/-! Real and twisted square crystals in two and three dimensions, with the density operator on all independent orbital pairs. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
open Matrix Filter Topology

namespace Result
open Crystal
variable {n d : ℕ}
def expect {ι : Type} [Fintype ι] [DecidableEq ι] (H : Op ι) (β : ℝ) (A : Op ι) :=
  let W := NormedSpace.exp ((-β) • H)
  (W * A).trace / W.trace

def Extensive {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    (H : Op ι) (β : ℝ) (B : J → Op ι) (s : ℝ) :=
  ∃ (e : ℝ) (v : J → ℝ), s ≤ e ∧ v ⬝ᵥ v = 1 ∧
    (Matrix.of fun i j => expect H β (B i * (B j)ᵀ)) *ᵥ v = e • v

def squareH (n d : ℕ) (δ g : ℝ) := plain (squares 64 δ g) g n d
def squareCorr (δ g β : ℝ) (x y : Grid n d) :=
  expect (squareH n d δ g) β (totalPair 64 x * (totalPair 64 y)ᵀ)
def AtRoot (δ : ℝ) := 0.6173374 ≤ δ ∧ δ ≤ 0.6173375 ∧ Local.cubic δ = 0

def Cubic :=
  (∃! δ, AtRoot δ) ∧ ∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) →
    ∀ β : ℝ, 0 < β → 1/200 ≤ β*g^2 →
    (∀ d : ℕ, 128 ≤ d → Even d →
      (∀ x y : Grid 3 d, x ≠ y → 0.00507 ≤ squareCorr δ g β x y) ∧
      Extensive (squareH 3 d δ g) β (makePair (n:=3) (d:=d)) (512*(volume 3 d-1)*0.00507)) ∧
    (∀ m : ℕ, 200000000 ≤ 2*(2*m+1) → β*g^2 ≤ 0.001 * volume 3 (2*m) →
      ∀ a b, 10^(-8:ℤ)*g^2 < stiffness3 m δ g β a b) ∧
    ∀ (a : Fin 3) (b : (m : ℕ) → Crystal.Cycle (2*m)),
      ((10^(-8:ℤ)*g^2 : ℝ) : EReal) ≤
        liminf (fun m => (stiffness3 m δ g β a (b m) : EReal)) atTop

def Planar :=
  ∀ δ, AtRoot δ → ∀ g : ℝ, 0 < g → g ≤ 10^(-18:ℤ) →
    (∀ d : ℕ, 0 < d → Even d → ∀ β : ℝ,
      (∀ (x y : Grid 2 d), x ≠ y → ∀ k : ℕ, (d+1 ≤ k ∨ Sheet.Route x k y) →
        1+Real.log ((k:ℝ)+1) ≤ β*g^2 → 0.01105 ≤ squareCorr δ g β x y) ∧
      (1+Real.log (((d+1:ℕ):ℝ)+1) ≤ β*g^2 →
        Extensive (squareH 2 d δ g) β (makePair (n:=2) (d:=d)) (512*(volume 2 d-1)*0.01105))) ∧
    (∀ x y : (m : ℕ) → Grid 2 (2*m), (∀ᶠ m in atTop, x m ≠ y m) →
      0.011 < liminf (fun m => liminf (fun β => squareCorr δ g β (x m) (y m)) atTop) atTop) ∧
    ∀ (m : ℕ) (β : ℝ), 10000 ≤ 2*(2*m+1) → 0 < β →
      10^6 ≤ β*g^2 → 1+Real.log (2*(m:ℝ)+2) ≤ β*g^2 → β*g^2 ≤ volume 2 (2*m) →
      ∀ a b, 10^(-8:ℤ)*g^2 < stiffness2 m δ g β a b

def FiniteCrystal :=
  (∀ n d : ℕ, 0 < n → n ≤ 3 → 0 < d → ∀ g β : ℝ, ∀ δ, AtRoot δ →
    expect (squareH n d δ g) β (∑ i : Electron n d, number i) = 4*64*volume n d) ∧
  ∀ n d : ℕ, Even d → ∀ δ g β : ℝ, 0 < g → 0 < β → ∀ a : Fin n, ∀ b : Crystal.Cycle d,
    Mirror.StrictResponse β (Crystal.Z (squares 64 δ g) g β a b)
end Result

end Plaquette
