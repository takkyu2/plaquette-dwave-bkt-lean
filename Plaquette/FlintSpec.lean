module

public import Plaquette.PlaneStatements

/-! A connected bipartite example with exactly three quarters of an electron per site. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Result
open Filter Topology
set_option synthInstance.maxSize 4096

section
variable {P I E : Type}
def endpoints (G : Cell P I E) (n : ℕ) : Site n × (I ⊕ Bool × E) → Link (Site n × P)
  | (x,.inl i) => let l := G.inner i; ((x,l.1),(x,l.2.1),l.2.2)
  | (x,.inr (a,e)) => let l := G.outer a e; ((x,l.1),(x+step a,l.2.1),l.2.2)
def Graph (G : Cell P I E) (n : ℕ) (t : ℝ) :=
  let L := endpoints G n
  ∃ f : Site n × P → Bool,
    (∀ e, (L e).2.2 ≠ 0 → f (L e).1 ≠ f (L e).2.1 ∧ ((L e).2.2 = 1 ∨ (L e).2.2 = t)) ∧
    (∀ e d, (L e).2.2 ≠ 0 → (L d).2.2 ≠ 0 →
      ((L e).1 = (L d).1 ∧ (L e).2.1 = (L d).2.1) ∨
      ((L e).1 = (L d).2.1 ∧ (L e).2.1 = (L d).1) → e = d) ∧
    ∀ x y, Relation.ReflTransGen (fun u v => ∃ e, (L e).2.2 ≠ 0 ∧
      ((L e).1 = u ∧ (L e).2.1 = v ∨ (L e).1 = v ∧ (L e).2.1 = u)) x y
end
def Bipartite :=
  ∀ᶠ c : ℕ in atTop, ∀ᶠ a : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    let r := 4*a+3
    let q := (a+1)*c
    let j := fun n : ℕ => (3*(2*(m+1))*(2*r+1)*side n^2 : ℕ)
    0 < c ∧ 2*q+1 < m+1 ∧ ∃ g₀ b : ℝ, 0 < g₀ ∧ 0 < b ∧ b < 1 ∧
    ∀ U g : ℝ, 3/2 ≤ U → U ≤ 3 → 0 < g → g ≤ g₀ →
      let G := Square.model r m q U 0 g 1 0
      (0 < Square.weak m g ∧ Square.weak m g < 1) ∧
      (∀ n, Graph G n (Square.weak m g) ∧ loading r m j n = 3/4) ∧
      Phases G (Square.corner r) (fun n => some (j n)) g c (1/300) b

end Result
end Plaquette
