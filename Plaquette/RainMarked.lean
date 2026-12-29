module

public import Plaquette.RainLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Off-diagonal electron sources and their holomorphic winding ratios. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Track
open Cellar Wire Square Beads Harmonic
variable {n r m q : ℕ} {a b : Bool} {x y : Site n} {i j : Fin (r+1)}

variable {e f : Bond n} {p t : Leg n r} {u v : Point n r}

variable (hr : 2 ≤ r) {w : Freq (Leg n r)} {z : Current n}

open Matrix Tensor Plaquette.Lattice Crown
set_option synthInstance.maxSize 4096
variable (hm : 2*q+1 < m+1) (P : Tuning) {g lam U d μ : ℝ} {i₀ j₀ : Copy m}

variable {δ R₀ σ ε X₀ a₀ : ℝ} {P : Tuning}
  (hP : Regular P (Label m) (ShiftSet q) δ R₀ σ)
  (F : Point n r → ℕ → Copy m)

open Filter Topology Coarse.Choices Seed.Coat Veil
variable {c : ℕ} {γ β : ℝ} {l : Local.Levels} {l₀ : ℝ}

open Flux
variable {B : Provision c r m q} (h : Window P B σ)

open Cellar.Wire.Vapor
namespace Rain
variable {s o d₀ K L M α δ₀ v₀ ε₀ : ℝ}

variable (Z : Zone P B σ δ₀ K M L) (hs : |s-P.γ| < δ₀)

open Test Coarse Coarse.Background
variable {u₀ : Winding} (htop : Stage n (Track.width P c)) (hu : Horizon.near n (twice u₀))

def marked (r : ℕ) (x y : Site n) (i j : Copy m) : InsertOp n r m :=
  block none (observable (corner r i) (corner r j) x y)

namespace Zone

include Z hs htop hu in
theorem pair (hxy : 13440000 ≤ Plaquette.R (x-y)) (i j : Copy m) :
    AnalyticPair P q σ s K (Sky.window n (Track.width P c) L) (marked r x y i j) (twice u₀) := by
  have hne : x ≠ y := by
    intro he;rw [he,sub_self,R_zero] at hxy;omega
  obtain ⟨f,_,hf⟩ := Crown.reserve (J:=Label m) (false,0) (enough_labels Z.valid.ok)
  obtain ⟨g,h₁,eg⟩ := Crown.reserve (J:=Label m) i (enough_labels Z.valid.ok)
  obtain ⟨u,h₂,eu⟩ := Crown.reserve (J:=Label m) j (enough_labels Z.valid.ok)
  let A : Point n r → ℕ → Copy m := fun _ => f
  let G : Point n r → ℕ → Copy m := fun v => if v.1=x then g else if v.1=y then u else f
  have hg (v : Point n r) : Fresh (G v) P.p := by
    dsimp [G];split_ifs <;> assumption
  have hx : G (joint r x) 0 = i := by simp [G,joint,h₁]
  have hy : G (joint r y) 0 = j := by simp [G,joint,h₂,hne.symm]
  obtain ⟨U,hA⟩ := Z.cost A hs (fun _ => hf)
  obtain ⟨V,hG⟩ := Z.cost G hs hg
  refine Z.translate hs htop hu (Or.inr hxy) hA hG ?_ ?_
    (Z.board hs).scale (Z.center_eq A hs hA) ?_
  · exact fun _ _ => (Primal.symmetric Z.valid.length B.population (physical n r m) _ f).coat_symm _
  · intro t _
    refine Cable.Agrees.coat_common (activity_agrees Z.valid.length (vary P σ (s+t)) _ _ _ ?_) _
    intro v hv
    simp [Coarse.Background.faultsOf,hne] at hv
    simp [A,G,hv.1,hv.2]
  intro t ht
  have h' := (Z.within hs (ht.trans Z.half.2.1)).1
  let Q := vary P σ (s+t)
  have hh : Odd.Draw (Track.width P c) (scaleD Q * common h'.length Q n m q)
      x y (Z.modelLine G s t) (pairWeight (hub Q r m q) none P.β (corner r i) (corner r j) x y) := by
    refine Cable.draws _ _ ?_
    intro z hz
    have hv := target_pair h'.length B.population h'.ok G hne hz
    rw [hx,hy] at hv
    exact hv
  exact hh.cut Z.valid.rate (hG.real ht)
    (fun _ he => Height.charged_net (source_pair (hub Q r m q) none P.β
      (Odd.grand n r m) _ _ _ _ he)) u₀

end Zone

end Rain


end Track
end Plaquette
