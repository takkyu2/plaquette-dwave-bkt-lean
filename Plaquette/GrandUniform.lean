module

public import Plaquette.GrandSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An exact shell can be filled periodically and the bounds are uniform over every location and every plate. -/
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

def alongX (D n : ℕ) : Site n := (D,0)

theorem fill (D n : ℕ) (hn : 2*D ≤ n) : R (alongX D n - 0) = D := by
  have ht : D < side n := by unfold side;omega
  simp only [alongX,sub_zero,R,rad,ZMod.val_natCast,Nat.mod_eq_of_lt ht,ZMod.val_zero]
  unfold side
  omega

def onShell (c r m q : ℕ) (P : Tuning) (D : ℕ) (x y : Site n) (i j : Copy m) :=
  pref P c r m q * (1+(D:ℝ))^(-Seed.Coat.exponent (width P c)) <
    corr (hub P r m q) none P.β (corner r i) (corner r j) x y ∧
  |corr (hub P r m q) none P.β (corner r i) (corner r j) x y| ≤
    (1+(D:ℝ))^(-eta (hub P r m q) P.β)

def force (c r m q : ℕ) (P : Tuning) (n : ℕ) :=
  ∀ k, floorS P c r m q < P.β * stiffness (hub P r m q) n none P.β k

theorem Window.shell {B : Provision c r m q} (h : Window P B σ) (D : ℕ) (hD : 13440000 ≤ D) :
    ∀ᶠ n in atTop, force c r m q P n ∧ ∀ (x y : Site n) (i j : Copy m),
      R (x-y) = D → onShell c r m q P D x y i j := by
  classical
  have select (n : ℕ) : ∃ (x y : Site n) (i j : Copy m),
      (2*D ≤ n → R (x-y) = D) ∧
      (onShell c r m q P D x y i j → ∀ (u v : Site n) (b a : Copy m),
        R (u-v) = D → onShell c r m q P D u v b a) := by
    by_cases k : ∀ (u v : Site n) (b a : Copy m), R (u-v) = D → onShell c r m q P D u v b a
    · exact ⟨alongX D n,0,(false,0),(false,0),fill D n,fun _ => k⟩
    push Not at k
    obtain ⟨u,v,b,a,he,hf⟩ := k
    exact ⟨u,v,b,a,fun _ => he,fun h => (hf h).elim⟩
  choose X Y i j hh using select
  have hs := h.sample (D:=D) X Y i j (by
    filter_upwards [eventually_ge_atTop (2*D)] with n hn
    rw [(hh n).1 hn]
    exact ⟨hD,le_rfl⟩)
  filter_upwards [hs,eventually_ge_atTop (2*D)] with n hn he
  rw [Height.reverse_dist,(hh n).1 he] at hn
  exact ⟨hn.2.2,(hh n).2 ⟨hn.1,hn.2.1⟩⟩

end Track
end Plaquette
