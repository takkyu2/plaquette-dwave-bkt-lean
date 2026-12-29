module

public import Plaquette.BriarBoard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! One radius and one initial precision suffice for every box and every terminal scale. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat
namespace Briar
open Harmonic Canopy Background Sprig
open Loam Scale

variable {n j k d i m : ℕ} {X Y : Label n} {o x y : Site n} {F G : Batch n}
    {s h b r ρ T U l₀ u₀ E V W C M B A C₀ t ε : ℝ} {v : State n}
    {q : ℝ → ℝ} {D H : Background n} {J : ℕ → ℕ} {p : ℕ → State n}
    {x₀ : ℝ} {P₀ : ℝ → Batch n}

variable {R L K : ℕ} {δ : ℝ} {x₀' y₀' : Bool → Site n} {w : Bool → Bool → Winding} {G₀ : Bool → Bool → Batch n}


variable {X₀ Y₀ : Bool → Site n}

def request (J : ℕ → ℕ) (ε : ℝ) (K R : ℕ) (δ : ℝ) :=
  ∀ i < K, ∃ l, scope J i l ≤ R ∧ ∀ y, 0 ≤ y → y ≤ δ → cost J i l y ≤ ε*(3/4:ℝ)^i

theorem orders (J : ℕ → ℕ) (he : 0 < ε) (K : ℕ) :
    ∃ R δ, 0 < δ ∧ δ ≤ 1 ∧ request J ε K R δ := by
  induction K with
  | zero => exact ⟨0,1,by norm_num,le_rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ K ih =>
    obtain ⟨R,δ,hd,hδ,ha⟩ := ih
    obtain ⟨l,b,hb,hu⟩ := control J K (show 0 < ε*(3/4:ℝ)^K by positivity)
    refine ⟨max R (scope J K l),min δ b,lt_min hd hb,(min_le_left ..).trans hδ,?_⟩
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hl
    · exact ⟨l,le_max_right ..,fun y hy h => hu y hy (h.trans (min_le_right ..))⟩
    obtain ⟨u,h₁,h₂⟩ := ha i hl
    exact ⟨u,h₁.trans (le_max_left ..),fun y hy h => h₂ y hy (h.trans (min_le_left ..))⟩

structure Demand (J : ℕ → ℕ) (t ε δ : ℝ) (R K : ℕ) : Prop where
  cut : Sprig.Cut t ε K
  pos : 0 < δ
  bound : δ ≤ 1
  tests : request (times J) ε K R δ

theorem prepare (J : ℕ → ℕ) (ht : 0 < t) : ∃ ε δ R K, Demand J t ε δ R K := by
  obtain ⟨ε,K,hc⟩ := enough_scales ht
  obtain ⟨R,δ,h₁,h₂,h₃⟩ := orders (times J) hc.pos K
  exact ⟨ε,δ,R,K,hc,h₁,h₂,h₃⟩

theorem Demand.apply (hc : Demand J t ε δ R K) (he : E ≤ ε) (hh : 0 ≤ h)
    (u : Program q h B r A M b ρ T U J P₀ l₀ u₀ m)
    (a₀ : Selected q h r T U J P₀ l₀ u₀ m x₀)
    (d₀ : ∀ a c, Pairing (board X₀ Y₀ w a c) (q x₀) h B r M b T U W V C₀ C J m
      (P₀ x₀) (G₀ a c))
    (hu : ends n (J m) m U E) (hv : ends n (J m) m V E)
    (ht : C₀ ≤ 1) (hl : C ≤ 1/2)
    (gs : Square (q x₀) h δ X₀ Y₀ w G₀ R) (hp : distant R X₀ Y₀) :
    ‖Canopy.cycle (fun a b => read 0 (G₀ a b) / read 0 (P₀ x₀))‖ ≤ t := by
  have g (a c : Bool) := evolve_of u a₀ (d₀ a c) ht hl
  refine Sprig.finite hc.cut he u a₀ d₀ hu hv g ?_
  intro i hi hm
  obtain ⟨l,h₁,h₂⟩ := hc.tests i hi
  exact (one_cross gs hp g rfl hh hc.pos.le hm h₁).trans (h₂ _ hc.pos.le le_rfl)

end Briar
end Coarse
end Plaquette
