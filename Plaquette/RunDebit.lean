module

public import Plaquette.DebitStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Telescope discrepancies in the source and winding number along the same reference trajectory. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Coarse
open scoped Classical
open Polymer Test
open Height hiding flat

variable {n j k d : ℕ} {X Y : Label n} {o x y : Site n} {P Q : Packet n}
    {F : Batch n} {i l : Bool} {t : ℝ}

open Scale
variable {s h b r ρ T U l₀ u₀ : ℝ} {v : State n} {a i₀ m : ℕ}
    {q : ℝ → ℝ} {S : Set ℝ}
variable {E V W C δ : ℝ} {D : Background n} {G : Batch n} {J : ℕ → ℕ}
    {p : ℝ → State n} {x₀ : ℝ}

variable (hd : 1 ≤ D.radius) (u : Debit D (q x₀) h b r (U+multiplierCost*T) V (V/2) C)
    (z : ∀ i < m, Setup n (q x₀) h (J i) (J (i+1)) b r ρ)
    (hl : ∀ i < m, D.CanLift (q x₀) h (J i))
    (hv : ∀ i ≤ m, InBand q h r T U J p i x₀)
    (g : Sized (q x₀) (h/2) (J 0) r G V)
    (ha : D.Matches (q x₀) (J 0) ((p x₀).raw (J 0)) G)

include hd u z hl hv g ha
theorem debit_run : ∃ (P₀ : Batch n) (l : ℂ), ‖l‖ ≤ 2*C-2*width C m ∧
    read (J 0) G = Complex.exp l * (∏ i ∈ range m, rate J p x₀ i) * read (J m) P₀ ∧
    Sized (q x₀) (h/2) (J m) r P₀ (width V m) ∧
    D.Matches (q x₀) (J m) ((run J p m x₀).raw (J m)) P₀ := by
  induction m with
  | zero => exact ⟨G,0,by simp [width],by simp,by simpa [width] using g,ha⟩
  | succ m ih =>
    obtain ⟨P₁,w,hw,he,hv₁,ha₁⟩ := ih (fun i hi => z i (by omega))
      (fun i hi => hl i (by omega)) (fun i hi => hv i (by omega))
    have c := z m (by omega)
    have live := hv m (by omega)
    obtain ⟨P₂,y,hy,hf,hv₂,ha₂⟩ := (debit_band u c m).step c hd (hl m (by omega)) live.1
      (fee_in_band live.2 U) hv₁ ha₁
    refine ⟨P₂,w+y,?_,?_,hv₂,ha₂⟩
    · rw [width_succ]
      exact (norm_add_le ..).trans (by linarith)
    rw [he,hf,Complex.exp_add,prod_range_succ]
    unfold rate
    ring

theorem debit_end (hm : 0 < m) (he : (side n:ℝ)^2*width V m ≤ lengthR (J m)^2*E)
    (hE : E ≤ 1) : ∃ l w : ℂ, ‖l‖ ≤ 2*C ∧ ‖w-1‖ ≤ 2*E ∧
    read (J 0) G = Complex.exp l * (∏ i ∈ range m, rate J p x₀ i) * w := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have c := z j (Nat.lt_succ_self _)
  obtain ⟨P₀,l,hl',hh,hb,_⟩ := debit_run hd u z hl hv g ha
  have hc : 0 ≤ C := (mul_nonneg (mul_nonneg (by norm_num) D.lossZone_pos)
    (add_nonneg u.epos u.vpos)).trans u.log
  exact ⟨l,_,hl'.trans (sub_le_self _ (by unfold width; positivity)),
    hb.final (by linarith [c.pos]) c.one c.wide.fits he hE,hh⟩

end Coarse
end Plaquette
