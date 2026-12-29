module

public import Plaquette.IntegerGauss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A one-sided passage to the thermodynamic limit for signed coefficients. Only one pair sector requires a quantitative positive lower bound. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Plaquette
namespace PairLimit
open Harmonic



variable {f : ℕ → Winding → ℝ} {A : Winding → ℝ} {M v : ℝ}

def Covers (f : ℕ → Winding → ℝ) (j : Winding) (v : ℝ) : Prop :=
  (∀ m, ∀ᶠ n in atTop, 0 ≤ f n (twice m)) ∧ ∀ᶠ n in atTop, v ≤ f n (twice j)

def cap (k : Winding) (v : ℝ) (f : ℕ → Winding → ℝ) (n : ℕ) (j : Winding) :=
  min (if j = twice k then v else 0) (f n j)

theorem cap_le (k : Winding) (v : ℝ) (f : ℕ → Winding → ℝ) (n : ℕ) (j : Winding) :
    cap k v f n j ≤ f n j := min_le_right _ _

theorem cap_price (k : Winding) (hv : 0 ≤ v) (f : ℕ → Winding → ℝ) (n : ℕ) (j : Winding) :
    ‖cap k v f n j‖ ≤ |f n j| := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (by split <;> linarith))
    (neg_abs_le _), (cap_le ..).trans (le_abs_self _)⟩

theorem cap_tends (ho : Vanishes f) {k : Winding} (hc : Covers f k v) (j : Winding) :
    Tendsto (fun n => cap k v f n j) atTop (𝓝 (if j = twice k then v else 0)) := by
  by_cases h : j = twice k
  · subst j
    simp only [cap,ite_true]
    exact tendsto_const_nhds.congr' (hc.2.mono fun _ hh => (min_eq_left hh).symm)
  simp only [cap,ite_eq_right h]
  by_cases he : j ∈ Set.range twice
  · obtain ⟨m,rfl⟩ := he
    exact tendsto_const_nhds.congr' ((hc.1 m).mono fun _ hh => (min_eq_left hh).symm)
  simpa using (tendsto_const_nhds (x:=(0:ℝ))).min (ho j he)

theorem retains {k : Winding} (ho : Vanishes f) (hA : Summable A)
    (hf : ∀ n j, |f n j| ≤ A j) (hv : 0 < v) (hc : Covers f k v) :
    ∀ᶠ n in atTop, v/2 < ∑' j, f n j := by
  have hp (n j) := (cap_price k hv.le f n j).trans (hf n j)
  have ht := tendsto_tsum_of_dominated_convergence hA
    (cap_tends ho hc) (Eventually.of_forall hp)
  rw [tsum_ite_eq] at ht
  refine (ht.eventually (lt_mem_nhds (show v/2 < v by linarith))).mono fun n hn => ?_
  exact lt_of_lt_of_le hn (Summable.tsum_le_tsum (cap_le k v f n)
    (Summable.of_norm_bounded hA (hp n))
    (Summable.of_norm_bounded hA fun j => by rw [Real.norm_eq_abs]; exact hf n j))

theorem retains_raw {k : Winding} (ho : Vanishes f) (h : Envelope f M)
    (hv : 0 < v) (hc : Covers f k v) : ∀ᶠ n in atTop, v/2 < ∑' j, f n j :=
  retains ho ((shell_sum (s:=2) (by norm_num)).mul_left M).summable h hv hc

theorem retains_mass {k : Winding} (ho : Vanishes f) (h : Envelope f M)
    (a : Bool) (hk : k a = 1) (hv : 0 < v) (hc : Covers f k v) :
    ∀ᶠ n in atTop, v/2 < ∑' j, square a j * f n j := by
  let g := fun n j => square a j * f n j
  have hg : Vanishes g := by
    intro j hj
    simpa [g] using (ho j hj).const_mul (square a j)
  have hu : Covers g k v := by
    refine ⟨fun j => (hc.1 j).mono fun n hh => mul_nonneg (sq_nonneg _) hh,?_⟩
    simpa [g,square_twice,hk] using hc.2
  refine retains hg ((shell_sum (s:=1) (by norm_num)).mul_left M).summable ?_ hv hu
  intro n j
  rw [← Real.norm_eq_abs]
  exact price_square a (h n j)

end PairLimit
end Plaquette
