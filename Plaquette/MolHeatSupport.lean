module

public import Plaquette.MolHeatFloor
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A Schur bound, locality and the exact occupation change survive linear combinations and transpose. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Matrix Tensor NormedSpace
namespace Seam
open Plaquette.Odd Net
open scoped symmDiff Matrix.Norms.Operator

open Mol.Track
open Molecule (Atom Inside)
set_option synthInstance.maxSize 4096
variable {n r m : ℕ} {l : Levels} {U d g μ β τ b γ : ℝ}

open Plaquette.Track Plaquette.Mol.Cellar Plaquette.Mol.Cellar.Wire
open Molecule (viaF M)
variable {P : Tuning} {c : ℝ} {x y : Site n}


structure Incident (e : Bond n) (A : Sq (Labels n r m)) (s : ℝ) : Prop where
  cost : Bound A s
  far : ∀ (x : Site n), e ∉ starAt x → ∀ (z : Face r m) (B : Op Orb),
    Commute A ((localRep x z).atSite B)
  step : ∀ i j, A i j ≠ 0 → Odd.Moves pbit e i j

namespace Incident
variable {e : Bond n} {A B : Sq (Labels n r m)} {p q : ℝ}

theorem add (h : Incident e A p) (k : Incident e B q) : Incident e (A+B) (p+q) := by
  refine ⟨h.cost.add k.cost,fun x hx z D => (h.far x hx z D).add_left (k.far x hx z D),?_⟩
  intro i j hij
  by_cases hi : A i j = 0
  · exact k.step i j (by simpa [hi] using hij)
  exact h.step i j hi

theorem tr (h : Incident e A p) : Incident e Aᵀ p :=
  ⟨h.cost.transpose,fun x hx z D => flip_pass (h.far x hx z) D,
    fun i j h' => same_steps (h.step j i h')⟩

theorem mono (h : Incident e A p) (h' : p ≤ q) : Incident e A q :=
  ⟨h.cost.mono h',h.far,h.step⟩

theorem scale (h : Incident e A p) (t : ℝ) : Incident e (t • A) (|t| * p) :=
  ⟨h.cost.smul t,fun x hx z D => (h.far x hx z D).smul_left t,
    fun i j he => h.step i j (right_ne_zero_of_mul he)⟩

theorem evenPart (h : Incident e A p) : Incident e (symmPart A) p :=
  ((h.scale (1/2)).add (h.tr.scale (1/2))).mono (by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith)

theorem flip (h : Incident e A p) :
    (1 - oddAt pbit e.1) * A * (1 - oddAt pbit e.1) = 0 := by
  rw [sub_mul,one_mul,mul_sub,mul_one,oddAt,event]
  ext i j
  simp only [Matrix.sub_apply,mul_diagonal,diagonal_mul,Matrix.zero_apply]
  by_cases he : A i j = 0
  · simp [he]
  rw [h.step i j he e.1,ite_eq_left (star_iff.mpr (.inl rfl))]
  cases pbit j e.1 <;> simp [test]

end Incident

theorem transmit (hr : 2 ≤ r) (P : Tuning) (m : ℕ) (c : ℝ) (e : Bond n) (u : ℂ) :
    let G := hub P r m c
    Incident e (dbl (u • liftR (block none (transfer G e)))) (2*‖u‖*(2*budget G)) := by
  intro G
  refine ⟨?_,?_,?_⟩
  · have he := transfer_bound G e
    exact (((Amplify.grand _).bound he).dbl_norm
      (mul_nonneg (by norm_num) (budget_nonneg _)) u).mono (le_of_eq (by ring))
  · intro x hx z B
    have hn := mt star_iff.mpr hx
    have hf : Commute (transfer G e) ((sitePlate (x,z.1) z.2).atSite B) := by
      rw [← last_hop]
      exact part_pass P hr c (p:=(e,Fin.last r)) (x:=x) (fun hh => hn (.inl hh))
        (by rw [finish_last]; exact fun hh => hn (.inr hh)) z B
    rw [canon_local,← multiply_left]
    apply Commute.mul_left
    · rw [doubled_op]; exact central_mul _ _
    rw [← doubled_op]
    exact hf.map _
  intro i j hij
  refine transfer_moves G e i j ?_
  intro hh
  apply hij
  simp [dbl,block,hh]

end Seam
end Mol
end Plaquette
