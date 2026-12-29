module

public import Plaquette.StemRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Exact covariance of the even current shifts under a signed symmetry of the torus. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Stem
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D L i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {F H : Errors n} {A B S T : Part n} {u v j : Current n}

variable {p q : Mark n} {P Q : Group n}

open Seed.Pool
variable {π : Coarse.Picture n} (T₀ : Track.Primal π)

theorem spin_active (D : ℕ) (A : Part n) :
    available D (carry π A) = (available D A).map (spin T₀) := by
  refine change_active (fun e he => ?_) (fun p => ?_)
  · obtain ⟨q,rfl⟩ := (onBond π).surjective e
    exact mem_map.mpr ⟨q,mem_univ _,rfl⟩
  rw [active,active,contained,contained]
  exact forall_congr' fun i => forall_congr' fun _ => by
    change ray (spin T₀ p) i ∈ carry π A ↔ _
    rw [spin_ray T₀]
    exact pass_mem ..

theorem rotate_sum {α : Type} (π : Coarse.Picture n) (X : Finset α) (f : α → Current n) :
    rotate π (∑ i ∈ X, f i) = ∑ i ∈ X, rotate π (f i) := by
  induction X using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    funext e
    obtain ⟨q,rfl⟩ := (onBond π).surjective e
    simp [rotate_at,Coarse.signed]
  | @insert i X hi ih => rw [sum_insert hi,sum_insert hi,rotate_add,ih]

theorem spin_jump (D : ℕ) (p : Mark n) : jump D (spin T₀ p) = rotate π (jump D p) := by
  rw [jump,jump,rotate_sum]
  refine sum_congr rfl fun i _ => ?_
  funext e
  obtain ⟨q,rfl⟩ := (onBond π).surjective e
  rw [spin_ray,rotate_at]
  by_cases h : q = ray p i
  · subst q
    rw [Pi.single_eq_same,Pi.single_eq_same,ray_dir]
    change charge (direction π p.1.2 ^^ p.2.2) = _
    cases direction π p.1.2 <;> cases p.2.2 <;> simp [charge,Coarse.signed]
  rw [Pi.single_eq_of_ne ((onBond π).injective.ne h),Pi.single_eq_of_ne h]
  simp [Coarse.signed]

theorem spin_shift (D : ℕ) (P : Group n) :
    shift D (P.map (spin T₀)) = rotate π (shift D P) := by
  rw [shift,shift,sum_map,rotate_sum]
  exact sum_congr rfl fun p _ => spin_jump T₀ D p

include T₀ in
theorem spin_paths (D : ℕ) (t : ℝ)
    (h : ∀ w, On A w → F (carry π A) (rotate π w) = F A w) (hu : On A u) :
    addPaths D F t (carry π A) (rotate π u) = addPaths D F t A u := by
  refine reindex (spin T₀) (spin_active T₀ ..) ?_
  intro P hp
  rw [spin_shift,← rotate_add,h _ (move_on hu hp)]

include T₀ in
theorem passes (D : ℕ) (t : ℝ) (hf : Cable.Rigid F π) :
    Cable.Rigid (addPaths D F t) π :=
  fun A _ hu => spin_paths T₀ D t (hf A) hu

theorem symmetric (D : ℕ) (t : ℝ) (hf : Cable.Symmetric F) :
    Cable.Symmetric (addPaths D F t) :=
  ⟨fun x => passes (Track.transport x) D t (hf.1 x),
    passes (Track.diagonal n) D t hf.2.1,passes (Track.reflected n) D t hf.2.2.1,
    passes (Track.backward n) D t hf.2.2.2⟩

end Stem
end Plaquette
