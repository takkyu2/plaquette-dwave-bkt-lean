module

public import Plaquette.MistStack
public import Plaquette.CoatLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Lifting a disk of physical currents through the real finite inverse. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Mist
open scoped Classical
open Test Filter Topology Polymer Harmonic Coarse Coarse.Sky Coarse.Choices Coarse.Background Seed
open Height hiding flat
variable {n j k d m : ℕ} {x y : Site n} {a s r b ε t L : ℝ} {w w₀ : Winding}
  {α : Type} {E A : Finset α} {H : Contact α} {X : α → Label n} {W : α → Word n}
  {e : α → ℕ} {c u : α → ℂ} {f g : ℝ → α → ℂ} {F G : ℂ → α → ℂ} {z : ℂ}

open Pool Circuit Coat
variable {p q : ℝ → Errors n} {P Q : ℂ → Coat.Part n → Current n → ℂ}
    {π₀ : Picture n} {N i : ℕ}

structure Line (r a : ℝ) (p : ℝ → Errors n) (P : ℂ → Coat.Part n → Current n → ℂ) : Prop where
  pos : 0 < r
  smooth : ∀ A b, DifferentiableOn ℂ (fun z => P z A b) (disk r)
  line : ∀ t : ℝ, |t| < r → ∀ A b, P t A b = (p t A b:ℂ)
  cost : ∀ z ∈ disk r, Coat.budget a (fun A b => ‖P z A b‖)
  data : ∀ t, |t| < r → Inputs (p t)

theorem Line.real (h : Line r a p P) (ht : |t| < r) : Coat.budget a (p t) := by
  have hh := h.cost t (by simpa [disk, Metric.mem_ball])
  unfold Coat.budget at hh ⊢
  simpa only [h.line _ ht,Complex.norm_real,Real.norm_eq_abs,abs_abs] using hh

def wrap (P : Coat.Part n → Current n → ℂ) (a : ℝ) (i : ℕ) (v : Tile n) :=
  P v.1 v.2.1 * ((∏ e ∈ v.1, inverse a i (v.2.2 e) : ℝ):ℂ)

theorem Line.path (h : Line r a p P) (ha : Big a) (N i : ℕ) :
    Path (kit n N (Theta.breadth i)) r a (fun v => store (p v) (inverse a i))
      (fun z => wrap (P z) a i) := by
  refine ⟨h.pos,fun u _ => (h.smooth _ _).mul (differentiableOn_const _),?_,?_⟩
  · intro t ht
    funext u
    rw [wrap,h.line _ ht,store,Complex.ofReal_mul]
  intro z hz
  have hh := (h.cost z hz).kit_bound ha N i
  unfold Circuit.Budget Circuit.tax at hh ⊢
  simpa only [wrap,store,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_norm,abs_abs]
    using hh

theorem reindexes {F : Errors n} (h : FixedBy F π₀) (N M i : ℕ) (a : ℝ) :
    (kit n N M).Reindexes (store F (inverse a i)) π₀ (change π₀) := by
  refine ⟨change_tiles π₀ _ _,?_,change_shell π₀,?_,?_⟩
  · intro r r'
    simp only [kit,graph,change_shell]
    exact π₀.band_preserve _ _ _
  · intro r hr
    obtain ⟨h₁,h₂,_⟩ := mem_tiles.mp hr
    change F (carry π₀ r.1) (rotate π₀ r.2.1) *
      ∏ e ∈ carry π₀ r.1, inverse a i (rotate π₀ r.2.2 e) = _
    rw [h _ h₁ _ (mem_box.mp h₂).1,carry,pass_prod,store]
    refine congrArg (_*·) (prod_congr rfl fun e _ => ?_)
    have hv : Theta.Small (Theta.breadth i) (inverse a i) := Theta.inverse_small ..
    cases he : direction π₀ e.2 <;> simp [rotate_at,he,Coarse.signed,hv.reflect]
  intro r _
  change realJ (rotate π₀ r.2.1 + rotate π₀ r.2.2) = _
  rw [← rotate_add,rotate_real];rfl

theorem path_even (hs : ∀ t, |t| < r → Symm (p t)) (N M i : ℕ) (a : ℝ) :
    Even (kit n N M) (fun v => store (p v) (inverse a i)) r :=
  ⟨fun o => ⟨_,fun t ht => reindexes ((hs t ht).1 o) _ _ _ _⟩,
    ⟨_,fun t ht => reindexes (hs t ht).2.1 _ _ _ _⟩,
    ⟨_,fun t ht => reindexes (hs t ht).2.2.1 _ _ _ _⟩,
    ⟨_,fun t ht => reindexes (hs t ht).2.2.2 _ _ _ _⟩⟩

end Mist
end Plaquette
