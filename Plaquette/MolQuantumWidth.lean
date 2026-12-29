module

public import Plaquette.MolNotatedSplit
public import Plaquette.CrownLimit
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finite choices before volume, temperature and electronic couplings. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Mol
open scoped Plaquette.Seven
open Plaquette.Cellar
open Plaquette.Cellar.Wire

namespace Cellar.Wire
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology Plaquette.Mol.Cellar.Duo Beads
open scoped Matrix.Norms.L2Operator
variable {V E O J κ : Type} [DecidableEq V] [DecidableEq E] [DecidableEq O] [DecidableEq J]
  [Fintype J] [Fintype κ] [DecidableEq κ]
  {l : Levels} {d U γ β g r a b lam R : ℝ} {M : V → Tag J → Rep κ} {h : Family M}
  {A T : Finset V} {D I : Finset E} {v u : V} {e f : E} {z : E → ℂ} {w : V → ℂ}

variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ]
open Matrix

variable {L : Seating V J ρ} {X W : V → Sq (Room J)} {Y Z : CM (Fock ρ)}

variable [Fintype O] {G : RouteMap V E} {S : Shifts J O} {P : Tuning} {δ σ : ℝ}
  {f₀ : ℕ → Tag J} {F : V → ℕ → Tag J} {s : V → Seen (Tag J)}
  {C : Batch E (Fock ρ)} {t θ : ℝ} {Q : Sq (Fock ρ × Bool)}

variable {ε X₀ : ℝ} {p : ℕ}

theorem wide_ge (J O : Type) [Fintype J] [DecidableEq J] [Fintype O] (p : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : 1 ≤ widePrice J O p x :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (oneCharge_ge ..))
    (Real.one_le_exp (by positivity))

theorem shrink_cut {x y ε c L₀ : ℝ}
    (h : Beads.Cutoff ε c y L₀ R) (hx : ε/16 ≤ x) (hu : x ≤ y) :
    Beads.Cutoff ε c x L₀ R := by
  obtain ⟨k,hk,hl,hr⟩ := h.works
  have he := h.pos
  have ht : 0 < x := by linarith
  exact ⟨he,h.base,hx,h.cost,h.radius,k,hk,hl,hr.trans
    (pow_le_pow_left₀ (by have := ht.trans_le hu; positivity)
      (div_le_div_of_nonneg_left (by positivity) ht hu) _)⟩

structure Prepared (J O : Type) [Fintype J] [DecidableEq J] [Fintype O]
    (ε X₀ : ℝ) (p : ℕ) (δ R : ℝ) : Prop where
  length : 1 ≤ p
  many : Rates (Tag J) p δ (boxFee^256)
  accurate : Accurate J p δ
  exactCost : 2*δ = need ε (journey X₀ p)
  disk : 1 < R
  cut : ∀ x, 0 ≤ x → x ≤ X₀ →
    Beads.Cutoff ε (journey X₀ p) (widePrice J O p x) (markBase J O p) R

theorem prepare (he : 0 < ε) (he' : ε ≤ 1) (hX : 0 ≤ X₀) :
    ∃ p : ℕ, ∃ δ m : ℝ, ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J],
      m ≤ pop J → ∀ (O : Type) [Fintype O], ∃ R, Prepared J O ε X₀ p δ R := by
  obtain ⟨p,hp,δ,hd,hdp,hdu,ht⟩ := choose_length boxFee_ok (pulseFee X₀) 9 he
  obtain ⟨m,hm⟩ := Twins.adequate_after (p+p) (show 0 < δ/12^p by positivity)
  refine ⟨p,δ,max 5 (max m (p/δ)),?_⟩
  intro J _ _ _ hh O _
  obtain ⟨hj,hu⟩ := max_le_iff.mp hh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hu
  rw [div_le_iff₀ hdp] at h₂
  have hv := wide_ge J O p hX
  have hb := markBase_pos J O p
  obtain ⟨R,hR⟩ := Beads.radius he (journey_pos X₀ p)
    (show ε/16 ≤ widePrice J O p X₀ by linarith) hb.le
  refine ⟨R,hp,⟨hdp,hdu,one_le_pow₀ boxFee_ok.le,ht,?_⟩,⟨hj,hm J h₁⟩,hd,hR.radius,?_⟩
  · simpa [Tag,Fintype.card_prod,pop,mul_assoc] using mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2)
  intro x hx hy
  apply shrink_cut hR (by linarith [wide_ge J O p hx])
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le)) (sq_nonneg _)

def shrinkG (J O : Type) [Fintype J] [Fintype O] (δ R : ℝ) :=
  min (Intra.cutoff J δ) (radius J O R)

omit [DecidableEq O] in
theorem Prepared.shrink_pos (h : Prepared J O ε X₀ p δ R) :
    0 < shrinkG J O δ R :=
  lt_min (Intra.cutoff_pos J h.many.pos) (radius_pos J O R)

omit [DecidableEq O] in
theorem Prepared.regular (h : Prepared J O ε P.cap P.p δ R)
    (hl : Matches P.l P.U P.d) (hs : Twins.Range P.jxy P.jz σ P.r P.γ)
    (hlam : |P.lam| ≤ 2) (hcost : Fintype.card O * P.lam^2 ≤ P.cap) (hg : 0 ≤ P.g) (hg' : P.g ≤ shrinkG J O δ R)
    (hβ : 0 ≤ P.β) (hb : 1 ≤ P.b) (hu : P.b ≤ 2) : Regular P J O δ R σ :=
  ⟨hl,hs,hlam,hcost,hg,hβ,hb,hu,(le_min_iff.mp hg').1,(le_min_iff.mp hg').2,
    h.disk.le,h.length,h.many,h.accurate⟩
end Cellar.Wire
end Mol
end Plaquette
