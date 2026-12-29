module

public import Plaquette.MolLineTags
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Physical zero and two-point charges, with their exact normalization. -/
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

variable {B K W₀ : Finset E}
variable (P : Tuning) (G : RouteMap V E) (S : Shifts J O) (L : Seating V J ρ)

open Harmonic
variable [Fintype E] {j : Freq E} {k : ℤ}

variable (F : V → ℕ → Tag J)
def reduced (P : Tuning) (G : RouteMap V E)
    (J O ρ : Type) [DecidableEq J] [Fintype J] [Fintype O] [Fintype ρ] (D : Finset E) :=
  P.normalize J ^ (G.support D).card * pathNorm (Fock ρ) (P.linkX O) D.card

omit [DecidableEq E] [Fintype E] in
theorem reduced_pos (J O ρ : Type) [DecidableEq J] [Fintype J] [Fintype O] [Fintype ρ]
    (hx : 0 ≤ P.linkX O) (D : Finset E) : 0 < reduced P G J O ρ D := by
  have := Circle.center_pos hx
  have := P.normalize_pos J
  unfold reduced pathNorm
  positivity

omit [DecidableEq O] in
theorem extract_charges (K : V → ℤ) (hk : ∀ v, K v ∈ strings P.p)
    (h : ∀ v, balance G j v = 2*(K v:ℝ)) (D : Finset E) :
    extract P G S L F D j = reduced P G J O ρ D *
      ticket P G S L D j (pack (G.support D) fun v => chosen P L F v (K v)) := by
  have he := fix_all (ticket P G S L D j) (A:=G.support D)
    (together_fixed P L F) (chosen_fixed P L F K)
    (fun v _ => take_one P G S L F (hk v) (h v))
  change ticket P G S L D j (sourceBlock P L F (G.support D)) * _ = _
  rw [source_real,map_smul,he,reduced,smul_eq_mul]
  ring

omit [DecidableEq O] in
theorem extract_loop (h : ∀ v, balance G j v = 0) (D : Finset E) :
    extract P G S L F D j = reduced P G J O ρ D * ticket P G S L D j 1 := by
  rw [extract_charges P G S L F (fun _ => 0) (by simp [strings]) (by simpa using h)]
  simp [chosen,ribbon,stack,pack_one]

def pairCharge (x y v : V) : ℤ := if v=x then 1 else if v=y then -1 else 0
def dPair (L : Seating V J ρ) (F : V → ℕ → Tag J) (x y : V) :=
  (plate L x (F x 0)).atSite pairD * (plate L y (F y 0)).atSite pairDᵀ

theorem pairCharge_ok (x y v : V) (hp : 1 ≤ P.p) : pairCharge x y v ∈ strings P.p := by
  rw [mem_strings,pairCharge]
  split
  · exact hp
  split
  · exact hp
  exact Nat.zero_le _

omit [DecidableEq J] [Fintype J] in
theorem pair_read {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    (pack A fun v => chosen P L F v (pairCharge x y v)) =
      ((ampD P.l P.r)⁻¹ ^ 2) • dPair L F x y := by
  let B := fun v => chosen P L F v (pairCharge x y v)
  have hs := (chosen_fixed P L F (pairCharge x y)).sep
  have he : pack ((A.erase x).erase y) B = 1 := by
    refine (pack_congr (g:=fun _ => 1) ?_).trans (pack_one _)
    intro v hv
    obtain ⟨hn,hv⟩ := mem_erase.mp hv
    simp [B,chosen,pairCharge,hn,(mem_erase.mp hv).1,ribbon,stack]
  change pack A B = _
  rw [(hs A).left hx,(hs _).left (mem_erase.mpr ⟨hne.symm,hy⟩),he,mul_one]
  simp [dPair,chosen,pairCharge,hne.symm,ribbon,stack,upwards,sourceAt,Cellar.source,
    smul_smul,pow_two]

omit [DecidableEq O] in
theorem extract_pair (hp : 1 ≤ P.p) {x y : V}
    (hx : x ∈ G.support D) (hy : y ∈ G.support D) (hne : x ≠ y)
    (h : ∀ v, balance G j v = 2*(pairCharge x y v:ℝ)) :
    extract P G S L F D j = reduced P G J O ρ D *
      ((ampD P.l P.r)⁻¹ ^ 2 * ticket P G S L D j (dPair L F x y)) := by
  rw [extract_charges P G S L F (pairCharge x y) (fun v => pairCharge_ok P x y v hp) h,
    pair_read P L F hx hy hne,map_smul,smul_eq_mul]
end Cellar.Wire
end Mol
end Plaquette
