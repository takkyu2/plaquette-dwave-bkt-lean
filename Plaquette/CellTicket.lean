module

public import Plaquette.CellFees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The finite unmarked-vertex comparison used at the end of an ordered history. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Cellar
open Matrix NormedSpace Tensor Plaquette.Lattice Crown Filter Topology
open scoped Matrix.Norms.L2Operator
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

variable {J : Type} [Fintype J] [DecidableEq J]
open scoped Kronecker

open Local
variable {l : Levels} {d U : ℝ}

variable {M : Tag J → Rep κ} {i j : Tag J} {A B : Op Orb} {X Y : Sq κ}

open Beads
variable {r t q γ w a b c u v s δ ε : ℝ} {p n : ℕ} {f : ℕ → Tag J}
  {D : Finset (Tag J)} {Y₁ Y₂ : Double J} {z : Seen (Tag J)}
  {E : Corner (Deck J) κ} {H : Sq κ}

theorem mass_ge_one (J : Type) [Fintype J] [DecidableEq J] [Nonempty J]
    (h : Setting t q w r γ) : 1 ≤ (exp (engine J t q γ)).trace := by
  refine le_trans (Real.one_le_exp_iff.mpr ?_) (h.lower J q)
  have hw := h.floor
  have ht := h.high
  have hj := pop_pos J
  have hg : 0 < gain t w := by linarith
  positivity

theorem spin_bouquet (ht : Setting t q w r γ) (f : ℕ → Tag J) :
    ‖bouquet p (inkAt f) r‖ ≤ 36^p := by
  have hr : 0 < r := by linarith [ht.radial]
  rw [show (36:ℝ)=3*12 by norm_num]
  exact bouquet_norm _ hr (by norm_num) fun i e =>
    ((tag_norm (f i) _).trans (ladder_norm e)).trans (by linarith [ht.radial])

def Accurate (J : Type) [Fintype J] [DecidableEq J] (p : ℕ) (δ : ℝ) :=
  Adequate J (p+p) (δ/12^p)

theorem Recorded.eval (h : Recorded (engine J t q γ) r γ (stash f p) z 1 Y₁ a)
    (ht : Setting t q w r γ) (hf : Fresh f p) (hm : Accurate J p δ)
    {U : Finset (Tag J)} (hu : z = some U) (hp : U.card ≤ p) (hd : 0 < δ) :
    |(Y₁ * bouquet p (inkAt f) r).trace / (exp (engine J t q γ)).trace - a| ≤ δ := by
  obtain ⟨G,Z,k,b,v,hg,hD,hr,hv,rfl,rfl⟩ := h _ hu
  have hh := hr.bouquet ht ((card_le_card hg).trans hp) hf hD
    (by positivity : 0 ≤ δ/12^p) hm
  rw [mul_div_cancel₀ _ (by positivity)] at hh
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,mul_div_assoc,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans hh

structure Ticket (E : Corner (Deck J) κ) (K : Double J) (r γ c δ d₀ : ℝ)
    (p : ℕ) (f : ℕ → Tag J) (B : Sq κ) : Prop where
  dim : E.P.trace = Fintype.card (Deck J)
  fresh : Fresh f p
  exactIn : E.P * B * E.P = E.op (bouquet p (inkAt f) r)
  bound : ‖B‖ ≤ 36^p
  normalized : (exp K).trace ≤ 3*d₀
  tail : Fintype.card κ * Real.exp c ≤ δ

variable [Nonempty J] [Nonempty κ] {d₀ : ℝ}

omit [Nonempty J] [Nonempty κ] in
theorem Ticket.pos (h : Ticket E (engine J t q γ) r γ c δ d₀ p f X) :
    0 < d₀ := by linarith [h.normalized,exp_trace_pos (engine_sym J t q γ)]

theorem Ticket.large (h : Ticket E (engine J t q γ) r γ c δ d₀ p f X)
    (ht : Setting t q w r γ) (hp : 1 ≤ p) (hd : δ ≤ 1)
    (hy : Track E (engine J t q γ) r γ c 1 (stash f p) z Y a) :
    |(Y*X).trace / d₀| ≤ boxFee^p := by
  obtain ⟨V,hr,_⟩ := hy
  exact fee_total hp hd (mass_ge_one J ht) h.pos h.normalized h.tail
    (hr.capped (engine_sym ..) h.dim h.exactIn h.bound (spin_bouquet ht _))


theorem Ticket.small (h : Ticket E (engine J t q γ) r γ c δ d₀ p f X)
    (ht : Setting t q w r γ) (hp : 1 ≤ p) (hd : 0 < δ) (hm : Accurate J p δ)
    {U : Finset (Tag J)} (hu : z = some U) (hh : U.card ≤ p)
    (hy : Track E (engine J t q γ) r γ c 1 (stash f p) z Y a) :
    |(Y*X).trace / d₀ - a*((exp (engine J t q γ)).trace/d₀)| ≤ boxFee^p*δ := by
  obtain ⟨V,hr,hv⟩ := hy
  have he := trace_remainder E h.dim hr.inside h.exactIn hr.rest h.bound
  rw [mul_one,← mul_assoc] at he
  exact fee_close hp hd.le (mass_ge_one J ht) h.pos h.normalized h.tail he
    (hv.eval ht h.fresh hm hu hh hd)

theorem Ticket.two (h : Ticket E (engine J t q γ) r γ c δ d₀ p f X)
    (ht : Setting t q w r γ) (hp : 1 ≤ p) (hm : Accurate J p δ)
    {B : ℝ} (hR : Rates (Tag J) p δ B)
    {Z : Sq κ} (hy : Track E (engine J t q γ) r γ c 1 (stash f p) z Y a)
    (hz : Track E (engine J t q γ) r γ c 1 (stash f p) z Z a) :
    |(Y*X).trace/d₀ - (Z*X).trace/d₀| ≤ 2*boxFee^p*risk δ B z := by
  by_cases hr : risk δ B z < 1
  · obtain ⟨U,he,hu,_⟩ := hR.short hr
    have hv := h.small ht hp hR.pos hm he hu.le hy
    have hw := h.small ht hp hR.pos hm he hu.le hz
    rw [abs_sub_comm] at hw
    refine (abs_sub_le _ _ _).trans ((add_le_add hv hw).trans ?_)
    have hb := boxFee_ok
    linarith only [mul_le_mul_of_nonneg_left (hR.risk_le z).1 (by positivity : 0 ≤ boxFee^p)]
  rw [le_antisymm (hR.risk_le z).2 (not_lt.mp hr),mul_one,two_mul]
  exact (abs_sub ..).trans (add_le_add (h.large ht hp hR.thin hy) (h.large ht hp hR.thin hz))

end Cellar
end Plaquette
