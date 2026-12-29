module

public import Plaquette.StemMeas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The pressure derivative measures one and the same exponent at every resolved distance. -/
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

open SpinWave
variable {K a' : ℝ}

theorem bulk_independent (ha : Big a) (ha' : Big a') (hc : Costed a F) (hc' : Costed a' F) :
    bulk a F = bulk a' F := (bulk_sum ha hc.2.1).unique (bulk_sum ha' hc'.2.1)

theorem mean (s : Mark n → ℝ) (h : ∀ p, Power K D (s p/8)) :
    Power K D ((∑ p, s p)/(side n:ℝ)^2/64) := by
  have hc : (Fintype.card (Mark n):ℝ) = 8*(side n:ℝ)^2 := by
    rw [Fintype.card_prod,card_bond,Fintype.card_prod,Fintype.card_bool]
    push_cast
    ring
  have hl := sum_le_sum (s:=(univ:Group n)) (fun p _ => (h p).1)
  have hu := sum_le_sum (s:=(univ:Group n)) (fun p _ => (h p).2)
  rw [sum_const,card_univ,nsmul_eq_mul,hc,← sum_div] at hl hu
  have hs := Flux.side_pos n
  constructor
  · rw [le_div_iff₀ (by norm_num),le_div_iff₀ (by positivity)]
    linarith only [hl]
  rw [div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [hu]

def Samples (n : ℕ) (K : ℝ) (u : ℕ → ℝ) :=
  ∀ D, 13440000 ≤ D+1 → 2*(D+1) ≤ side n → Power K (D+1) (u D/64)

theorem Readout.samples (h : Readout F a' K) (hf : Ready a b F) (ha : Big a)
    (hb : 2*a ≤ b) (hs : Summable (F univ)) (ha' : Big a') (hc' : Costed a' F) :
    Samples n K (fun D => signal a D F) := by
  intro D hd hD
  dsimp only
  rw [signal_eq hf ha hb hs,bulk_independent ha ha' (hf.cost ha hb) hc']
  exact mean _ (h D hd hD)

end Stem
end Plaquette
