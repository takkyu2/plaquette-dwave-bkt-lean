module

public import Plaquette.FogCoat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Local electronic estimates on a fixed disk imply the current budget needed for the analytic RG. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette

namespace Fog
open Harmonic Beads Veil Filter Topology Seed.Coat Coarse.Choices
variable {n N m : ℕ} {a b x ε δ K r R M : ℝ} {j k : ℤ}
  {F H : Errors n} {A B D : Seed.Coat.Part n} {u v : Current n}
  {I : Type} [Fintype I] [DecidableEq I]
open Cable

def Ready (b M R r : ℝ) :=
  0 < r ∧ r < R ∧ ∀ (k : ℕ) (d : ℝ) (f : ℝ → ℂ), 0 ≤ d →
    Air.Box R ((2*M)^k*d) f → (∀ t, |t| < R → ‖f t‖ ≤ (6*reserve b)^k*d) →
    Air.Box r ((2*(6*reserve b))^k*d) f

theorem exists_ready (hb : Big b) (hM : 0 ≤ M) (hr : 0 < R) : ∃ r, Ready b M R r :=
  Air.two hr (mul_pos (by norm_num) (reserve_pos hb)) (by positivity)

theorem line {p : ℝ → Errors n} (h : Loose R M p) (ha : Big a) (hab : 2*a ≤ b)
    (hM : Real.exp (50*b^2) ≤ M) (hr : Ready b M R r) (hc : ChainFits b (Fintype.card I))
    (hd : ∀ t, |t| < R → Inputs (p t))
    (hw : ∀ t, |t| < R → ∃ x, Big x ∧ x ≤ b ∧ Near b a x ∧
      Cable.control x (tolerance b I) I (p t)) :
    ∃ P, Mist.Line r a (fun t => coat a (p t)) P := by
  have hl : a ≤ b := by linarith [ha.pos]
  have hh (A : Seed.Coat.Part n) (u : Current n) :=
    hr.2.2 A.card _ _ (decay_pos A u).le (h.subtract ha hl hM A u)
      (fun t ht => by
        obtain ⟨x,hx,hxb,hn,hc'⟩ := hw t ht
        exact real_pin hx hxb hc hn hc' _ _)
  unfold Air.Box at hh
  choose g hg hb using hh
  refine ⟨fun z A u => g A u z,hr.1,fun A u => (hg A u).1,fun t ht A u => (hg A u).2 t ht,
    fun z hz => ?_,fun t ht => coat_input a (hd _ (ht.trans hr.2.1))⟩
  have hp := reserve_pos (ha.trans hl)
  refine Cable.budget ha (by positivity) (fits ha hab) ?_
  intro A u
  rw [abs_norm]
  refine (hb A u _ hz).trans_eq ?_
  simp only [toll,← mul_assoc,prod_mul_distrib,prod_const,decay]
  simp only [← mul_pow]
  norm_num

theorem rolled [Nonempty I] (hm : 0 ≤ M) (hK : M^Fintype.card I ≤ K)
    {p : ℝ → Finset (Bond n × I) → Freq (Bond n × I) → ℝ}
    {H : ℝ → Finset (Bond n × I) → (Bond n × I → ℂ) → ℂ}
    (hl : ∀ t D, Laurent (H t D) (fun j => p t D j))
    (hb : ∀ D z, band2 z → Air.Box R (M^D.card) (fun t => H t D z)) :
    Loose R K (fun t => roll (p t)) := by
  intro A u
  have hd := Air.charge (a:=fun t j => (p t (strip I A) j:ℂ))
    (H:=fun t => H t (strip I A)) (fun t _ => hl t _) _ (hb _) (spread I u)
  simp only [roll,spread_cut]
  exact hd.mono le_rfl ((chain_charge hm A u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK _) (decay_pos ..).le))

end Fog
end Plaquette
