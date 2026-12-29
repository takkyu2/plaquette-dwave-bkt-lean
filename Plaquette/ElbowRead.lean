module

public import Plaquette.ElbowTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Recovering both electronic winding parities from the packet estimates. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Elbow
open Filter Topology Harmonic Seed.Coat Coarse.Choices Polymer Veil Arbor
open scoped Classical
variable {n d D i : ℕ} {a b r t : ℝ} {x y : Site n} {e f : Bond n}
  {A B S T : Part n} {u v j : Current n}
variable {p q : Mark n} {P Q : Group n} {l : Form}
variable {F : Family n}

variable {O I E : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype E]
  {G : Cell O I E} {β α d₀ K : ℝ} {f g : Fin 4 → O}


open Cable
variable {ε z : ℝ} {H : Errors n} {w k : Winding}

theorem Ready.cost_all (hf : Ready a b F) (ha : Big a) (hb : 2*a ≤ b) (X) : Costed a (F X) := by
  have hp := reserve_pos (ha.trans (show a ≤ b by linarith [ha.pos]))
  refine ⟨hf.data X,Cable.budget ha (by positivity) (Fog.fits ha hb) ?_,hf.reversal X⟩
  intro A u
  have hh := hf.bound X A u
  rw [Complex.norm_real,Real.norm_eq_abs] at hh
  refine hh.trans ?_
  simp only [Cable.toll,← mul_assoc,prod_mul_distrib,prod_const,Fog.decay,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0 ≤ 6*reserve b)
    (show 6*reserve b ≤ 3*4*reserve b by linarith) A.card) (Fog.decay_pos ..).le

theorem offset_at (ha : Big a) (hc : Costed a H) (hu : Source x y u)
    (hd : twice w + dir u = twice k) :
    offset H u (twice w) = exactSum a (packet (coat a H)) x y k := by
  refine HasSum.tsum_eq ?_
  refine ((Equiv.addRight u).hasSum_iff.mpr (Stem.open_sum ha hc x y k)).congr_fun fun j => ?_
  simp only [Function.comp_apply,Equiv.coe_addRight,Stem.source_translate hu,dir_add,← hd,add_left_inj]

theorem readout (ha : Big a) (hc : ∀ X, Costed a (F X)) (hn : 2*l.length ≤ side n)
    (hw : |α| ≤ 1) (hβ : 0 ≤ β)
    (heven : ∀ w, |closedRatio G none β n (twice w) -
      z*exactSum a (packet (coat a (F ∅))) 0 0 w| ≤ ε)
    (hmark : ∀ p w, |pairRatio G none β (leftLabel p f g) (rightLabel p f g)
      (start l p) (stop l p) (twice w) -
      α*(z*exactSum a (packet (coat a (F {first l p}))) (start l p) (stop l p) w)| ≤ ε)
    (hodd : ∀ i w, ¬Even (w i) → |closedRatio G none β n w| ≤ ε ∧
      ∀ u v (x y : Site n), |pairRatio G none β u v x y w| ≤ ε) :
    Readout l F (closedRatio G none β n) (observe l G β f g) α z ε := by
  refine ⟨hw,div_self (center_pos G none β (unrestricted O n) hβ).ne',fun w => ?_,?_,?_⟩
  · rw [even_loop ha (hc ∅)]
    exact heven w
  · intro w p
    obtain ⟨d,hd,_⟩ := small_jump l p hn
    have he : twice w + dir (jump l p) = twice (w+d) := by
      rw [hd]
      ext
      simp [twice,mul_add]
    rw [observe,offset_at ha (hc _) (travel l p) he,he]
    exact hmark p _
  intro w he
  obtain ⟨i,hi⟩ := from_parity he
  refine ⟨(hodd i w hi).1,fun p => ?_⟩
  obtain ⟨d,hd,_⟩ := small_jump l p hn
  refine (hodd i (w+dir (jump l p)) ?_).2 _ _ _ _
  simp [hd,twice,Int.even_add,hi]


end Elbow
end Plaquette
