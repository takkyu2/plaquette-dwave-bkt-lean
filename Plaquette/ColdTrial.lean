module

public import Plaquette.Entropy
public import Plaquette.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dimension-exact comparison for the physical crystal. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
open scoped Matrix.Norms.L2Operator
namespace Lattice
open Tensor Local


namespace Net
variable {κ I E : Type} [Fintype κ] [DecidableEq κ] [DecidableEq I]
    [Fintype I] [DecidableEq E] [Fintype E] (G : Net κ I E)


variable {g β : ℝ}

theorem cold_trial [Nonempty κ] (hd : (Fintype.card κ : ℝ) = 256^(Fintype.card I))
    (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β) (hc : 1/200 ≤ β*g^2) :
    β*g^2 * ((∑ e, G.trialGain e) - G.avg g β G.gain) ≤
      0.694 * Fintype.card I + β*g^2 * (0.001*Fintype.card I) := by
  obtain ⟨ν,hν,ha⟩ := G.exists_aligned
  have hl := G.energy_lower (G.law g β) (G.cold hg.le hb hc) hg.le hi
  have hu := G.better_trial hd (hν.rotated G.rotation_skew g) hg.le hi (G.cold hg.le hb hc)
  change β * G.avg g β (G.ham g) ≤ _ at hu
  have ht := G.energy_upper hν ha hg.le
  have he : (Fintype.card E:ℝ) * 10000000000000*g ≤ 0.001*Fintype.card I := by
    norm_num at hi
    have hp : 0 ≤ (Fintype.card I : ℝ) := by positivity
    linarith only [hp,mul_le_mul (G.edge_count) hi hg.le
      (by positivity : 0 ≤ (Fintype.card I:ℝ)*35)]
  linarith only [hu,mul_le_mul_of_nonneg_left hl hb.le,mul_le_mul_of_nonneg_left ht hb.le,
    mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ β*g^2)]

end Net
end Lattice


namespace Crystal
open Tensor Local Plaquette.Lattice Mirror
variable {n d M : ℕ}

theorem size_exact (n d M : ℕ) :
    (Fintype.card (Fock (Full n d M)):ℝ) = 256^(Fintype.card (Piece n d M)) := by
  have he : Fintype.card (Full n d M) = 8 * Fintype.card (Piece n d M) := by
    simp only [Full,Modes,Tile,Piece,Fintype.card_prod,Orb,Fintype.card_fin]
    ring
  rw [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat,he,pow_mul]
  norm_num

theorem score_min (hd : 0 < d) (hn : 64 + 2*n ≤ 70)
    {g β : ℝ} (hg : 0 < g) (hi : g ≤ 10^(-18:ℤ)) (hb : 0 < β)
    (hc : 1/200 ≤ β*g^2) :
    -(8884 * volume n d) ≤ distribution n d 64 g β (network hd hn).gain -
      ∑ e, (network hd hn).trialGain e := by
  have he := (network hd hn).cold_trial (size_exact n d 64) hg hi hb hc
  rw [actual,piece_size] at he
  apply le_of_mul_le_mul_left _ (show 0 < β*g^2 by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hc (volume_pos n d).le,volume_pos n d]

end Crystal
end Plaquette
