module

public import Plaquette.Polarized
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Replacement of the hopping source only in the low-lying spectral
window. Parseval controls the remainder without tracking eigenvectors. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Local
open Tensor

def pairE (a b : Bool) : Two :=
  (1/2:ℝ) • ∑ s, ∑ k, vecMulVec (phi a s k) (phi b s k)

theorem pairE_norm (a b : Bool) : br (pairE a b) (pairE a b) = phiWeight a * phiWeight b := by
  simp only [pairE,br_smul,smul_br,br_sum,sum_br,br_tensor,phi_weight]
  simp
  ring

theorem paired_low {i j : Fock Orb} (a b : Bool) (h : omega exactSym i j < 0.7) :
    fourier exactSym (directed a b a b) i j = fourier exactSym (pairE a b) i j := by
  have hl : level exactSym i < 0.7 := by unfold omega at h; linarith [center_matches.nonneg j]
  let x := mode exactSym i
  let y := mode exactSym j
  have e : fourier exactSym (directed a b a b) i j =
      ∑ s, ∑ z, emit a x (state center a) s z * emit b y (state center b) s z := by
    simp only [fourier_apply,directed,sum_br,br_tensor]
    rw [← spin_sum,Finset.sum_add_distrib,Fintype.sum_bool,add_comm]
    rfl
  rw [e,pairE,fourier_apply,smul_br,sum_br,Finset.mul_sum]
  apply sum_congr rfl
  intro s _
  have hv : component k0 (emit a x (state center a) s) = 0 ∧
      component kπ (emit a x (state center a) s) = 0 := by
    cases a
    · exact s_harmonics (mode_eigen _ _) hl s
    · exact b_harmonics (mode_eigen _ _) hl s
  rw [waves,hv.1,hv.2,sum_br,Fintype.sum_bool,br_tensor,br_tensor,phi_eq,phi_eq,phi_eq,phi_eq]
  unfold x y
  ring

theorem directed_window {i j : Fock Orb} (a b t u : Bool) (h : omega exactSym i j < 0.7) :
    fourier exactSym (directed a b t u) i j =
      if a = t ∧ b = u then fourier exactSym (pairE a b) i j else 0 := by
  split
  · next he =>
    obtain ⟨rfl,rfl⟩ := he
    exact paired_low a b h
  · next he =>
    exact directed_high (not_and_or.mp he) _ _ h

theorem sent_window {i j : Fock Orb} (v : Labels) (p q : Bool)
    (h : omega exactSym i j < 0.7) :
    (fourier exactSym (sent p q v) i j)^2 ≤ (fourier exactSym (pairE v.1 v.2) i j)^2 := by
  rw [sent,fourier_apply,sub_br,← fourier_apply,← fourier_apply,
    directed_window _ _ _ _ h,directed_window _ _ _ _ h]
  split_ifs <;> nlinarith [sq_nonneg (fourier exactSym (pairE v.1 v.2) i j)]

theorem charge_two_slope (u v w : ℝ) (ha : w < edgeGap+edgeGap → u = 0)
    (hb : w < 0.7 → u^2 ≤ v^2) :
    u*u/w ≤ (10/7)*(u*u) + (19.49-10/7)*(v*v) := by
  rcases lt_or_ge w (edgeGap+edgeGap) with h|h
  · rw [ha h,zero_mul,zero_div,mul_zero,zero_add]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  unfold edgeGap at h
  have hw : 0 < w := by linarith
  rcases lt_or_ge w 0.7 with he|he
  · have hh : u*u/w ≤ 19.49*(u*u) := by
      rw [div_le_iff₀ hw]
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 19.49*w-1 by linarith)]
    linarith [hb he]
  · have hh : u*u/w ≤ 10/7*(u*u) := by
      rw [div_le_iff₀ hw]
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 10/7*w-1 by linarith)]
    linarith [sq_nonneg v]

theorem sent_ceiling (v : Labels) (p q : Bool) :
    resol exactSym (sent p q v) (sent p q v) ≤
      10/7 * br (sent p q v) (sent p q v) +
        (19.49-10/7)*(phiWeight v.1 * phiWeight v.2) := by
  rw [← pairE_norm,resol_eq,parseval exactSym,parseval exactSym]
  simp only [Finset.mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    charge_two_slope _ _ _ (sent_band p q v i j) (sent_window v p q)

end Local
end Plaquette
