module

public import Plaquette.Deformation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Absolute estimates after exact resummation of the exterior.
No smallness is needed on the within-cell electronic Hamiltonian. -/

@[expose] public section
noncomputable section

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace Plaquette
namespace Net

variable {J : Type} {n : ℕ}

def eps (n : ℕ) : ℝ := 1 / ((Fintype.card (Bond n) : ℝ) + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le (n : ℕ) : eps n ≤ 1 := by
  unfold eps
  exact div_le_self (by norm_num) (by simp; positivity)

theorem eps_sum (n : ℕ) : (Fintype.card (Bond n) : ℝ) * eps n ≤ 1 := by
  unfold eps
  rw [← mul_div_assoc, mul_one]
  exact div_le_one_of_le₀ (by linarith) (by positivity)

def loss (x : Site n) (s : Finset (Bond n)) (e : Bond n) : ℝ :=
  (if e ∈ forbidden x s then 16384 else 0) + 2 * eps n

theorem loss_sum (x : Site n) (s : Finset (Bond n)) :
    ∑ e, loss x s e ≤ 131072 * (s.card + 1 : ℝ) := by
  simp only [loss, sum_add_distrib, sum_ite_mem,univ_inter, sum_const,nsmul_eq_mul,card_univ]
  have h : ((forbidden x s).card : ℝ) ≤ 8 * s.card + 4 := by
    exact_mod_cast forbidden_card x s
  linarith [eps_sum n]

theorem amp {x : Site n} {s : Finset (Bond n)} {w : LinkField n}
    (hw : ∀ j ∈ s, ‖w j‖ ≤ 4096) (ho : ∀ j ∉ s, w j = mask (outside x s) j)
    (e : Bond n) (a : ℂ) (ha : ‖a‖ ≤ eps n) :
    ‖w e * Complex.exp a - 1‖ ≤ loss x s e := by
  have h₁ := ha.trans (eps_le n)
  have h₂ := Complex.norm_exp_sub_one_le h₁
  by_cases h : e ∈ forbidden x s
  · have h₃ : ‖w e‖ ≤ 4096 := by
      by_cases he : e ∈ s
      · exact hw _ he
      · rw [ho _ he]
        simp [mask,outside,h]
    have h₄ : ‖Complex.exp a‖ ≤ 3 := by
      have t := norm_sub_norm_le (Complex.exp a) 1
      rw [norm_one] at t
      linarith
    refine (norm_sub_le _ _).trans ?_
    rw [loss, ite_eq_left h, norm_mul,norm_one]
    linarith [mul_le_mul h₃ h₄ (norm_nonneg _) (by norm_num),eps_pos n]
  · have he : e ∈ outside x s := mem_sdiff.mpr ⟨mem_univ _,h⟩
    have h' : e ∉ s := fun a => disjoint_left.mp (disjoint_out x s) a he
    rw [ho _ h',mask,ite_eq_left he,one_mul,loss,ite_eq_right h,zero_add]
    exact h₂.trans (by gcongr)

def delta (T : Bond n → Matrix J J ℝ) (w a : LinkField n) : CM J :=
  ∑ e, ((w e * Complex.exp (a e) - 1) • liftR (T e) +
    (w e * Complex.exp (-a e) - 1) • liftR (T e)ᵀ)

theorem gen_split (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (w a : LinkField n) :
    gen A T w a = liftR (untwisted A T) + delta T w a := by
  rw [gen,untwisted,liftR_add,liftR_sum,delta,add_assoc,← Finset.sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  rw [liftR_add,sub_smul,sub_smul,one_smul,one_smul]
  abel

variable [Fintype J] {T : Bond n → Matrix J J ℝ} {b : ℝ}

/-- Smallness only in the inter-cell hopping budget times inverse temperature. -/
def hot (b : ℝ) : Prop := b ≤ 1 / 1048576

theorem delta_bound (hb : 0 ≤ b) (hh : hot b) (hT : ∀ e, Bound (T e) (2*b))
    {x : Site n} {s : Finset (Bond n)} {w a : LinkField n}
    (hw : ∀ j ∈ s, ‖w j‖ ≤ 4096) (ho : ∀ j ∉ s, w j = mask (outside x s) j)
    (ha : ∀ e, ‖a e‖ ≤ eps n) :
    Bound (dbl (delta T w a)) (s.card + 1) := by
  rw [delta,dbl_sum]
  refine (Bound.sum (b := fun e => loss x s e * (8*b)) ?_).mono ?_
  rotate_left
  · rw [← Finset.sum_mul]
    unfold hot at hh
    refine (mul_le_mul (loss_sum x s) (mul_le_mul_of_nonneg_left hh (by norm_num))
      (by positivity) (by positivity)).trans ?_
    linarith
  intro e _
  rw [dbl_add]
  have hp : 0 ≤ 2*b := by positivity
  refine (((hT e).dbl_norm hp _).add ((hT e).transpose.dbl_norm hp _)).mono ?_
  have h₁ := amp hw ho e (a e) (ha _)
  have h₂ := amp hw ho e (-a e) (by rw [norm_neg]; exact ha _)
  nlinarith [mul_le_mul_of_nonneg_right h₁ hb, mul_le_mul_of_nonneg_right h₂ hb]

variable [DecidableEq J]

def support (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (s : Finset (Bond n)) (a : LinkField n) : ℂ :=
  mob (fun t => linkTrace A T B (mask t) a) s

def piece (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (x : Site n) (s : Finset (Bond n)) (a : LinkField n) : ℂ :=
  mob (fun t => linkTrace A T B (mask (t ∪ outside x s)) a) s

theorem piece_eq (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (x : Site n) (s : Finset (Bond n)) (a : LinkField n) :
    piece A T B x s a = diffAt s (fun w => linkTrace A T B w a) (mask (outside x s)) := by
  unfold piece diffAt
  refine mob_congr fun t ht => ?_
  apply congrArg (fun w => linkTrace A T B w a)
  funext e
  by_cases he : e ∈ s
  · have he' : e ∉ outside x s := disjoint_left.mp (disjoint_out x s) he
    simp [mask,setBits,he,he']
  · simp [mask,setBits,he,mt (@ht e) he]

theorem piece_sum (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (x : Site n) (s : Finset (Bond n)) (a : LinkField n) :
    ∑ v ∈ (outside x s).powerset, support A T B (s ∪ v) a = piece A T B x s a :=
  mob_union _ (disjoint_out x s)

theorem support_sum (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (a : LinkField n) :
    ∑ s ∈ univ.powerset, support A T B s a = linkTrace A T B 1 a := by
  rw [show (fun s => support A T B s a) = mob (fun t => linkTrace A T B (mask t) a) by rfl,
    mob_total,mask_univ]

theorem group_total (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) (B : Matrix J J ℝ)
    (x : Site n) (a : LinkField n) :
    ∑ s ∈ roots x, piece A T B x s a = linkTrace A T B 1 a := by
  rw [← support_sum,group x (fun _ s => support A T B s a)]
  exact sum_congr rfl fun s _ => (piece_sum _ _ _ _ _ _).symm

theorem powers (s : Finset (Bond n)) (x : Site n) {d : ℕ} (hd : d ≤ s.card) :
    (2/4096 : ℝ)^s.card * (2 * Real.exp (s.card+1)) ≤
      96 * (1/2 : ℝ)^d * mass x s := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [Real.exp_add, show Real.exp (s.card : ℝ) = Real.exp 1 ^ s.card by
    simp]
  calc
    _ ≤ (2/4096 : ℝ)^s.card * (2 * (3^s.card * 3)) := by gcongr
    _ = 6 * ((2/4096 : ℝ)*3)^s.card := by rw [mul_pow]; ring
    _ ≤ 6 * ((1/2 : ℝ)^9)^s.card := by gcongr; norm_num
    _ = 96 * (1/2 : ℝ)^(9*s.card + 4) := by rw [pow_add,pow_mul]; ring
    _ ≤ 96 * (1/2 : ℝ)^d * mass x s := by
      rw [mass,mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by
          have := forbidden_card x s
          omega)) (by norm_num)

variable [Nonempty J] {A B : Matrix J J ℝ}

/-- Bound on a real pressure throughout the complex polydisc used in
the inclusion-exclusion estimate. Two different temperature tests below
supply this estimate. -/
def Controlled (A : Matrix J J ℝ) (T : Bond n → Matrix J J ℝ) : Prop :=
  ∀ {x : Site n} {s : Finset (Bond n)} {w a : LinkField n},
    (∀ j ∈ s, ‖w j‖ ≤ 4096) → (∀ j ∉ s, w j = mask (outside x s) j) →
    (∀ e, ‖a e‖ ≤ eps n) →
    (exp (dbl (liftR (untwisted A T)) + symmPart (dbl (delta T w a)))).trace ≤
      Real.exp (s.card + 1) * (exp (dbl (liftR (untwisted A T)))).trace

omit [Nonempty J] in
theorem control_hot (hA : (untwisted A T).IsSymm) (hb : 0 ≤ b) (hh : hot b)
    (hT : ∀ e, Bound (T e) (2*b)) : Controlled A T := by
  intro x s w a hw ho ha
  exact pressure_cost (dbl_symm hA) (symmPart_symm _)
    (delta_bound hb hh hT hw ho ha).symmPart

theorem piece_bound (hA : (untwisted A T).IsSymm) (hh : Controlled A T)
    (hB : Bound B 1) (x : Site n) (s : Finset (Bond n))
    {a : LinkField n} (ha : ∀ e, ‖a e‖ ≤ eps n) {d : ℕ} (hd : d ≤ s.card) :
    ‖piece A T B x s a‖ ≤ 96 * (1/2 : ℝ)^d * mass x s * (exp (untwisted A T)).trace := by
  rw [piece_eq]
  refine (diffAt_bound (linkTrace_holo A T B differentiable_id (differentiable_const a))
    (by norm_num : (1:ℝ) < 4096) s (mask (outside x s))
    (M := 2 * Real.exp (s.card + 1) * (exp (untwisted A T)).trace) ?_).trans ?_
  rotate_left
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (powers s x hd) (exp_trace_pos hA).le
  · intro w hw ho
    rw [linkTrace, gen_split]
    exact perturbed_pressure hA hB (hh hw ho ha)

end Net
end Plaquette
