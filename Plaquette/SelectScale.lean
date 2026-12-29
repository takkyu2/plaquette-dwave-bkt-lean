module

public import Plaquette.TrimShoot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A single tuning parameter works at all scales. No uniqueness or derivative of a tuning map is used. -/
@[expose] public section
noncomputable section
open Set Filter Topology
namespace Plaquette
namespace Scale

variable {l u T : ℝ} {t : ℕ → ℝ → ℝ}

def width (T : ℝ) (i : ℕ) := T * (1/2:ℝ)^i

def band (l u T : ℝ) (t : ℕ → ℝ → ℝ) (i : ℕ) : Set ℝ :=
  {x ∈ Icc l u | ∀ j < i, |t j x| ≤ width T j}


theorem width_pos (hT : 0 < T) (i : ℕ) : 0 < width T i := by unfold width; positivity

theorem width_succ (T : ℝ) (i : ℕ) : width T (i+1) = width T i / 2 := by
  rw [width,width,pow_succ]; ring

theorem band_start : band l u T t 0 = Icc l u := by ext; simp [band]

theorem band_step (i : ℕ) :
    band l u T t (i+1) = band l u T t i ∩ t i ⁻¹' Icc (-width T i) (width T i) := by
  ext x
  constructor
  · intro h
    exact ⟨⟨h.1,fun j hj => h.2 j (by omega)⟩,abs_le.mp (h.2 i (by omega))⟩
  · rintro ⟨h,hx⟩
    refine ⟨h.1,fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with he|rfl
    · exact h.2 j he
    exact abs_le.mpr hx

theorem band_closed (hc : ∀ i, ContinuousOn (t i) (band l u T t i)) (i : ℕ) :
    IsClosed (band l u T t i) := by
  induction i with
  | zero => rw [band_start]; exact isClosed_Icc
  | succ i ih =>
    rw [band_step]
    exact (hc i).preimage_isClosed_of_isClosed ih isClosed_Icc

theorem band_tune (h : l ≤ u) (hT : 0 < T)
    (hc : ∀ i, ContinuousOn (t i) (band l u T t i))
    (hl : T ≤ t 0 l) (hu : t 0 u ≤ -T)
    (hd : ∀ i, ∀ x ∈ band l u T t (i+1), |t (i+1) x - t i x| ≤ width T i / 2)
    (i : ℕ) :
    ∃ a b, a ≤ b ∧ Icc a b ⊆ band l u T t i ∧
      width T i ≤ t i a ∧ t i b ≤ -width T i := by
  induction i with
  | zero =>
    rw [band_start,width,pow_zero,mul_one]
    exact ⟨l,u,h,Subset.rfl,hl,hu⟩
  | succ i ih =>
    obtain ⟨a,b,hab,hs,ha,hb⟩ := ih
    obtain ⟨p,q,⟨hpq,hsub⟩,hp,hq,hh⟩ := trim hab ((hc i).mono hs) (width_pos hT i) ha hb
    have hm : Icc p q ⊆ band l u T t (i+1) := by
      rw [band_step]
      exact fun x hx => ⟨hs (hsub hx),abs_le.mp (hh x hx)⟩
    refine ⟨p,q,hpq,hm,?_⟩
    rw [width_succ]
    constructor
    · have hb₁ := (abs_le.mp (hd i p (hm (left_mem_Icc.mpr hpq)))).1
      linarith
    · have hb₂ := (abs_le.mp (hd i q (hm (right_mem_Icc.mpr hpq)))).2
      linarith

theorem tune (h : l ≤ u) (hT : 0 < T)
    (hc : ∀ i, ContinuousOn (t i) (band l u T t i))
    (hl : T ≤ t 0 l) (hu : t 0 u ≤ -T)
    (hd : ∀ i, ∀ x ∈ band l u T t (i+1), |t (i+1) x - t i x| ≤ width T i / 2) :
    ∃ x ∈ Icc l u, ∀ j, |t j x| ≤ width T j := by
  have hn (i : ℕ) : (band l u T t i).Nonempty := by
    obtain ⟨a,b,hab,hs,_⟩ := band_tune h hT hc hl hu hd i
    exact ⟨a,hs (left_mem_Icc.mpr hab)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (band l u T t) (fun i => by rw [band_step]; exact inter_subset_left) hn
    (by rw [band_start]; exact isCompact_Icc) (band_closed hc)
  have hh := mem_iInter.mp hx
  exact ⟨x,(hh 0).1,fun j => (hh (j+1)).2 j (by omega)⟩

end Scale
end Plaquette
