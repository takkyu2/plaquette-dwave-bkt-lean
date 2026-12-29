module

public import Plaquette.ReadRed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! An unnormalized local coefficient identity suffices. The zero-sector denominator and the errors discarded by the orientation average are accounted for on the electron model. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Odd
open scoped symmDiff
open Matrix Tensor Square Net NormedSpace
set_option synthInstance.maxSize 4096
variable {n r m q : ℕ} {l : Local.Levels} {U d g lam μ β : ℝ}
    {C : Board (Labels n r m) n}
variable {τ b γ : ℝ}
open Flux Harmonic

open Veil Seed.Coat Coarse.Choices Filter Topology
variable {a K L : ℝ} {F G : Errors n} {x y : Site n} {D : ℕ}
  {c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)} {B : Sq (RealIndex n r m)}

variable {X Y : ∀ n, Site n} {B₀ : ∀ n, Sq (RealIndex n r m)}

def Close (a K : ℝ) (D : ℕ)
    (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (β : ℝ)
    (X Y : ∀ n, Site n) (B : ∀ n, Sq (RealIndex n r m)) :=
  ∀ᶠ n in atTop, (X n=Y n ∨ 13440000 ≤ R (X n-Y n)) ∧ R (X n-Y n) ≤ D ∧
    ∃ (F G : Errors n) (L : ℝ), Fair a (X n) (Y n) F G ∧
      Draw a L 0 0 F (loops c none β) ∧
      Draw a (K*L) (X n) (Y n) G (coeff c none β (B n))

theorem unit_source (c : Cell (Square.Orb r m) (Inside r m q) (Channel m q)) (n : ℕ) (β : ℝ) :
    ∀ j : Current n, loops c none β j ≠ 0 → Source 0 0 j := by
  intro j hj
  rw [Source,Height.closed_net (source_free c none β (grand n r m) hj)]
  simp [Height.source]

theorem small_loss (p : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, prefactor p * Veil.loss n < ε := by
  have h := Veil.vanishes.const_mul (prefactor p)
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds he)

theorem read_lift (hl : Local.Matches l U d) (hlam : |lam| ≤ 11/10) (hγ : |γ| ≤ 201/500)
    (hg : 0 ≤ g) (hg' : g ≤ threshold r m q b cap) (hβ : 0 ≤ β) (hb : β*g^2 ≤ b)
    (ha : Big a) (hB : ∀ n, Test (B₀ n)) :
    let c := model r m q U d g lam (Local.potential l U d g γ)
    (∀ n j, coeff c none β (B₀ n) j ≠ 0 → Source (X n) (Y n) j) →
    Close a K D c β X Y B₀ →
    LiftsAt a K D (fun n j => Harmonic.joint c none β (B₀ n) j / emptyW c none β n 0) := by
  intro c hs h w ε he
  filter_upwards [h,small_loss (bare c β) he,small_loss (bare c β) (by norm_num : (0:ℝ)<1/4)]
    with n hn h₁ h₂
  obtain ⟨hxy,hd,F,G,L,hf,h₀,hg₀⟩ := hn
  refine ⟨X n,Y n,packet F,packet G,scale c n β L,hxy,hd,packet_fair hf ha,?_,?_⟩
  · have he' : Draw a (1*L) 0 0 F (loops (n:=n) c none β) := by rwa [one_mul]
    have hv := Draw.bound hl hlam hγ hg hg' hβ hb ha hf.2.1 test_id 0 he' (unit_source c n β)
    have hz : 0 < emptyW c none β n 0 := center_pos c none β (grand n r m) hβ
    change |emptyW c none β n (twice 0) / emptyW c none β n 0 -
      1 * (scale c n β L * exactSum a (packet F) 0 0 0)| ≤ prefactor (bare c β) * Veil.loss n at hv
    rw [show twice 0 = 0 by ext; simp [twice],div_self hz.ne',one_mul] at hv
    linarith only [(abs_le.mp hv).2,h₂]
  exact (Draw.bound hl hlam hγ hg hg' hβ hb ha hf.2.2.2.2.1 (hB n) w hg₀ (hs n)).trans h₁.le


end Odd
end Plaquette
