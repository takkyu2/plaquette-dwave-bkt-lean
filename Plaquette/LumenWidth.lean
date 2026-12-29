module

public import Plaquette.LumenRelative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Determine the width along the full sequence, even for varying finite-volume cells. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Lumen
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

variable {u v κ Q : ℕ → ℝ} {Y : ℕ → Cell O I B} {φ : ℕ → ℕ}

def Reads (Y : ℕ → Cell O I B) (β K : ℝ) :=
  Tendsto (fun n => stiffness (Y n) n none β false) atTop (𝓝 (variance K / β))

def Fits (Y : ℕ → Cell O I B) (V : Z → Fin 4 → O) (β p M t : ℝ)
    (u κ : ℕ → ℝ) (D : ℕ) :=
  ∀ᶠ n in atTop, Alder.Box (Y n) V β p M 1 t (u n) (κ n) D n

theorem Fits.width (h : Fits Y V β p M t u κ D) (hf : Fades u)
    (hK : 0 < K) (hβ : 0 < β) (hr : Reads Y β K) :
    Tendsto κ atTop (𝓝 K) := by
  by_contra hh
  obtain ⟨s,hs,hs'⟩ := not_tendsto_iff_exists_frequently_notMem.mp hh
  obtain ⟨a,ha,ha'⟩ := frequently_iff_seq_forall.mp hs'
  have hv : ∀ᶠ n in atTop, κ (a n) ∈ Set.Icc 1344000 M :=
    (ha.eventually h).mono fun _ hn => ⟨hn.lower,hn.higher⟩
  obtain ⟨L,hL,ψ,hψ,he⟩ := isCompact_Icc.tendsto_subseq' hv.frequently
  have hl : 0 < L := by linarith only [hL.1]
  have hg := ha.comp hψ.tendsto_atTop
  have hu := (hr.comp hg).const_mul β
  rw [mul_div_cancel₀ _ hβ.ne'] at hu
  have hz := response_limit hl he
  have hid : L = K := by
    refine response_injective hl hK (Eq.symm (sub_eq_zero.mp ?_))
    refine small_factor (r:=1/2) (b:=4*variance L) (by norm_num) ?_
    intro e hi hj
    rw [mul_right_comm]
    refine le_of_tendsto_of_tendsto (hu.sub hz).abs (hz.const_mul _) ?_
    filter_upwards [hg.eventually (prepare p M zero_lt_one hf.zero hf.nn hi),hg.eventually h]
      with i ht hb
    exact ht.stiff hi hj hb.lower hb.closed (fun _ h => by cases h) hβ false
  rw [hid] at he
  obtain ⟨i,hi⟩ := (he.eventually hs).exists
  exact ha' (ψ i) hi

theorem Coverage.fit (h : Coverage Y V β p M) (ht : 0 < t) (ht' : t ≤ 1/100) :
    ∃ D u κ, Fades u ∧ Fits Y V β p M t u κ D := by
  obtain ⟨D,u,hf,hh⟩ := h t ht ht'
  have hp (n) : ∃ K, (∃ L, Alder.Box (Y n) V β p M 1 t (u n) L D n) →
      Alder.Box (Y n) V β p M 1 t (u n) K D n := by
    by_cases h : ∃ L, Alder.Box (Y n) V β p M 1 t (u n) L D n
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun hn => (h hn).elim⟩
  choose κ hk using hp
  exact ⟨D,u,κ,hf,hh.mono hk⟩

end Lumen
end Plaquette
