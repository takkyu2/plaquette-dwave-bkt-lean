module

public import Plaquette.LumenSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The lattice offset persists when the physical field varies with the displacement. -/
@[expose] public section
noncomputable section
open Finset
namespace Plaquette
namespace Halo
open scoped Classical
open Filter Topology Harmonic Horizon PairLimit Flux
variable {O I B Z : Type} [Fintype O] [DecidableEq O] [Fintype I] [Fintype B]
    {n D : ℕ} {K M p α t E β : ℝ} {x y : Site n} {i j : Z}
    {G : Cell O I B} {V : Z → Fin 4 → O}

open SpinWave Height Alder
set_option synthInstance.maxSize 4096

open Lumen
variable {U W : ℕ → SpinWave.Point} {φ ψ : ℕ → ℕ} {κ θ : ℕ → ℝ} {a s : ℝ}

open Height.Slate

def slope (q : ℝ) := -Real.log q / Real.pi

theorem slope_limit {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 (bead K))) :
    Tendsto (fun n => slope (q n)) atTop (𝓝 (SpinWave.eta K)) := by
  have ht := (hq.log (Real.exp_pos _).ne').neg.div_const Real.pi
  rw [bead,Real.log_exp] at ht
  rw [show -((-1:ℝ)/(2*K))/Real.pi = SpinWave.eta K by unfold SpinWave.eta;ring] at ht
  exact ht

theorem gain_limit {q : ℕ → ℕ → ℝ}
    (h : far U W) (hK : 0 < K) (hk : Tendsto κ atTop (𝓝 K))
    (hq : ∀ᶠ i in atTop, Tendsto (q i) atTop (𝓝 (bead (κ i)))) :
    Tendsto (fun k : ℕ × ℕ =>
      renorm (q k.1 k.2) (place k.2 (U k.1)) (place k.2 (W k.1)) /
        scale (κ k.1) (U k.1) (W k.1)) grid (𝓝 (Alder.lattice K)) := by
  let f (i : ℕ) := Real.log (Slate.length (U i) (W i))
  have he := iterated (f:=fun i n => slope (q i n)) (hq.mono fun _ h' => slope_limit h')
    (eta_limit hK hk)
  have hh : Tendsto (fun k : ℕ × ℕ => f k.1 * (slope (q k.1 k.2) - SpinWave.eta (κ k.1))) grid (𝓝 0) := by
    refine along_grid (f:=fun i n => f i * (slope (q i n)-SpinWave.eta (κ i))) (hq.mono fun i h' => ?_)
    simpa only [sub_self,mul_zero] using ((slope_limit h').sub_const (SpinWave.eta (κ i))).const_mul (f i)
  have hi := ((((h.rest (φ:=id) tendsto_id).add_const Slate.constant).mul he).add hh).rexp
  rw [zero_add,add_zero] at hi
  refine hi.congr fun k => ?_
  simp only [id_eq,Alder.rest,f,slope,renorm,scale,← Real.exp_sub]
  apply congrArg Real.exp
  have hpi := Real.pi_pos
  field_simp
  ring

end Halo
end Plaquette
