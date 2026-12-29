module

public import Plaquette.ScanPair
public import Plaquette.Recenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Collect the two time orders and both charges before taking the norm. -/
@[expose] public section
noncomputable section
open Matrix Finset
namespace Plaquette
namespace Surface
open Tensor Mirror Local
open scoped Kronecker Matrix.Norms.Operator
open Plaquette.Lattice Plaquette.Lattice.Time
open NormedSpace Filter Topology


variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [DecidableEq ι] [Fintype ι]

variable {α : Type} [Nonempty κ]


def stripePair (F : Channels κ) (q k b : Bool) :=
  if b then stripeOp F q true (!k) else stripeOp F q false k

def paired (X : Bool → Bool → Sq κ) :=
  (1/16:ℝ) • ∑ q, ∑ k, polarity q • X q k

def shot (H : Sq κ) (F : Channels κ) :=
  paired fun q k => twoHeat ((-80:ℝ) • H) (stripePair F q k)

def sample (H : Sq κ) (F : Channels κ) (n : ℕ) :=
  paired fun q k => scan H Bool.toNat (stripePair F q k) 80 (dt n) n univ

theorem sample_limit (H : Sq κ) (F : Channels κ) :
    Tendsto (sample H F) atTop (𝓝 (shot H F)) := by
  change Tendsto (fun n => sample H F n) atTop (𝓝 _)
  unfold sample shot paired
  apply tendsto_const_nhds.smul
  refine tendsto_finsetSum _ fun q _ => tendsto_finsetSum _ fun k _ =>
    tendsto_const_nhds.smul (scan_limit H Bool.toNat (stripePair F q k) 80 univ)

omit [Nonempty κ] [DecidableEq κ] in
theorem body_bilocal (F : Channels κ) (T : Sq κ) (q k : Bool) :
    pairBody (stripePair F q k) T =
      bilocal F T q true (!k) - bilocal F T q false k := by
  simp [pairBody,stripePair,bilocal]

omit [Nonempty κ] [Fintype κ] [DecidableEq κ] in
theorem regroup_bilocal (A : Bool → Bool → Bool → Sq κ) :
    paired (fun q k => A q true (!k) - A q false k) =
      (2:ℝ) • ((1/2:ℝ) • ((1/16:ℝ) • (∑ s, ∑ k, (-polarity s) • A false s k) -
        (1/16:ℝ) • (∑ s, ∑ k, (-polarity s) • A true s k))) := by
  simp only [paired,Fintype.sum_bool,Bool.not_true,Bool.not_false,polarity,ite_true,
    Bool.false_eq_true,ite_false]
  module

omit [Nonempty κ] [DecidableEq κ] in
theorem group_body (F : Channels κ) (T : Sq κ) :
    paired (fun q k => pairBody (stripePair F q k) T) = (2:ℝ) • pulse F T := by
  simp only [body_bilocal]
  exact regroup_bilocal (bilocal F T)

omit [Nonempty κ] [Fintype κ] [DecidableEq κ] in
theorem paired_sum {γ : Type} (u : Finset γ) (X : γ → Bool → Bool → Sq κ) :
    paired (fun q k => ∑ i ∈ u, X i q k) = ∑ i ∈ u, paired (X i) := by
  simp only [paired,Finset.smul_sum]
  conv_lhs =>
    arg 2
    ext q
    rw [sum_comm]
  exact sum_comm

omit [Nonempty κ] [DecidableEq κ] in
theorem paired_sand (A B : Sq κ) (r : ℝ) (X : Bool → Bool → Sq κ) :
    paired (fun q k => r • (A * X q k * B)) = r • (A * paired X * B) := by
  simp only [paired,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,Finset.mul_sum,Finset.sum_mul]
  simp only [smul_comm r]

def startGap (n j : ℕ) := ((n:ℝ)-1-j)*(dt n*80)
def innerGap (n j i : ℕ) := ((j:ℝ)-i)*(dt n*80)
def endGap (n i : ℕ) := ((i:ℝ)+1)*(dt n*80)

theorem sample_eq (H : Sq κ) (F : Channels κ) (n : ℕ) :
    sample H F n =
      ∑ j ∈ range n, ∑ i ∈ range j, (2*dt n^2) •
        (heat H (startGap n j) * pulse F (heat H (innerGap n j i)) * heat H (endGap n i)) := by
  simp only [sample,scan_all,rawPair,paired_sum,paired_sand,group_body,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_comm _ (2:ℝ)]
  rfl


end Surface
end Plaquette
