import SigmaBridgePack

/-! Include the fourth-power bases among the unshifted parameters and charge their actual sizes. -/

namespace SigmaBridge
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {M Q B : ℕ} {c : Fin 2 → ℕ}
variable {x : I → Path} {s : A → ℕ}

abbrev anchor (s : A → ℕ) (x : I → Path) := Sum.elim s (Path.t ∘ x)

lemma Pack.box (p : Pack M Q B c x) (sp : ∀ i,0< s i) :
    Box M Q (anchor s x) (Path.x ∘ x) (SigmaFourth.geom ∘ Path.t ∘ x)
      (shift Q B c ∘ x) (Path.q ∘ x) (Path.a ∘ x) (Path.y ∘ x) (Path.b ∘ x) := by
  exact ⟨p.pos,p.le,Sum.rec sp (fun i => (p.row i).root),fun i => (p.row i).first,
    fun _ => Fit.slope, fun i => (p.row i).cop,p.positive,fun i => (p.row i).next⟩

lemma Pack.total [Fintype A] [Fintype I] (p : Pack M Q B c x)
    (sp : ∀ i,0< s i) (sb : ∀ i,s i≤ M)
    (v : 4*(Fintype.card A+1)≤ Fintype.card I) :
    log (M:ℝ) ≤ balance Q (anchor s x) (Path.x ∘ x) (Path.q ∘ x) (Path.y ∘ x) := by
  have e := sum_le_sum (s:=univ) fun i _ => (p.row i).gain p.pos p.le p.big
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_sub_distrib,sum_add_distrib] at e
  have a : ∑ i, log (s i:ℝ) ≤ (Fintype.card A:ℝ)*log (M:ℝ) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ =>
        Real.log_le_log (show (0:ℝ)< s i by exact_mod_cast sp i)
          (show (s i:ℝ) ≤ M by exact_mod_cast sb i))
  have l := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast p.pos.trans_le p.le)
  have w : 4*((Fintype.card A:ℝ)+1) ≤ (Fintype.card I:ℝ) := by exact_mod_cast v
  unfold balance
  rw [Fintype.sum_sum_type]
  simp only [anchor,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  linarith only [e,a,mul_le_mul_of_nonneg_right w l]

#print axioms Pack.box
#print axioms Pack.total
end
end SigmaBridge
