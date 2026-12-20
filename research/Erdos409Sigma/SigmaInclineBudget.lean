import SigmaInclineMatrix

/-! All admissible column scores share one upper bound on the same set of samples. -/

namespace SigmaIncline
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}
variable {I A J : Type} [Fintype I] [Fintype A]
variable {z : A → U u} {x : I → U u} {f g : I → J → U u}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)}

lemma transfer (g : I → J → U u) (c : I → J) :
    ∀ᶠ n in u,(vol g c).rep n=vol (fun i t => (g i t).rep n) c := by
  suffices ∀ᶠ n in u,vol (fun i t => (g i t).rep n) c=(vol g c).rep n from
    this.mono fun _ h => h.symm
  apply mk_eq_iff.mp
  have eq : (fun n => vol (fun i t => (g i t).rep n) c)=
      ∏ i,(g i (c i)).rep := by
    funext n
    rw [prod_apply]
    rfl
  rw [eq]
  change liftQ u _=vol g c
  rw [map_prod]
  simp only [liftQ,mk_rep,vol]

def Admits (f g : J → U u) (n : ℕ) (r : ℝ) :=
  ∃ p : Place ℚ → ℝ,HasMean p r ∧
    ∀ v,∃ t,p v + fee ((f t).rep n) v ≤ log (v.abv ((g t).rep n))

theorem estimate [Finite J] [Nonempty J] [LinearOrder I]
    (l : Tendsto H u atTop) (ax : Coordinates (Sum.elim z x) D)
    (q : ∀ j,Sum.elim z x j ∈ small l)
    (mf : ∀ i t,f i t∈Hull (Sum.elim z x)) (nf : ∀ i t,f i t≠0)
    (ng : ∀ i t,g i t≠0) (h : Along D x f g) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n in u,∀ r : I → ℝ,(∀ i,Admits (f i) (g i) n (r i)) →
      (∑ i,r i)-(∑ j,SigmaUltralog.cost ((z j).rep n)) ≤ charge ℚ ℚ + ε*H n := by
  have nz : ∀ᶠ n in u,∀ j,(z j).rep n ≠ 0 :=
    eventually_all.mpr fun j => away (show z j ≠ 0 from ax.ai.ne_zero (.inl j))
  have a := eventually_all.mpr fun i => eventually_all.mpr fun j => away (nf i j)
  have b := eventually_all.mpr fun i => eventually_all.mpr fun j => away (ng i j)
  have w := eventually_all.mpr fun c => transfer g c
  filter_upwards [nz,a,b,w,bound l ax q mf nf ng h ε ep] with n n₁ n₂ n₃ e t r h
  choose p pm v using h
  refine total n₁ n₂ n₃ pm v ?_
  intro sel
  specialize t sel
  simp only [e] at t
  have yy : ∀ c,(fun i => (join z f c i).rep n)=
      join (fun i => (z i).rep n) (fun i j => (f i j).rep n) c := by
    intro c;funext i;cases i <;> rfl
  simp only [yy] at t
  exact t

#print axioms transfer
#print axioms estimate
end
end SigmaIncline
