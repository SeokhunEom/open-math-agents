import SigmaReachUniform

/-! A common packing threshold fixes every admissible two-step trial in the reachable span. -/

namespace SigmaReach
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}

lemma Ruling.rigid (r : Ruling s p l k) (st : Stage s p)
    (eb : Early u N b) (a : Held s p l b)
    (w : Submodule.span (constants l) (Set.range Z)=space s p l) :
    Rigid l (box s p) k Z (row s p b) := by
  intro x y h t n f g v d
  have pa := (st.single eb).mono fun _ z => z.1
  have pq := (st.single eb).mono fun _ z => z.2.1
  obtain ⟨c,m,q,e⟩ := SigmaTableFactor.rigidity (l:=l)
    (integral st l (w.le f.1)) (integral st l (w.le g.1)) pa pq h n
  have j : (row s p b).2≠0 := SigmaPlace.prime_nz pq
  have i : x.1=(row s p b).1/c^2 := by
    apply (eq_div_iff (pow_ne_zero 2 q)).mpr
    apply mul_right_cancel₀ (pow_ne_zero 2 j)
    rw [mul_assoc,←mul_pow]
    exact (congrArg (fun z => x.1*z^2) e.symm).trans h
  have u₀ : c=1 := by
    apply r b eb a y.1 y.2 c m (w.le v.1) (w.le d.1)
    refine ⟨q,?_,?_,?_,v.2,d.2⟩
    · change Step ((row s p b).1/c^2) (c*variableAt _ _) _ _
      rw [←i,←e]
      exact t
    · exact i ▸ f.2
    · exact e ▸ g.2
  apply Prod.ext
  · simpa only [u₀,one_pow,div_one] using i
  simpa only [u₀,one_mul] using! e

#print axioms Ruling.rigid
end
end SigmaReach
