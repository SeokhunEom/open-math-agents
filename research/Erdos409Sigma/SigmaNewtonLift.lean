import SigmaNewton

/-! Reduce a varying family of integer polynomials modulo a fixed power of the modulus, retaining a polynomial over the regular ring. -/

namespace SigmaNewton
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
open Polynomial
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {t v : ℕ → ℤ} {x y : ℕ → ℕ → ℤ} {k : ℕ}

def integer (l : Tendsto N u atTop) : (ℕ → ℤ) →+* regular l where
  toFun t := ⟨liftQ u (fun i => (t i:ℚ)),int_mem l t⟩
  map_one' := Subtype.ext (by simp only [Pi.one_apply,Int.cast_one]; exact map_one (liftQ u))
  map_zero' := Subtype.ext (by simp only [Pi.zero_apply,Int.cast_zero]; exact map_zero (liftQ u))
  map_mul' t v := Subtype.ext (by
    change liftQ u (fun i => ((t*v) i:ℚ)) = liftQ u _*liftQ u _
    simp only [Pi.mul_apply,Int.cast_mul]
    exact map_mul (liftQ u) (fun i => (t i:ℚ)) (fun i => (v i:ℚ)))
  map_add' t v := Subtype.ext (by
    change liftQ u (fun i => ((t+v) i:ℚ)) = liftQ u _+liftQ u _
    simp only [Pi.add_apply,Int.cast_add]
    exact map_add (liftQ u) (fun i => (t i:ℚ)) (fun i => (v i:ℚ)))

lemma same (l : Tendsto N u atTop) (e : ∀ᶠ i in u,t i=v i) :
    integer l t=integer l v :=
  Subtype.ext (mk_eq_mk.mpr (e.mono fun _ b => congrArg (fun z:ℤ => (z:ℚ)) b))

lemma divides (l : Tendsto N u atTop) (e : ∀ᶠ i in u,t i ∣ v i) :
    integer l t ∣ integer l v := by
  choose w h using fun i => (show ∃ w : ℤ,t i ∣ v i → v i=t i*w by
    by_cases b : t i ∣ v i
    · obtain ⟨w,s⟩ := b
      exact ⟨w,fun _ => s⟩
    exact ⟨0,fun g => False.elim (b g)⟩)
  refine ⟨w |> integer l,?_⟩
  rw [←map_mul]
  exact same l (e.mono fun i g => h i g)

def applyAt (F : ℕ → ℤ[X]) (t : ℕ → ℤ) : ℕ → ℤ := fun i => (F i).eval (t i)

theorem truncate (l : Tendsto N u atTop) (x : ℕ → ℕ → ℤ) (d : regular l)
    (g : ∀ j,d ∣ integer l (x j)-integer l (x 0)) (k : ℕ) (F : ℕ → ℤ[X]) :
    Approx k d (integer l ∘ x) (fun j => integer l (applyAt F (x j))) := by
  induction k generalizing F with
  | zero =>
    exact ⟨0,fun _ => by simp⟩
  | succ k ih =>
    choose G h using fun i => X_sub_C_dvd_sub_C_eval (a:=x 0 i) (p:=F i)
    obtain ⟨P,p⟩ := ih G
    let a := integer l (x 0)
    let c := integer l (applyAt F (x 0))
    refine ⟨C c+(X-C a)*P,?_⟩
    intro j
    have b : applyAt F (x j)-applyAt F (x 0)=(x j-x 0)*applyAt G (x j) := by
      funext i
      simpa only [applyAt,Pi.sub_apply,Pi.mul_apply,eval_sub,eval_C,eval_mul,eval_X] using
        congrArg (eval (x j i)) (h i)
    have e := congrArg (integer l) b
    rw [map_sub,map_mul,map_sub] at e
    simp only [eval_add,eval_C,eval_mul,eval_sub,eval_X,Function.comp_apply,c,a,pow_succ']
    convert mul_dvd_mul (g j) (p j) using 1
    simp only [Function.comp_apply]
    linear_combination e

#print axioms same
#print axioms divides
#print axioms truncate
end
end SigmaNewton
