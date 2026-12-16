import SigmaDoubleIndependent

/-! Lift the affine divisibility and the prime transition to the common field. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}

def shifted (g : I → Choice t) (a q : ℕ → ℕ) (n : ℕ) (i : I) :=
  (offset (t n)+(column g a n i+slope (t n)*column g q n i))/modulus (t n)

lemma Samples.equation (e : Samples u v N a q T k K t) (g : I → Choice t) (n) (i) :
    modulus (t n)*shifted g a q n i=offset (t n)+(column g a n i+slope (t n)*column g q n i) :=
  Nat.mul_div_cancel' ((e.uniform n).line (g i n))

lemma Accounts.lines (p : Accounts e l s)
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) (g : I → Choice t) :
    Lines (Z v s) (variableAt v (modulus ∘ t)) (variableAt v (offset ∘ t))
      (variableAt v (slope ∘ t)) (Z v (column g a)) (Z v (column g q))
      (Z v (shifted g a q)) (Z v (column g b)) (Z v (column g r)) := by
  refine ⟨p.mod,p.off,p.slope_mem,?_,?_,?_⟩
  · apply mk_ne_zero.mpr
    exact .of_forall fun n => Nat.cast_ne_zero.mpr
      (Nat.zero_lt_of_lt ((e.uniform n).band 0).pos).ne'
  · intro i
    simp only [variableAt,Z,SigmaUltralog.N,←map_mul,←map_add]
    apply mk_eq_mk.mpr
    filter_upwards with n
    simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply]
    exact_mod_cast e.equation g n i
  intro i
  exact SigmaBracketBound.step (N:=N ∘ index t (g i)) (q:=q ∘ index t (g i))
    (a:=a ∘ index t (g i)) (b:=b ∘ index t (g i)) (r:=r ∘ index t (g i))
    ((e.projects (g i)).eventually h)

lemma source_small (p : Accounts e l s)
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i)) (g : I → Choice t) :
    ∀ j,source v s (column g a) (column g q) j∈small (rate_top (e.top l)) := by
  rintro (j|⟨i,j⟩)
  · exact p.small _
  have z := (e.projects (g i)).eventually h
  have pa : Z v (column g a) i ∈ small (rate_top (e.top l)) := by
    apply nat_small (k:=3) (e.top l) (a:=a ∘ index t (g i))
    filter_upwards [z] with n u'
    rw [←e.scale (g i)]
    exact u'.src.other
  have pq : Z v (column g q) i ∈ small (rate_top (e.top l)) := by
    apply nat_small (k:=2) (e.top l) (a:=q ∘ index t (g i))
    filter_upwards [z] with n u'
    rw [←e.scale (g i)]
    exact u'.src.base
  fin_cases j
  · exact pa
  exact pq

#print axioms Samples.equation
#print axioms Accounts.lines
#print axioms source_small
end
end SigmaDouble
