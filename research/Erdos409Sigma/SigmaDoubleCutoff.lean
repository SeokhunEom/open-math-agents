import SigmaDoubleAmplify

/-! One prime transition with two small cofactors preserves the full denominator and height cutoff on algebraic tests. -/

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
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}

lemma zero_cutoff (l : Tendsto N u atTop) (p : ∀ᶠ i in u,0≤B i) :
    boundedHeight l B 0 := by
  refine ⟨zero_mem (regular l),?_⟩
  have t : ∀ᶠ i in u,(0:U u).rep i=0 :=
    mk_eq_zero.mp (show liftQ u (0:U u).rep=0 from mk_rep _)
  apply (Tiny.const (rate_top l) 0).mono
  filter_upwards [p,t] with i h e
  rw [e,height_log]
  simpa only [Rat.den_zero,Rat.num_zero,Int.natAbs_zero,max_eq_right (Nat.zero_le 1),
    Nat.cast_one,Real.log_one,sub_nonpos] using h

lemma coords_pair (u : Ultrafilter ℕ) (a q : ℕ → ℕ) :
    coords u (input a q)=pair u a q := by
  funext i
  cases i <;> rfl

theorem cutoff
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (lookup l plain) (pair u a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (ax : SigmaTables.axes P Q (pair u a q)) (p : ∀ᶠ i in u,0≤B i)
    (tx : IsAlgebraic (Surface l (pair u a q)) X)
    (ty : IsAlgebraic (Surface l (pair u a q)) Y)
    (hx : boundedHeight l (rate N) X) (hy : boundedHeight l B Y) :
    boundedHeight l B (SigmaTables.jac P Q (variableAt u r) X Y) := by
  by_contra w
  obtain ⟨ε,j,k,K,c,o⟩ := offers h ma mb p hx hy w
  have b' : ∀ᶠ i in u,∀ j,input a q i j<N i^6 := by
    filter_upwards [h,l.eventually (eventually_gt_atTop 1)] with i t pos
    intro k'
    cases k'
    · exact t.src.base.trans_lt (Nat.pow_lt_pow_right pos (by decide))
    exact t.src.other.trans_lt (Nat.pow_lt_pow_right pos (by decide))
  obtain ⟨S,f,i,x,y⟩ := finite_parameters tx ty
  rw [←coords_pair] at g
  obtain ⟨v,t,z,a₁,a₂⟩ := selectRows g d (small_labels l f i) b' c
  have e : Samples u v N a q S k K t := ⟨z,a₁,a₂⟩
  exact e.exclude h ax f i x y rfl (fun r => w (r.symm ▸ zero_cutoff l p)) j o

#print axioms zero_cutoff
#print axioms coords_pair
#print axioms cutoff
end
end SigmaDouble
