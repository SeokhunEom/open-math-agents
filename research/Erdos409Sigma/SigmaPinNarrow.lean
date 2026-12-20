import SigmaPinFraction

/-! Pass the square-divisor dichotomy to the rational ultrafield. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}

lemma division : liftQ u (fun i => y.rep i/(q i:ℚ))=y/variableAt u q := by
  unfold variableAt
  exact (mk_div y.rep (fun i => (q i:ℚ))).trans (by rw [mk_rep])

lemma pin (v : x*y^2=variableAt u a*variableAt u q^2)
    (pa : ∀ᶠ i in u,(a i).Prime) (pq : ∀ᶠ i in u,(q i).Prime)
    (dx : ∀ᶠ i in u,(x.rep i).den ≤ K i) (dy : ∀ᶠ i in u,(y.rep i).den ≤ K i) :
    Narrow u K y ∨ Narrow u K (y/variableAt u q) := by
  rw [narrow division]
  unfold Narrow
  rw [←Ultrafilter.eventually_or]
  rw [←mk_rep x,←mk_rep y] at v
  unfold variableAt at v
  rw [←map_pow,←map_mul,←map_pow,←map_mul] at v
  filter_upwards [mk_eq_mk.mp v,pa,pq,dx,dy] with i h p t e b
  exact classify p t h e b

lemma Narrow.nonzero (e : Narrow u K x) : x≠0 := by
  rintro rfl
  have w := eventually_rep_mk u (fun _ => (0:ℚ))
  change ∀ᶠ i in u, ((liftQ u) 0).rep i=0 at w
  rw [map_zero] at w
  obtain ⟨i,⟨m,d,b,_,c,_,h⟩,r⟩ := (e.and w).exists
  rw [r] at h
  rcases h with h|h
  · exact (by positivity : 0 < (m:ℚ)/d).ne h
  exact (neg_lt_zero.mpr (by positivity : 0 < (m:ℚ)/d)).ne h.symm

#print axioms division
#print axioms pin
#print axioms Narrow.nonzero
end
end SigmaPin
