import SigmaPinLabel

/-! Exclude the small branch by independence from one or by an explicitly large scalar value. -/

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

def Isolated (l : Tendsto N u atTop) (K : ℕ → ℕ) (S : Set (U u)) :=
  ∀ x∈S,Narrow u K x → x∈constants l

def Eligible (l : Tendsto N u atTop) (K : ℕ → ℕ) (y : U u) :=
  y∉constants l ∨ ∀ᶠ i in u,((K i^2:ℕ):ℚ) < y.rep i

lemma Eligible.large (e : Eligible l K y) (s : Isolated l K T) (h : y∈T) :
    ¬Narrow u K y := by
  intro v
  rcases e with a|a
  · exact a (s y h v)
  obtain ⟨_,p,r⟩ := (a.and v).exists
  exact p.not_ge r.le

lemma prime_ne (pq : ∀ᶠ i in u,(q i).Prime) : variableAt u q≠0 := by
  intro e
  unfold variableAt at e
  rw [←map_zero (liftQ u)] at e
  obtain ⟨i,h,b⟩ := (pq.and (mk_eq_mk.mp e)).exists
  exact (Nat.cast_ne_zero.mpr h.ne_zero : (q i:ℚ)≠0) b

theorem ratio (s : Isolated l K T) (h : y∈T) (i : y/variableAt u q∈T)
    (v : x*y^2=variableAt u a*variableAt u q^2) (e : Eligible l K y)
    (pa : ∀ᶠ j in u,(a j).Prime) (pq : ∀ᶠ j in u,(q j).Prime)
    (dx : ∀ᶠ j in u,(x.rep j).den ≤ K j) (dy : ∀ᶠ j in u,(y.rep j).den ≤ K j) :
    ∃ t∈constants l,Narrow u K t ∧ y=t*variableAt u q ∧ variableAt u a=t^2*x := by
  have w := (pin v pa pq dx dy).resolve_left (e.large s h)
  have m := prime_ne pq
  let t := y/variableAt u q
  have c : y=t*variableAt u q := (div_mul_cancel₀ y m).symm
  refine ⟨t,s _ i w,w,c,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 m)
  rw [←v,c,mul_pow]
  ring

#print axioms Eligible.large
#print axioms prime_ne
#print axioms ratio
end
end SigmaPin
