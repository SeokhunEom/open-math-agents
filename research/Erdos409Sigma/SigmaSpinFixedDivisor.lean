import SigmaSpinSample

/-! A critical reduction must also kill a nonzero differential constant, or its inverse. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
variable (h : Sample u D s a q r y)

include h in
theorem Sample.moving (i : input u a q r⊆P)
    (m : output (N u a) (N u q) (N u r)/N u y∈place u y)
    (w : second (s:U u) (N u q) (N u r)/N u y∈place u y) :
    ¬∀ x∈fixedPart D P,x∈place u y := by
  intro e
  let F := fixedPart D P
  let K := Algebra.adjoin F (input u a q r)
  have : Algebra.FiniteType F K := Algebra.FiniteType.adjoin_of_finite (counts u a q r)
  have : IsAlgClosed (World u) := closed u
  let σ : K →+* U u := K.val.toRingHom
  let ι := (archive u).comp σ
  obtain ⟨R,_,φ,hφ⟩ := reduce_at h.py σ (fun x => test_integral e x.property)
  let A : K := ⟨N u a, Algebra.subset_adjoin (by simp [input])⟩
  let Q : K := ⟨N u q, Algebra.subset_adjoin (by simp [input])⟩
  let T : K := ⟨N u r, Algebra.subset_adjoin (by simp [input])⟩
  let v : K := algebraMap F K (s:F)
  have c : σ v=(s:U u) := by
    change ((s:F).val:U u)=(s:U u)
    exact map_ratCast F.subtype s
  have b : ∀ x, ad D (σ x)=0 → ∃ c, algebraMap F K c=x :=
    fun x hx => ⟨⟨σ x,under i x.property,hx⟩,rfl⟩
  have d : ad D (σ v)=0 := by
    rw [c]
    exact D.map_algebraMap s
  have j : ι v=(s:World u) := by
    change archive u (σ v)=_
    rw [c,map_ratCast]
  have n : σ (source A Q T)≠0 := by rw [map_source];exact h.nz
  have l : ι (source A Q T)≠0 := (map_ne_zero_iff (archive u) (archive u).injective).mpr n
  have g : φ (output A Q T)=0 := (hφ _).mpr (by rw [map_output]; exact m)
  have z : φ (second v Q T)=0 := (hφ _).mpr (by rw [map_second,c]; exact w)
  obtain ⟨x,y,z,t⟩ := target F (flow D) b h.nonzero h.valid
    (a:=A) (q:=Q) (r:=T) h.ca h.cq h.cr n l g z d j
  change Target s (archive u (N u a)) (archive u (N u q)) (archive u (N u r)) x y z at t
  rw [original,original,original] at t
  exact impossible h.live h.nonzero h.valid t

#print axioms Sample.moving
end
end SigmaSpin
