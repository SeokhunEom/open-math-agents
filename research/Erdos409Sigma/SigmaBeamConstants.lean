import SigmaBeamObservation

/-! A derivative vanishing at the target forces a nonzero differential constant into the kernel. -/

namespace SigmaBeam
noncomputable section
open SigmaSpin SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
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
open SigmaBeacon (Ready Size)
open SigmaRank (ld ld_pow ld_div)
variable (h : Observation u D s a q r y)

include h

theorem Observation.moving (i : input u a q r⊆P)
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

theorem Observation.transfer (l : Tendsto y u atTop)
    (m : output (N u a) (N u q) (N u r)/N u y∈place u y)
    (v : D (output (N u a) (N u q) (N u r))/N u y∈place u y) :
    second (s:U u) (N u q) (N u r)/N u y∈place u y := by
  let j := (N u q+2)*G (N u r)+(s:U u)*(N u r+2)*G (N u q)
  have e : (2:U u)∈place u y := by simp
  have g : j∈place u y :=
    add_mem (mul_mem (add_mem (nat_place _ _ _) e) (geo_in _))
      (mul_mem (mul_mem (mapped_scalar h.py l _) (add_mem (nat_place _ _ _) e)) (geo_in _))
  have id : second (s:U u) (N u q) (N u r) =
      D (output (N u a) (N u q) (N u r))*(G (N u q)*G (N u r))+
      output (N u a) (N u q) (N u r)*j := by
    have k := (flow D).advance (a:=N u a) (q:=N u q) (r:=N u r) (s:=s) h.ca h.cq h.cr
    unfold second j
    change D _ * _ = 2*(1+(s:U u))*_ - _ at k
    rw [show algebraMap ℚ (U u) s=(s:U u) from rfl] at k
    linear_combination -k
  rw [id,add_div,mul_div_right_comm,mul_div_right_comm (output ..)]
  exact add_mem (mul_mem v (mul_mem (geo_in _) (geo_in _))) (mul_mem m g)

lemma Observation.fixed (l : Tendsto y u atTop) (i : input u a q r⊆P)
    (m : Vanishes u y (output (N u a) (N u q) (N u r)))
    (v : Vanishes u y (D (output (N u a) (N u q) (N u r)))) :
    ∃ x∈P,x≠0 ∧ D x=0 ∧ Vanishes u y x := by
  have b := h.moving i m (h.transfer l m v)
  push Not at b
  obtain ⟨x,hx,e⟩ := b
  have w := (fixedPart D P).inv_mem hx
  have nz : x≠0 := by rintro rfl;exact e (zero_mem _)
  have n : (x⁻¹)⁻¹∉place u y := by rwa [inv_inv]
  exact ⟨x⁻¹,w.1,inv_ne_zero nz,w.2,fall_mem h.py n (valuation h.py e)⟩

#print axioms Observation.moving
#print axioms Observation.transfer
#print axioms Observation.fixed
end
end SigmaBeam
