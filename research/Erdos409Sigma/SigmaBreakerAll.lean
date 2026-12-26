import SigmaFrithAll

/-! Credit over one broad argument with arbitrary logarithmic height below six.
The shift in SigmaDune costs log(a) - log(M).  Allowing the selected band
to absorb arbitrarily small errors leaves exactly level(a) - 1 as the
upper bound on the available credit. -/

namespace SigmaBreaker
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog
open scoped Classical Topology
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top lookup)
open SigmaDouble (Band Rule Samples)
open SigmaVolumeTest (away)
open SigmaTables (Partial Surface constants input plain Broad)
open SigmaGenericPair (variableAt pair)
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaIncline (Admits)
open SigmaRank (ld)
open SigmaQuota (stable Earns)
open SigmaReef (Credit)
open SigmaWalnut (Stock)
open SigmaChestnut (level)
open SigmaDune (base line_small small_base surface compare parameters Offers
  obtain_offer limited env)
variable {u : Ultrafilter ℕ} {V a q : ℕ → ℕ} {l : Tendsto V u atTop}
variable {J : Type} {X Y : J → U u} {P Q : Partial l}
variable {δ ε : ℝ}
variable {E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}

lemma cost (s : Stock l a) (h : 0<δ) :
    ∀ᶠ i in u,log (a i) ≤ (level V (N u a)+δ)*rate V i := by
  have w := (SigmaChestnut.argument s).eventually
    (gt_mem_nhds (show level V (N u a)<level V (N u a)+δ from lt_add_of_pos_right _ h))
  filter_upwards [w,(rate_top l).eventually (eventually_gt_atTop 0)] with i p e
  exact ((div_lt_iff₀ e).mp p).le

lemma offer [Fintype J] (s : Stock l a) (g : level V (N u a)<1+ε)
    (y : ∀ᶠ i in u,0< q i) (bq : N u q∈small (rate_top l))
    (t : ∀ j,Y j∈small (rate_top l)) (ng : ∀ j,Y j≠0)
    (m : ∀ᶠ i in u,∃ r,ε*rate V i≤ r ∧ Admits X Y i r) :
    ∃ δ : ℝ,0<δ ∧ ∃ k K,Rule k K ∧
      ∀ᶠ i in u,∀ M,Band (V i) k K M →
        Offers M (a i) (q i) (fun j => (X j).rep i) (fun j => (Y j).rep i) (δ*rate V i) := by
  let δ := (1+ε-level V (N u a))/4
  have p : 0<δ := div_pos (sub_pos.mpr g) (by norm_num)
  obtain ⟨k,K,r,h,b⟩ := (limited l y bq t).find l p
  refine ⟨δ,p,k,K,r,?_⟩
  filter_upwards [b,cost s p,s.pos,y,m,eventually_all.mpr (fun j => away (ng j))]
    with i x v z w j c
  intro M d
  obtain ⟨R,r₀,P,L,H⟩ := j
  refine obtain_offer (Nat.zero_lt_of_lt d.pos) z w c L H ?_
  have u₀ := x M d
  have f := d.close h
  unfold env at u₀
  unfold rate at *
  unfold δ at v u₀ f ⊢
  linarith only [r₀,v,u₀,f]

lemma free (s : Stock l a) (f : variableAt u q∉base l a) :
    AlgebraicIndependent (constants l) (pair u a q) := by
  let z := Sum.elim (fun _ : Unit => variableAt u a) (fun _ : Unit => variableAt u q)
  have i : AlgebraicIndependent (constants l) z := by
    apply ai_sum_iff.mpr
    rw [Set.range_const,algebraicIndependent_unique_type_iff,algebraicIndependent_unique_type_iff]
    exact ⟨s.transcendental,fun h => f (mem_acl.mpr h)⟩
  let e := fun b : Bool => if b then (Sum.inl () : Unit ⊕ Unit) else Sum.inr ()
  have inj : Function.Injective e := by intro b c;cases b <;> cases c <;> simp [e]
  convert! i.comp e inj using 1
  funext j
  cases j <;> rfl

lemma spread (s : Stock l a) (q : ℕ → ℕ) : Broad u V (input a q) := by
  intro k Z b
  have h := s.broad k (fun n => (Z n).image (fun x => x true)) (b.mono fun n r =>
    (Nat.pow_le_pow_left card_image_le _).trans r)
  filter_upwards [h] with i p r
  exact p (mem_image.mpr ⟨_,r,rfl⟩)


lemma directions [Fintype J] (s : Stock l a) (g : level V (N u a)<1+ε)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< V i^6)
    (ax : SigmaTables.axes P Q (pair u a q))
    (ai : AlgebraicIndependent (lookup l plain) (pair u a q))
    (tx : ∀ j,IsAlgebraic (Surface l (pair u a q)) (X j))
    (nx : ∀ j,X j≠0) (ny : ∀ j,Y j≠0) (by₀ : ∀ j,Y j∈small (rate_top l))
    (eq : ∀ j,Q (X j)=Y j*X j/variableAt u q)
    (z : ∀ᶠ i in u,∃ t,ε*rate V i≤ t ∧ Admits X Y i t) : False := by
  have y := SigmaDouble.nat_small (k:=6) (a:=q) l (b.mono fun _ r => r.le)
  obtain ⟨δ,j,k,K,c,o⟩ := offer s g p y by₀ ny z
  obtain ⟨S,f,i,x⟩ := parameters tx
  have bound : ∀ᶠ i in u,∀ j,input a q i j< V i^6 := by
    filter_upwards [s.range,b] with i h k j
    cases j
    · exact k
    exact h
  rw [←SigmaDouble.coords_pair] at ai
  obtain ⟨v,t,h,d,e⟩ := SigmaDouble.selectRows ai (spread s q)
    (SigmaDouble.small_labels l f i) bound c
  have w : Samples u v V a q S k K t := ⟨h,d,e⟩
  exact SigmaDune.exclude w s.pos bound ax f i x nx ny eq j o

theorem capture (s : Stock l a) (g : level V (N u a)<1+ε)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< V i^6)
    (i : E≤ base l a) (r : Credit l E (N u q) ε) : N u q∈base l a := by
  by_contra h
  obtain ⟨y,n,_,D,f,d,w⟩ := r
  have ai : AlgebraicIndependent (lookup l plain) (pair u a q) := by
    apply SigmaTables.arbitrary (l:=l) (free s h)
    intro j
    cases j
    · exact y
    exact SigmaChestnut.finite s
  have ai₀ : AlgebraicIndependent (SigmaTables.localField l plain) (pair u a q) := ai
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist
    (ai₀.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective)
  obtain ⟨X,k,m,t,v⟩ := w
  refine directions s g p b ax ai (X:=X) (Y:=fun j => ld D (X j))
    (fun j => surface i (k j)) m t ?_ (fun j => compare ax i f d n (k j) (m j)) v
  exact fun j => line_small (l:=l) (fun _ h => small_base (SigmaChestnut.finite s) (i h))
    y (div_mem (stable f d (k j)) (k j))

theorem closed_of (s : Stock l a) (g : level V (N u a)<1+ε)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< V i^6) :
    ¬Credit l (base l a) (N u q) ε := by
  intro r
  have m := capture s g p b le_rfl r
  obtain ⟨_,n,_,_,f,d,_⟩ := r
  exact n (d.symm.trans (f _ m))

theorem closed (s : Stock l a) (g : level V (N u a)<6/5)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< V i^6) :
    ¬Credit l (base l a) (N u q) 1 :=
  closed_of s (by linarith only [g]) p b

#print axioms cost
#print axioms offer
#print axioms free
#print axioms spread
#print axioms directions
#print axioms capture
#print axioms closed_of
#print axioms closed

end
end SigmaBreaker

