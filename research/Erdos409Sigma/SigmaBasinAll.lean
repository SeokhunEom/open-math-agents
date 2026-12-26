import SigmaCliffAll

/-! The credit bound when breadth is known for the pair of coordinates.
The first coordinate alone need not meet the breadth assumption. -/

namespace SigmaBasin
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
open SigmaChestnut (level)
open SigmaDune (base line_small small_base surface compare parameters Offers
  obtain_offer limited env)
variable {u : Ultrafilter ℕ} {V a q : ℕ → ℕ} {l : Tendsto V u atTop}
variable {J : Type} {X Y : J → U u} {P Q : Partial l}
variable {δ ε : ℝ}
variable {E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)}

lemma pos (l : Tendsto V u atTop) (ha : ∀ᶠ i in u,V i≤ a i ∧ a i< V i^6) :
    ∀ᶠ i in u,0< a i := by
  filter_upwards [l.eventually (eventually_gt_atTop 0),ha] with i t h
  exact t.trans_le h.1

lemma offer [Fintype J] (ha : ∀ᶠ i in u,V i≤ a i ∧ a i< V i^6) (g : level V (N u a)<1+ε)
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
  have z := SigmaCape.price l (SigmaDouble.nat_small (a:=a) (k:=6) l (ha.mono fun _ h => h.2.le))
    (ha.mono fun _ h => h.1)
  have w := SigmaSkerry.below z (lt_add_of_pos_right _ p)
  filter_upwards [b,w,pos l ha,y,m,eventually_all.mpr (fun j => away (ng j))]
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

lemma directions [Fintype J] (ha : ∀ᶠ i in u,V i≤ a i ∧ a i< V i^6) (g : level V (N u a)<1+ε)
    (p : ∀ᶠ i in u,0< q i) (b : ∀ᶠ i in u,q i< V i^6)
    (br : Broad u V (input a q)) (ax : SigmaTables.axes P Q (pair u a q))
    (ai : AlgebraicIndependent (lookup l plain) (pair u a q))
    (tx : ∀ j,IsAlgebraic (Surface l (pair u a q)) (X j))
    (nx : ∀ j,X j≠0) (ny : ∀ j,Y j≠0) (by₀ : ∀ j,Y j∈small (rate_top l))
    (eq : ∀ j,Q (X j)=Y j*X j/variableAt u q)
    (z : ∀ᶠ i in u,∃ t,ε*rate V i≤ t ∧ Admits X Y i t) : False := by
  have y := SigmaDouble.nat_small (k:=6) (a:=q) l (b.mono fun _ r => r.le)
  obtain ⟨δ,j,k,K,c,o⟩ := offer (l:=l) ha g p y by₀ ny z
  obtain ⟨S,f,i,x⟩ := parameters tx
  have bound : ∀ᶠ i in u,∀ j,input a q i j< V i^6 := by
    filter_upwards [ha,b] with i h k j
    cases j
    · exact k
    exact h.2
  rw [←SigmaDouble.coords_pair] at ai
  obtain ⟨v,t,h,d,e⟩ := SigmaDouble.selectRows ai br
    (SigmaDouble.small_labels l f i) bound c
  have w : Samples u v V a q S k K t := ⟨h,d,e⟩
  exact SigmaDune.exclude w (pos l ha) bound ax f i x nx ny eq j o

theorem closed_of (ha : ∀ᶠ i in u,V i≤ a i ∧ a i< V i^6)
    (hq : ∀ᶠ i in u,V i≤ q i ∧ q i< V i^6) (g : level V (N u a)<1+ε)
    (br : Broad u V (input a q)) (ind : AlgebraicIndependent (constants l) (pair u a q))
    (i : E≤ base l a) : ¬Credit l E (N u q) ε := by
  intro r
  have lim := SigmaDouble.nat_small (a:=a) (k:=6) l (ha.mono fun _ h => h.2.le)
  obtain ⟨y,n,_,D,f,d,w⟩ := r
  have ai : AlgebraicIndependent (lookup l plain) (pair u a q) := by
    apply SigmaTables.arbitrary (l:=l) ind
    intro j
    cases j
    · exact y
    exact lim
  have ai₀ : AlgebraicIndependent (SigmaTables.localField l plain) (pair u a q) := ai
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist
    (ai₀.restrictScalars (algebraMap (constants l) (SigmaTables.localField l plain)).injective)
  obtain ⟨X,k,m,t,v⟩ := w
  refine directions ha g (pos l hq) (hq.mono fun _ h => h.2) br ax ai (X:=X) (Y:=fun j => ld D (X j))
    (fun j => surface i (k j)) m t ?_ (fun j => compare ax i f d n (k j) (m j)) v
  exact fun j => line_small (l:=l) (fun _ h => small_base lim (i h))
    y (div_mem (stable f d (k j)) (k j))

#print axioms pos
#print axioms offer
#print axioms directions
#print axioms closed_of

end
end SigmaBasin

