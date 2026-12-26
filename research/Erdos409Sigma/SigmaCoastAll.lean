import SigmaCapeAll
import SigmaShoalAll

/-! Below the sixth power one projected shifted input forces all three primes onto a common algebraic curve. -/

/- Translate the natural sixth-power saving into a strict real exponent. -/

namespace SigmaCoast
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : U u → U u} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaWren (square orders)
open SigmaEcho (residue pass either)
open SigmaSycamore (pair)
open SigmaJasmine (Site)
open SigmaChestnut (level)
open SigmaCape (Price account)
open SigmaEstuary (Packet Sized)
open SigmaBracketBound (baseField)
variable {d : ℕ} {A : ℕ → ℕ}
open scoped Topology

lemma small_size (l : Tendsto M u atTop) (h : Sized 8 u M a) :
    N u a∈small (rate_top l) := by
  apply mem_bddHeight.mpr
  refine ⟨((8:ℕ):ℝ)+1+1,?_⟩
  filter_upwards [(h.short l).height 1 zero_lt_one] with i b
  rw [add_mul,one_mul]
  linarith only [b]

lemma strict (l : Tendsto M u atTop) (h : N u A∈small (rate_top l))
    (p : 0< d) (lo : ∀ᶠ i in u,0< A i)
    (cap : ∀ᶠ i in u,A i^(2*d) ≤ M i^(12*d-1)) :
    level M (N u A) < 6 := by
  have n : N u A≠0 := mk_ne_zero.mpr (lo.mono fun _ p => Nat.cast_ne_zero.mpr p.ne')
  have v : 0<((2*d:ℕ):ℝ) := by positivity
  have k : level M (N u A) ≤ ((12*d-1:ℕ):ℝ)/((2*d:ℕ):ℝ) := by
    apply le_of_tendsto (SigmaChestnut.limit (l:=l) h n)
    filter_upwards [(rate_top l).eventually (eventually_gt_atTop 0),lo,cap,
      eventually_rep_mk u (fun i => (A i:ℚ))] with i g e b z
    have w := Real.log_le_log (show 0<((A i^(2*d):ℕ):ℝ) by positivity)
      (show ((A i^(2*d):ℕ):ℝ) ≤ ((M i^(12*d-1):ℕ):ℝ) by exact_mod_cast b)
    rw [SigmaChestnut.index,show (N u A).rep i=(A i:ℚ) from z,Rat.cast_natCast,
      div_le_div_iff₀ g v,mul_comm]
    simpa only [Nat.cast_pow,Real.log_pow,rate] using w
  apply k.trans_lt
  rw [div_lt_iff₀ v,Nat.cast_sub (by omega : 1≤12*d)]
  push_cast
  linarith

#print axioms small_size
#print axioms strict

end
end SigmaCoast

/- Derive all three coordinate bounds and algebraic dependence over the negligible-height field. -/

namespace SigmaCoast
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H F : Subfield (U u)}
variable {D : U u → U u} {ε C : ℝ}
open SigmaLookup (Base)
open SigmaEcho (localRing Short band price Operates Motion)
open SigmaContact (Flow ShortOrder)
variable {K : Subring (U u)} {k : ℕ}
open SigmaWren (square orders)
open SigmaEcho (residue pass either)
open SigmaSycamore (pair)
open SigmaJasmine (Site)
open SigmaChestnut (level)
open SigmaCape (Price account)
open SigmaEstuary (Packet Sized)
open SigmaBracketBound (baseField)
variable {d : ℕ} {A : ℕ → ℕ}
open scoped Topology

structure Bounded (l : Tendsto M u atTop) (a q r : ℕ → ℕ) : Prop where
  pa : Price l (N u a)
  pq : Price l (N u q)
  pr : Price l (N u r)
  ca : level M (N u a)<2
  cq : level M (N u q)<2
  cr : level M (N u r)<2

lemma bounded (l : Tendsto M u atTop) (g : Packet 8 u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (p : 0< d) (cap : ∀ᶠ i in u,(a i*(q i*r i)^2)^(2*d) ≤ M i^(12*d-1)) :
    Bounded l a q r := by
  have ga := SigmaCape.price l (small_size l g.ba) g.lower
  have gq := SigmaCape.price l (small_size l g.bq) mq
  have gr := SigmaCape.price l (small_size l g.br) mr
  let A := fun i => a i*(q i*r i)^2
  have e : N u A = source (N u a) (N u q) (N u r) := by
    unfold A source
    rw [N_mul,SigmaWake.N_pow,N_mul]
  have b : N u A∈small (rate_top l) := by
    rw [e]
    exact mul_mem ga.small (pow_mem (mul_mem gq.small gr.small) _)
  have lo : ∀ᶠ i in u,0< A i := by
    filter_upwards [l.eventually (eventually_gt_atTop 0),g.lower,mq,mr] with i h c k m
    exact mul_pos (h.trans_le c) (pow_pos (mul_pos (h.trans_le k) (h.trans_le m)) _)
  have v := strict l b p lo cap
  rw [e,account ga gq gr] at v
  exact ⟨ga,gq,gr,by linarith [gq.large,gr.large],by linarith [ga.large,gr.large],
    by linarith [ga.large,gq.large]⟩

theorem dependent (l : Tendsto M u atTop) (g : Packet 8 u M a q r y)
    (mq : ∀ᶠ i in u,M i≤ q i) (mr : ∀ᶠ i in u,M i≤ r i)
    (t : Bounded l a q r) (n : x≠0) (o : square u a q r y)
    (m : Motion H D x a q r y) (le : F≤ Base l) (sub : F≤ H) (s : x∈F)
    (d : Operates F (localRing H y) D) :
    ¬ AlgebraicIndependent (baseField l) (pair (source (N u a) (N u q) (N u r)) (N u q)) := by
  intro j
  let _ : Algebra F (baseField l) :=
    (F.subtype.codRestrict (baseField l) (fun x => le x.property)).toAlgebra
  have : IsScalarTower F (baseField l) (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact SigmaCape.conflict l g mq mr t.pa t.pq t.pr t.ca t.cq t.cr n o m le sub s d
    (j.restrictScalars (algebraMap F (baseField l)).injective)

#print axioms bounded
#print axioms dependent

end
end SigmaCoast

/- A vanishing sequence of transverse costs forces a dependent pair in the iterated ultrafilter. -/

namespace SigmaCoast
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaEcho (repeated)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
variable {d : ℕ}

theorem vanishing (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (g : ∀ᶠ i in v,Packet 8 u M (a i) (q i) (r i) (y i))
    (mq : ∀ᶠ i in v,∀ᶠ j in u,M j≤ q i j) (mr : ∀ᶠ i in v,∀ᶠ j in u,M j≤ r i j)
    (p : 0< d) (cap : ∀ᶠ i in v,∀ᶠ j in u,(a i j*(q i j*r i j)^2)^(2*d)≤ M j^(12*d-1))
    (n : ∀ᶠ i in v,s i≠0) (o : ∀ᶠ i in v,square u (a i) (q i) (r i) (y i))
    (m : ∀ᶠ i in v,Motion (G i) (D i) (s i) (a i) (q i) (r i) (y i))
    (c : ∀ᶠ i in v,Control M (ε i) (G i) (D i))
    (b : ∀ᶠ i in v,Low u M (ε i) (s i)) :
    let U₀ := together v u
    Bounded (tends v l) (join a) (join q) (join r) ∧
    ¬AlgebraicIndependent (baseField (tends v l))
      (pair (source (N U₀ (join a)) (N U₀ (join q)) (N U₀ (join r))) (N U₀ (join q))) := by
  dsimp only
  have t := SigmaEcho.top v l p₀
  have w := motion m
  have i := below (tends v l) t (negligible l h)
  have op := Operates.of_motion w (action_add v D) (action_mul v D)
    (fun _ a z => controlled t c a z)
  have z : combine v u s∈small t :=
    (within t).mpr ⟨1,by simpa only [one_mul,Low] using b⟩
  have q₀ := SigmaWren.lower mq
  have r₀ := SigmaWren.lower mr
  have e := bounded (tends v l) (packets g) q₀ r₀ p
    (by apply often.mpr;simpa only [repeated,joined] using cap)
  exact ⟨e,dependent (tends v l) (packets g) q₀ r₀ e (neq.mpr n) (mix o) w
    (F:=family v G ⊓ small t) (inf_le_right.trans i) inf_le_left ⟨w.ms,z⟩ op⟩

#print axioms vanishing

end
end SigmaCoast

/- Obtain controlled motions with either prime as the moving coordinate. -/

namespace SigmaCoast
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}
open SigmaQuota (line slope Wins exchange moves monomial)
open SigmaEcho (Motion Control Low)
open SigmaEstuary (Packet spanCost)
open SigmaLagoon (Universal)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {P : ℕ → ℕ} {C : ℝ}
open SigmaFrith (Rare Drift)
open SigmaWren (square)
open SigmaPlace (prime_nz nat_place)

lemma flip (w : Rare u x V P a q R F b) : Rare u x V P a R q F b := by
  refine ⟨w.spread,?_,?_,w.step,w.cap⟩
  · exact w.split.mono fun _ j =>
      ⟨j.1.swap,j.2.1,j.2.2.1,j.2.2.2.2,j.2.2.2.1⟩
  exact w.input.mono fun _ j => by rw [j,mul_comm (q _) (R _)]

lemma back (j : Fresh J a q R) : Fresh J a R q := by
  refine ⟨?_,?_,j.fr,j.fa,j.fq⟩
  · simpa only [SigmaContact.source,mul_comm (N u q) (N u R)] using j.input
  rw [exchange (x:=N u q) j.partner j.fr]
  exact SigmaQuota.enters _ _

structure Moving (l : Tendsto V u atTop) (ε : ℝ) (a q R F : ℕ → ℕ) : Prop where
  packet : Packet 8 u V a q R F
  left : ∀ᶠ i in u,V i≤ q i
  right : ∀ᶠ i in u,V i≤ R i
  sq : square u a q R F
  moves : ∃ (H : Subfield (U u)) (D : Derivation ℚ (U u) (U u)) (z : U u),
    z≠0 ∧ Motion H D z a q R F ∧ Control V ε H D ∧ Low u V ε z

lemma moving (w : Rare u x V P a q R F b) (h : End l ε J) (k : Fresh J a q R)
    (j : Universal 8 u V C) (p : 0<ε) (e : ε<1) :
    Moving l ε a q R F := by
  have t : Triples u 8 V q a R F b := w.split.mono fun _ z => z.1
  have g := SigmaLagoon.step t
  obtain ⟨⟨D,m⟩,_⟩ := w.drift h k j p e
  refine ⟨SigmaLagoon.packet g (w.split.mono fun _ z => z.2.1.le) (SigmaLagoon.cap t),
    t.mono fun _ v => v.low.le,t.mono fun _ v => v.lowq.le,?_,_,D,slope D R,?_,
    m.motion,m.control,m.low⟩
  · unfold square
    rw [g.eq,mul_div_cancel_right₀ _ (pow_ne_zero _ (show N u F ≠ 0 from prime_nz g.py))]
    exact nat_place ..
  intro u₀
  exact m.active (by rw [u₀,map_zero])

#print axioms flip
#print axioms back
#print axioms moving

end
end SigmaCoast

/- Extract an algebraically dependent pair without choosing the family of derivations in advance. -/

namespace SigmaCoast
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaEcho (repeated)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
variable {d : ℕ}

theorem row_limit (l : Tendsto M u atTop) (h : Tendsto ε v (nhds 0)) (p₀ : ∀ i,0<ε i)
    (p : 0< d) (cap : ∀ᶠ i in v,∀ᶠ j in u,(a i j*(q i j*r i j)^2)^(2*d)≤ M j^(12*d-1))
    (w : ∀ i,Moving l (ε i) (a i) (q i) (r i) (y i)) :
    let U₀ := together v u
    Bounded (tends v l) (join a) (join q) (join r) ∧
    ¬AlgebraicIndependent (baseField (tends v l))
      (pair (source (N U₀ (join a)) (N U₀ (join q)) (N U₀ (join r))) (N U₀ (join q))) := by
  choose H₀ D₀ s₀ n m c b using fun i => (w i).moves
  exact vanishing l h p₀ (.of_forall fun i => (w i).packet) (.of_forall fun i => (w i).left)
    (.of_forall fun i => (w i).right) p cap (.of_forall n)
    (.of_forall fun i => (w i).sq) (.of_forall m) (.of_forall c) (.of_forall b)

#print axioms row_limit

end
end SigmaCoast

/- A transcendental input and dependence of each pair put the whole triple in one algebraic closure. -/

namespace SigmaCoast
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ → Prop}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog hiding source
open SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaSail (Sample Run)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaEcho (repeated)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
variable {d : ℕ}

lemma along (v : SigmaWalnut.Stock l X) (w : N u π∉(axis l X).acl)
    (z : Bool → U u) (g : z true=N u X) (r : z false=N u π) :
    AlgebraicIndependent (baseField l) z := by
  let F := baseField l
  let E := axis l X
  let _ : Algebra F E := (inclusion (axis_lower l X)).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => z true) :=
    algebraicIndependent_unique_type_iff.mpr (g.symm ▸ SigmaPoplar.independent v)
  have y₀ : AlgebraicIndependent E (fun _ : Unit => z false) :=
    algebraicIndependent_unique_type_iff.mpr (r.symm ▸ fun a => w (mem_acl.mpr a))
  obtain ⟨P,h⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have e : Q (z true)=0 := by
    rw [g]
    exact D.map_algebraMap ⟨_,axis_mem l X⟩
  have j : Q (z false)=1 := k ()
  have f : P (z true)=1 := h ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v true • P+(v false-v true*P (z false)) • Q,?_⟩
  intro i
  cases i <;> simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,e,j,f] <;> ring

lemma belongs (v : SigmaWalnut.Stock l X) (a q r : ℕ → ℕ)
    (g : N u X=source (N u a) (N u q) (N u r))
    (d : ¬AlgebraicIndependent (baseField l)
        (pair (source (N u a) (N u q) (N u r)) (N u q))) :
    N u q∈(axis l X).acl :=
  Classical.byContradiction fun w => d (along v w _ g.symm rfl)

lemma third (v : SigmaWalnut.Stock l X) (a q r : ℕ → ℕ)
    (g : N u X=source (N u a) (N u q) (N u r))
    (e : N u q∈(axis l X).acl) (f : N u r∈(axis l X).acl) :
    N u a∈(axis l X).acl := by
  have k := SigmaChestnut.nonzero v
  rw [g,source] at k
  have h := le_acl _ (axis_mem l X)
  rw [g,source] at h
  have c := div_mem h (pow_mem (mul_mem e f) 2)
  rwa [mul_div_cancel_right₀ _ (right_ne_zero_of_mul k)] at c

#print axioms along
#print axioms belongs
#print axioms third

end
end SigmaCoast

/- Keep track of the actual scale map and the potentially varying subpower offset. -/

namespace SigmaCoast
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A : ℕ → ℕ}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog hiding source
open SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaMarsh (Sample)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaEcho (repeated)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
variable {d : ℕ}
open SigmaRange (Dash)
open SigmaWalnut (Stock)
open SigmaIris (current)
variable {p₀ b q₀ r₀ H₀ K : ℕ → ℕ}

structure Cross (u v : Ultrafilter ℕ) (M V π m : ℕ → ℕ) : Prop where
  top : Tendsto π v u
  equal : M ∘ π=V
  tiny : Dash v V m

lemma Cross.roll {g f : ℕ → ℕ → ℕ} {w : Ultrafilter ℕ}
    (e : ∀ i,Cross u v M V (g i) (f i)) :
    Cross u (together w v) M (repeated V) (join g) (join f) := by
  constructor
  · intro s h
    apply often.mpr
    exact .of_forall fun i => by simpa only [Set.mem_preimage,joined] using! (e i).top.eventually h
  · funext i
    exact congrFun (e (Nat.unpair i).1).equal (Nat.unpair i).2
  · intro d
    apply often.mpr
    simp only [joined,repeated]
    exact .of_forall fun i => (e i).tiny d

lemma Cross.wide {m : ℕ → ℕ} (s : Sample u X M H₀ K p₀)
    (e : Cross u v M V π m) :
    SigmaTables.Broad v V (fun i => X (p₀ (π i) + m i)) := by
  obtain ⟨h,rfl,g⟩ := e
  intro k T t
  by_contra z
  have a := Ultrafilter.eventually_not.mpr z
  have b : ∀ᶠ i in v,X (p₀ (π i)+m i) ∈ T (M (π i)) := a.mono fun _ j => not_not.mp j
  let P n i := (m i)^n≤ M (π i) ∧ X (p₀ (π i)+m i)∈T (M (π i))
  have r : ∀ n,∀ᶠ i in v,P n i := fun n => (g n).and b
  obtain ⟨f,l,j⟩ := SigmaMyrtle.section_of (π:=π) (M:=M) (A:=P) (s.top.comp h) r
  have eq : v.map π=u := SigmaDahlia.project h
  rw [eq] at l j
  have u₀ : Dash u M (m ∘ f) := by
    intro n
    filter_upwards [j n,l] with i c d
    simpa only [Function.comp_apply,d] using c.1
  obtain ⟨i,w,d,l⟩ := ((SigmaFrith.wide s u₀ k T t).and ((j 0).and l)).exists
  apply w
  simpa only [current,Function.comp_apply,l] using d.2

#print axioms Cross.roll
#print axioms Cross.wide

end
end SigmaCoast

/- Simultaneous algebraic recovery at a broad projected input below the sixth power. -/

namespace SigmaCoast
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {π M : ℕ → ℕ} {A m Y W Z J₀ : ℕ → ℕ}
open OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith
open SigmaUltralog hiding source
open SigmaVojta
open SigmaLookup (rate rate_top Base)
open SigmaBracketBound (baseField)
variable {v : Ultrafilter ℕ} {I J : Type} {l : Tendsto M u atTop}
variable {x : I → ℕ → ℚ}
variable {V : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
open IntermediateField
open SigmaMarsh (Sample)
open SigmaPoplar (axis axis_mem axis_lower large_sample At)
open SigmaBay (origin)
variable {X : ℕ → ℕ} {H B p a q r y : ℕ → ℕ → ℕ}
open SigmaGaps (first pos)
open SigmaDense (Full)
open SigmaEcho (together join joined often tends)
variable {D : ℕ → Derivation ℚ (U u) (U u)} {G : ℕ → Subfield (U u)}
variable {s : ℕ → U u} {ε : ℕ → ℝ}
open SigmaEcho (Motion Operates Data Control Low scale within family action combine action_at
  log_rate neq compare split below motion negligible controlled action_add action_mul data dwindles)
open SigmaWren (square mix)
open scoped Topology


open SigmaEcho (repeated)
open SigmaEstuary (Packet packets)
open SigmaContact (source)
open SigmaSycamore (pair)
variable {d : ℕ}
open SigmaRange (Dash)
open SigmaWalnut (Stock)
open SigmaIris (current)
variable {p₀ b q₀ r₀ H₀ K : ℕ → ℕ}
variable {L : Tendsto V v atTop}
open SigmaFrith (Split)
open SigmaChestnut (level value)
open SigmaDenominators (regular nat_mem)
open Polynomial
open SigmaTables (Broad)

structure Points (l : Tendsto M u atTop) (X A q₀ r₀ : ℕ → ℕ) : Prop where
  stock : Stock l X
  high : Bounded l A q₀ r₀
  eq : N u X=source (N u A) (N u q₀) (N u r₀)
  ma : N u A∈(axis l X).acl
  mq : N u q₀∈(axis l X).acl
  mr : N u r₀∈(axis l X).acl
  size : level M (N u X)<6

lemma stock (l : Tendsto M u atTop) (g : Broad u M X)
    (e : ∀ᶠ i in u,X i=A i*(q₀ i*r₀ i)^2) (lo : ∀ᶠ i in u,M i≤ A i)
    (mq : ∀ᶠ i in u,M i≤ q₀ i) (mr : ∀ᶠ i in u,M i≤ r₀ i)
    (p : 0< d) (cap : ∀ᶠ i in u,X i^(2*d) ≤ M i^(12*d-1)) : Stock l X := by
  refine ⟨?_,?_,g⟩
  · filter_upwards [l.eventually (eventually_gt_atTop 0),e,lo,mq,mr] with i v k h y z
    rw [k]
    exact h.trans (Nat.le_mul_of_pos_right _ (pow_pos (mul_pos (v.trans_le y) (v.trans_le z)) _))
  filter_upwards [l.eventually (eventually_gt_atTop 1),cap] with i v k
  apply lt_of_not_ge
  intro h
  have t := (Nat.pow_le_pow_left h (2*d)).trans k
  rw [←pow_mul] at t
  exact t.not_gt (Nat.pow_lt_pow_right v (by omega))

theorem points (l : Tendsto M u atTop) (w : Broad (together v u) (repeated M) X)
    (h : Tendsto ε v (nhds 0)) (p₁ : ∀ i,0<ε i) (p : 0< d)
    (eq : ∀ᶠ j in together v u,X j=join a j*(join q j*join r j)^2)
    (cap : ∀ᶠ j in together v u,X j^(2*d)≤ repeated M j^(12*d-1))
    (b : ∀ i,Moving l (ε i) (a i) (q i) (r i) (y i))
    (c : ∀ i,Moving l (ε i) (a i) (r i) (q i) (y i)) :
    Points (tends v l) X (join a) (join q) (join r) := by
  have z : ∀ᶠ j in together v u,(join a j*(join q j*join r j)^2)^(2*d)≤ repeated M j^(12*d-1) :=
    (eq.and cap).mono fun _ t => t.1 ▸ t.2
  have f : ∀ᶠ i in v,∀ᶠ j in u,(a i j*(q i j*r i j)^2)^(2*d)≤ M j^(12*d-1) := by
    simpa only [repeated,joined] using often.mp z
  have lo := (packets (v:=v) (.of_forall fun i => (b i).packet)).lower
  have mq := SigmaWren.lower (v:=v) (.of_forall fun i => (b i).left)
  have mr := SigmaWren.lower (v:=v) (.of_forall fun i => (b i).right)
  have g := stock (tends v l) w eq lo mq mr p cap
  have ee : N (together v u) X=source (N _ (join a)) (N _ (join q)) (N _ (join r)) := by
    rw [N_eq eq,N_mul,SigmaWake.N_pow,N_mul]
    rfl
  obtain ⟨d₀,cq⟩ := row_limit l h p₁ p f b
  have cr := (row_limit (q:=r) (r:=q) l h p₁ p (f.mono fun _ k => k.mono fun _ k => by rwa [mul_comm (r _ _) (q _ _)]) c).2
  have q₁ := belongs g _ _ _ ee cq
  have r₁ := belongs g (join a) (join r) (join q)
    (by simpa only [source,mul_comm (N _ (join r)) (N _ (join q))] using ee) cr
  exact ⟨g,d₀,ee,third g _ _ _ ee q₁ r₁,q₁,r₁,strict (tends v l)
    (SigmaChestnut.finite g) p g.pos cap⟩

#print axioms stock
#print axioms points

end
end SigmaCoast

/- Keep the index projection when obtaining a pair of simultaneous motions. -/

namespace SigmaCoast
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}
open SigmaQuota (line slope Wins exchange moves monomial)
open SigmaEcho (Motion Control Low)
open SigmaEstuary (Packet spanCost)
open SigmaLagoon (Universal)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {P : ℕ → ℕ} {C : ℝ}
open SigmaFrith (Rare Drift)
open SigmaWren (square)
open SigmaPlace (prime_nz nat_place)
open SigmaEcho (join together repeated tends joined often)
open scoped Topology

lemma select (s : Sample u x V H K p) (w : Bundle s.top x p f y D v t)
    (d₀ : ∀ i,x (K i+V i+H i)^(2*d)≤ V i^(12*d-1))
    (j : Universal 8 v (V ∘ first t) C) (p₁ : 0<ε) (p₂ : ε<1) :
    let W := V ∘ first t
    let l := s.top.comp w.samples.head
    ∃ g m a q R F b : ℕ → ℕ,Cross u v V W g m ∧
      Rare v x W (fun i => p (g i)+m i) a q R F b ∧
      (∀ᶠ i in v,x (p (g i)+m i)^(2*d)≤ W i^(12*d-1)) ∧
      Moving l ε a q R F ∧ Moving l ε a R q F := by
  obtain ⟨o,i,E,a,q,R,F,b,h,z,k⟩ := SigmaFrith.scarce s w p₁ p₂.le
  have d₁ := w.samples.projects o
  have e : V ∘ index t o=V ∘ first t := funext (w.samples.scale o)
  have r : Dash v (V ∘ first t) ((f i).val ∘ index t o) := by
    rw [←e]
    exact fun n => d₁.eventually ((f i).property n)
  exact ⟨_,_,a,q,R,F,b,⟨d₁,e,r⟩,z,SigmaShoal.shift s d₀ (m:=(f i).val) (f i).property d₁ e,
    moving z h k j p₁ p₂,moving (flip z) h (back k) j p₁ p₂⟩

lemma prices :
    ∃ ε : ℕ → ℝ,Tendsto ε (hyperfilter ℕ) (nhds 0) ∧ ∀ i,0<ε i ∧ ε i<1 := by
  let ε := fun i : ℕ => 1/((i:ℝ)+2)
  have k : ∀ i,0<ε i ∧ ε i<1 := fun i =>
    ⟨by unfold ε;positivity,(div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) i])⟩
  refine ⟨_,SigmaEstuary.shrinks (width:=1) (fun i => (k i).1) ?_,k⟩
  intro i
  unfold ε
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity)]
  norm_num
  linarith [Nat.cast_nonneg (α:=ℝ) i]

#print axioms select
#print axioms prices

end
end SigmaCoast

/- The missed transition can be chosen on a common algebraic curve in a projection of the original sample. -/

namespace SigmaCoast
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaSail (Shape All)
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl)
open IntermediateField hiding normal
open SigmaQuint (Offset)
open SigmaIris (current after outputs seed)
open SigmaBay (origin)
open SigmaLotus (Narrow)
variable {u : Ultrafilter ℕ} {V H K p x m : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T S : Set (U u)}
open SigmaTables (constants plain)
open SigmaTri (field)
open SigmaIris (level Scale)
open SigmaPeony (part)
variable {A B : ℕ → ℕ} {j : Offset u V} {k d : ℕ}
variable {z r : U u}


open SigmaDahlia (Capture Sequence history)
open SigmaRoute (power)
variable {f : ℕ → Offset u V} {y : ℕ → ℕ → ℕ} {D : ℕ → Set (U u)}
open SigmaMarsh (Sample)
open SigmaPeony (Data Rows)
open SigmaTri (Choice index first)
open SigmaCopies (pull pull_at)
variable {v : Ultrafilter ℕ} {t : ℕ → SigmaTri.Sample}
variable {W a b g : ℕ → ℕ}
variable {E : IntermediateField ℚ (U v)} {L : Tendsto W v atTop}
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaSequence (Fuel zero_fuel)
open SigmaOrchid (End)
open SigmaZinnia (finite copies dimension)
open SigmaDahlia (transport)
variable {β γ ε : ℝ}
open SigmaSounding (Bundle Covers shapes)
open SigmaReef (Triples Single Full)
open SigmaFerry (Fresh)
open SigmaSail (Power All)
open SigmaCargo (normal one)
variable {M q r₀ X Y R Q F G : ℕ → ℕ} {J : IntermediateField ℚ (U u)}
open SigmaQuota (slope Wins exchange moves monomial)
open SigmaEcho (Motion Control Low)
open SigmaEstuary (Packet spanCost)
open SigmaLagoon (Universal)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {P : ℕ → ℕ} {C : ℝ}
open SigmaFrith (Rare Drift)
open SigmaWren (square)
open SigmaPlace (prime_nz nat_place)
open SigmaEcho (join together repeated tends joined often)
open scoped Topology

theorem line (s : Sample u x V H K p) (dp : 0< d)
    (d₀ : ∀ i,x (K i+V i+H i)^(2*d)≤ V i^(12*d-1)) :
    ∃ (v : Ultrafilter ℕ) (M π m a q r y b : ℕ → ℕ) (l : Tendsto M v atTop),
      Cross u v V M π m ∧
      Points l (fun i => x (p (π i)+m i)) a q r ∧
      Rare v x M (fun i => p (π i)+m i) a q r y b ∧
      (∀ᶠ i in v,x (p (π i)+m i)^(2*d)≤ M i^(12*d-1)) := by
  obtain ⟨f,z,T,v,t,w⟩ := SigmaSounding.bundle s
  let L := s.top.comp w.samples.head
  obtain ⟨C,j⟩ := SigmaLagoon.universal 8 L
  obtain ⟨ε,h,e⟩ := prices
  choose π m a q r y b g k c i o using fun n => select s w d₀ j (e n).1 (e n).2
  let v₀ := hyperfilter ℕ
  let p₀ := fun i => p (join π i)+join m i
  let M₀ := repeated (V ∘ first t)
  let u₀ := together v₀ v
  have z := Cross.roll (w:=v₀) g
  have b₀ := z.wide s
  have input : ∀ᶠ j in u₀,origin x p₀ j=join a j*(join q j*join r j)^2 := by
    apply often.mpr
    simp only [origin,p₀,joined]
    exact .of_forall fun n => (k n).input
  have cap : ∀ᶠ j in u₀,x (p₀ j)^(2*d)≤ M₀ j^(12*d-1) := by
    apply often.mpr
    simp only [p₀,M₀,repeated,joined]
    exact .of_forall c
  refine ⟨u₀,M₀,join π,join m,join a,join q,join r,join y,join b,tends v₀ L,z,
    points L b₀ h (fun n => (e n).1) dp input cap i o,⟨b₀,?_,input,?_,?_⟩,cap⟩
  · apply often.mpr
    simp only [M₀,repeated,joined]
    exact .of_forall fun n => (k n).split
  · apply often.mpr
    simp only [joined]
    exact .of_forall fun n => (k n).step
  · apply often.mpr
    simp only [origin,M₀,repeated,joined]
    exact .of_forall fun n => (k n).cap

#print axioms line

end
end SigmaCoast
