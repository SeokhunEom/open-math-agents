import SigmaHavenAll

/-! Independence at a subpower translate after any projection preserving the scale.
To descend a hypothetical polynomial relation, retain countably many height tests,
including a fixed lower bound distinguishing a nonconstant input from the base field. -/

namespace SigmaInlet
noncomputable section
open Filter OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open scoped Classical NNReal Topology
open SigmaRange (Dash)
open SigmaMarsh (Sample)
open SigmaOrbit (boundedHeight)
open SigmaLookup (rate rate_top Base)
open SigmaDenominators (regular fits_mk nat_mem)
open SigmaBracketBound (baseField)
open SigmaPoplar (axis axis_le axis_lower axis_mem)
open SigmaChestnut (level value)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u v : Ultrafilter ℕ} {V H K p m x q π M : ℕ → ℕ}
variable {L : Tendsto M v atTop} {δ : ℝ}

lemma top (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M) :
    Tendsto M v atTop := e ▸ s.top.comp t

lemma outside (l : Tendsto V u atTop) (h : N u q∉Base l) :
    N u q∉(baseField l).acl := by
  intro y
  obtain ⟨z,f⟩ := SigmaLookup.base_closed (l:=l) (mem_acl.mp y)
  exact h (by rw [←f];exact z.property)

lemma positive (l : Tendsto V u atTop) (h : N u q∉Base l) :
    ∀ᶠ i in u,0<q i := by
  have n : N u q≠0 := by
    intro e
    exact h (e.symm ▸ zero_mem _)
  filter_upwards [mk_ne_zero.mp n] with i d
  exact Nat.pos_of_ne_zero (by exact_mod_cast d)

lemma raw (s : Sample u x V H K p) (r : Dash u V m)
    (h : N u q∉Base s.top) (b : boundedHeight s.top (rate V) (N u q))
    (z : Bool → U u) (g : z true=N u (fun i => x (p i+m i))) (e : z false=N u q) :
    AlgebraicIndependent (baseField s.top) z := by
  let F := baseField s.top
  let E := axis s.top q
  let _ : Algebra F E := (inclusion (axis_lower s.top q)).toRingHom.toAlgebra
  have : IsScalarTower F E (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have x₀ : AlgebraicIndependent F (fun _ : Unit => z false) :=
    algebraicIndependent_unique_type_iff.mpr (e.symm ▸ fun a => outside s.top h (mem_acl.mpr a))
  have y₀ : AlgebraicIndependent E (fun _ : Unit => z true) :=
    algebraicIndependent_unique_type_iff.mpr (g.symm ▸ fun a => SigmaHaven.independent s r (positive s.top h) b
      (axis_le s.top q (mem_acl.mpr a)))
  obtain ⟨P,d⟩ := derivation_of_independent x₀ (fun _ => (1 : U u))
  obtain ⟨D,k⟩ := derivation_of_independent y₀ (fun _ => (1 : U u))
  let Q := D.restrictScalars F
  have c : Q (z false)=0 := by
    rw [e]
    exact D.map_algebraMap ⟨_,axis_mem s.top q⟩
  have j : Q (z true)=1 := k ()
  have f : P (z false)=1 := d ()
  apply algebraicIndependent_iff_deriv.mpr
  intro v
  refine ⟨v false • P+(v true-v false*P (z true)) • Q,?_⟩
  intro i
  cases i <;> simp only [Derivation.add_apply,Derivation.smul_apply,smul_eq_mul,c,j,f] <;> ring

def Test (M m q : ℕ → ℕ) (δ : ℝ) (n i : ℕ) :=
  m i^n≤ M i ∧ δ*rate M i<height (q i:ℚ) ∧
    height (q i:ℚ)-rate M i ≤ (1/((n:ℝ)+1))*rate M i

lemma tests (r : Dash v M m) (h : N v q∉Base L)
    (b : boundedHeight L (rate M) (N v q)) :
    ∃ δ : ℝ,0<δ ∧ ∀ n,∀ᶠ i in v,Test M m q δ n i := by
  have k : ¬Tiny v (rate M) (fun i => height (q i:ℚ)) := fun e => h (lift_little.mpr e)
  unfold Tiny at k
  obtain ⟨δ,t⟩ := not_forall.mp k
  obtain ⟨d,g⟩ := not_imp.mp t
  refine ⟨δ,d,?_⟩
  intro n
  filter_upwards [r n,Ultrafilter.eventually_not.mpr g,
    fits_mk.mp b.2 (1/((n:ℝ)+1)) (by positivity)] with i z j w
  exact ⟨z,lt_of_not_ge j,w⟩

lemma read_tests (l : Tendsto V u atTop) (p : 0<δ)
    (h : ∀ n,∀ᶠ i in u,Test V m q δ n i) :
    Dash u V m ∧ N u q∉Base l ∧ boundedHeight l (rate V) (N u q) := by
  refine ⟨fun n => (h n).mono fun _ w => w.1,?_,nat_mem l q,fits_mk.mpr ?_⟩
  · intro e
    obtain ⟨_,g,k⟩ := ((h 0).and (lift_little.mp e δ p)).exists
    exact g.2.1.not_ge k
  intro ε e
  obtain ⟨n,g⟩ := exists_nat_gt (1/ε)
  have k : 1/((n:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_lt_iff₀ e).mp g,e]
  filter_upwards [h n] with i v
  exact v.2.2.trans (mul_le_mul_of_nonneg_right k (Real.log_natCast_nonneg _))

lemma pair_of (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) (h : N v q∉Base (top s t e))
    (b : boundedHeight (top s t e) (rate M) (N v q))
    (z : Bool → U v) (g : z true=N v (fun i => x (p (π i)+m i))) (a : z false=N v q) :
    AlgebraicIndependent (baseField (top s t e)) z := by
  let A (j : Bool) (i : ℕ) : ℚ := if j then (x (p (π i)+m i):ℚ) else (q i:ℚ)
  have eq : z=SigmaMyrtle.values v A := by
    funext j
    cases j
    · exact a
    exact g
  obtain ⟨δ,d,w⟩ := tests r h b
  have j : Sample (v.map π) x V H K p := (SigmaDahlia.project t).symm ▸ s
  rw [eq]
  refine SigmaMyrtle.descend (top s t e) (V:=V) (π:=π) (fun i => congrFun e i) w ?_
  intro f k c
  have y (n : ℕ) : ∀ᶠ i in v.map π,Test V (m ∘ f) (q ∘ f) δ n i := by
    filter_upwards [k,c n] with i b h₀
    have k₀ : M (f i)=V i := (congrFun e (f i)).symm.trans (congrArg V b)
    simpa only [Test,rate,k₀,Function.comp_apply] using h₀
  obtain ⟨r₀,h₀,b₀⟩ := read_tests j.top d y
  refine raw j r₀ h₀ b₀ _ ?_ rfl
  change N (v.map π) (fun i => x (p (π (f i))+m (f i)))=_
  exact N_eq (k.mono fun _ h => by rw [h];rfl)

theorem pair (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) (h : ∀ᶠ i in v,M i≤ q i)
    (b : boundedHeight (top s t e) (rate M) (N v q))
    (z : Bool → U v) (g : z true=N v (fun i => x (p (π i)+m i))) (a : z false=N v q) :
    AlgebraicIndependent (baseField (top s t e)) z := by
  refine pair_of s t e r ?_ b z g a
  intro c
  exact SigmaHaven.outside (top s t e) h (le_acl _ c)

lemma unlisted_of (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) (h : N v q∉Base (top s t e))
    (b : boundedHeight (top s t e) (rate M) (N v q)) :
    N v q∉(axis (top s t e) (fun i => x (p (π i)+m i))).acl := by
  let X := N v (fun i => x (p (π i)+m i))
  let z : Bool → U v := fun j => if j then X else N v q
  have k := pair_of s t e r h b z rfl rfl
  have d := k.transcendental_adjoin (s:={true}) (i:=false) (by decide)
  rw [show z '' {true}={X} from Set.image_singleton] at d
  intro i
  have g : Transcendental (adjoin (baseField (top s t e)) {X}) (N v q) := by
    rw [IntermediateField.transcendental_adjoin_iff]
    exact d
  exact g (mem_acl.mp i)

theorem unlisted (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) (h : ∀ᶠ i in v,M i≤ q i)
    (b : boundedHeight (top s t e) (rate M) (N v q)) :
    N v q∉(axis (top s t e) (fun i => x (p (π i)+m i))).acl :=
  unlisted_of s t e r (fun c => SigmaHaven.outside (top s t e) h (le_acl _ c)) b

/- All regular elements of the algebraic closure with positive growth
have logarithmic level strictly above one. -/

variable {z : U v}

lemma current_small (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m) :
    N v (fun i => x (p (π i)+m i))∈small (rate_top (top s t e)) := by
  obtain ⟨k,n,b⟩ := s.scale
  have d : Dash v (H ∘ π) m := by
    intro j
    filter_upwards [r (j*k)] with i a
    rw [pow_mul,←congrFun e i,Function.comp_apply,b] at a
    exact (Nat.pow_le_pow_iff_left n.ne').mp a
  apply SigmaDouble.nat_small (k:=7) (top s t e)
    (a:=fun i => x (p (π i)+m i))
  filter_upwards [t.eventually s.run,SigmaGaps.shorter (s.long.comp t) d] with i y f
  rw [←congrFun e i]
  exact (y _ f).2

def num (z : U v) (i : ℕ) := (z.rep i).num.natAbs
def den (z : U v) (i : ℕ) := (z.rep i).den

lemma denominator (a : z∈regular L) : N v (den z)∈Base L := by
  apply lift_little.mpr
  intro ε k
  filter_upwards [SigmaDenominators.mem_regular.mp a ε k] with i d
  rw [den,log_nat (Rat.den_nz _)]
  exact d

lemma short_num (a : z∈regular L) (h : z∈small (rate_top L))
    (j : z≠0) (l : level M z≤1) :
    boundedHeight L (rate M) (N v (num z)) := by
  refine ⟨nat_mem L _,fits_mk.mpr ?_⟩
  intro ε p
  have k : level M z < 1+ε/2 := l.trans_lt (lt_add_of_pos_right _ (by positivity))
  filter_upwards [(SigmaChestnut.limit (l:=L) h j).eventually (gt_mem_nhds k),
    SigmaDenominators.mem_regular.mp a (ε/2) (by positivity),
    (rate_top L).eventually (eventually_gt_atTop 0),SigmaVolumeTest.away j] with i b d g e
  have c := (div_lt_iff₀ g).mp (show SigmaChestnut.index M z i<1+ε/2 from b)
  have n : num z i≠0 := (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr e)).ne'
  rw [log_nat n,num,SigmaSharp.signed _ e,SigmaExcess.den_eq]
  linarith only [d,c]

theorem growth (s : Sample u x V H K p) (t : Tendsto π v u) (e : V ∘ π=M)
    (r : Dash v M m)
    (i : z∈(axis (top s t e) (fun i => x (p (π i)+m i))).acl)
    (a : z∈regular (top s t e)) (g : 1< value M z) : 1<level M z := by
  by_contra! w
  let E := (axis (top s t e) (fun i => x (p (π i)+m i))).acl
  have b : z∈small (rate_top (top s t e)) := SigmaDune.small_base
    (current_small s t e r) (axis_le _ _ i)
  have j : z≠0 := by intro p;rw [p,SigmaChestnut.zero] at g;exact not_lt_of_ge zero_le_one g
  have d := denominator a
  have n : N v (den z)≠0 := N_ne v (fun _ => Rat.den_pos _)
  have c : z=N v (num z)/N v (den z) ∨ z= -(N v (num z)/N v (den z)) :=
    SigmaTableFactor.signed v z
  have h : N v (num z)∉Base (top s t e) := by
    intro m
    have y : z∈Base (top s t e) := by
      rcases c with f|f
      · rw [f];exact div_mem m d
      rw [f];exact neg_mem (div_mem m d)
    exact g.ne (SigmaChestnut.constant (l:=top s t e) y j).symm
  apply unlisted_of s t e r h (short_num a b j w)
  have f : N v (den z)∈E := le_acl _ (axis_lower _ _ d)
  rcases c with u|u
  · rw [((eq_div_iff n).mp u).symm]
    exact mul_mem i f
  have v₀ : -z=N v (num z)/N v (den z) := neg_eq_iff_eq_neg.mpr u
  rw [((eq_div_iff n).mp v₀).symm]
  exact mul_mem (neg_mem i) f

#print axioms top
#print axioms outside
#print axioms positive
#print axioms raw
#print axioms tests
#print axioms read_tests
#print axioms pair_of
#print axioms pair
#print axioms unlisted_of
#print axioms unlisted
#print axioms current_small
#print axioms num
#print axioms den
#print axioms denominator
#print axioms short_num
#print axioms growth

end
end SigmaInlet

