import SigmaResidueRatioAll

/-! Reduction formulas for the transition polynomial, its slopes and degree zero elements. -/

namespace SigmaResidualSlopes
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame
open SigmaSmallField SigmaResidueRatio

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] {ρ : Reduction l z F}
variable {i j t : U u}

lemma plus_one (ρ : Reduction l z F) (a : x∈regular l) : ρ.red (x+1)=ρ.red x+1 := by
  rw [ρ.add a (one_mem _),ρ.one]

lemma double (ρ : Reduction l z F) (a : x∈regular l) : ρ.red (2*x)=2*ρ.red x := by
  have k : ρ.red 2=2 := by simpa using ρ.nat 2
  rw [ρ.mul (by norm_num) a,k]

lemma reduce_phi (ρ : Reduction l z F) (a : x∈regular l) :
    ρ.red (phi x)=cycl (ρ.red x) := by
  rw [phi,plus_one ρ (add_mem (pow_mem a 2) a),ρ.add (pow_mem a 2) a,ρ.pow a]
  rfl

lemma slope_reg (a : x∈regular l) (b : y∈regular l) : SigmaFirstFrame.slope x y∈regular l :=
  mul_mem (add_mem b (one_mem _)) (add_mem (mul_mem (by norm_num) a) (one_mem _))

lemma reduce_slope (ρ : Reduction l z F) (a : x∈regular l) (b : y∈regular l) :
    ρ.red (SigmaFirstFrame.slope x y)=(ρ.red y+1)*lin (ρ.red x) := by
  have k : 2*x∈regular l := mul_mem (by norm_num) a
  rw [SigmaFirstFrame.slope,ρ.mul (add_mem b (one_mem _)) (add_mem k (one_mem _)),plus_one ρ b,
    plus_one ρ k,double ρ a]
  rfl

lemma zero (ρ : Reduction l z F) (a : x∈Ground l K) : ρ.red x=0 ↔ x=0 := by
  rw [←embed_apply ρ a,←map_zero (embed ρ K), (embed ρ K).injective.eq_iff]
  exact Subtype.ext_iff

#print axioms plus_one
#print axioms double
#print axioms reduce_phi
#print axioms slope_reg
#print axioms reduce_slope
#print axioms zero
end
end SigmaResidualSlopes

/-! Pass the transition equations and the old linear relation to the residue field. -/

namespace SigmaResidualSlopes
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame
open SigmaSmallField SigmaResidueRatio

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {ρ : Reduction l z F}
variable {i j t : U u}

omit [CharZero F] in
lemma step (ρ : Reduction l z F) (x : q∈regular l) (y : a∈regular l) (g : r∈regular l)
    (p : b∈regular l) (e : b*r^2+1=(a+1)*(q^2+q+1)) :
    ρ.red b*(ρ.red r)^2+1=(ρ.red a+1)*cycl (ρ.red q) := by
  change b*r^2+1=(a+1)*phi q at e
  have v := congrArg ρ.red e
  rwa [plus_one ρ (mul_mem p (pow_mem g 2)),ρ.mul p (pow_mem g 2),ρ.pow g,
    ρ.mul (add_mem y (one_mem _)) (show phi q∈regular l from phi_reg x),
    plus_one ρ y,reduce_phi ρ x] at v

omit [CharZero F] in
lemma old (s : Space l K q a r b z c) (ρ : Reduction l z F)
    (hi : i∈Ground l K) (hj : j∈Ground l K)
    (e : SigmaPrimeResidue.Div l z (i*SigmaFirstFrame.slope q a+j*phi q)) :
    ρ.red i*mass (ρ.red r)*lin (ρ.red q)+ρ.red j*cycl (ρ.red r)*cycl (ρ.red q)^2=0 := by
  have x := ground_reg hi
  have y := ground_reg hj
  have g := slope_reg s.ql.reg s.al.reg
  have p : phi q∈regular l := phi_reg s.ql.reg
  have k := (ρ.zero_iff (add_mem (mul_mem x g) (mul_mem y p))).mpr e
  rw [ρ.add (mul_mem x g) (mul_mem y p),ρ.mul x g,ρ.mul y p,reduce_slope ρ s.ql.reg s.al.reg,
    reduce_phi ρ s.ql.reg] at k
  have u := step ρ s.ql.reg s.al.reg s.rl.reg s.bl.reg s.e
  have v := step ρ s.rl.reg s.bl.reg s.hz.reg s.cl.reg s.t
  rw [ρ.self s.hz,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at v
  unfold mass
  linear_combination cycl (ρ.red r)*cycl (ρ.red q)*k +
    ρ.red i*lin (ρ.red q)*cycl (ρ.red r)*u +
    ρ.red i*lin (ρ.red q)*ρ.red r^2*v

#print axioms step
#print axioms old
end
end SigmaResidualSlopes

/-! A third independent direction would give a common one-variable coefficient field after reduction. -/

namespace SigmaResidualSlopes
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame
open SigmaSmallField SigmaResidueRatio

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {ρ : Reduction l z F}
variable {i j t : U u}

lemma pair (s : Space l K q a r b z c) (ρ : Reduction l z F) :
    AlgebraicIndependent ℚ ![ρ.red q,ρ.red r] := by
  obtain ⟨d,u⟩ := s.cover
  have p := s.zl.mem
  have k := s.cl.mem
  rw [←s.root] at p k
  have h := face u s.e s.t s.hz s.ql.reg s.rl.reg s.cl.reg p k s.zq s.zr ρ
  have e : (ρ.red ∘ ![q,r])=![ρ.red q,ρ.red r] := by
    funext i
    fin_cases i <;> rfl
  rwa [e] at h

theorem parameter (s : Space l K q a r b z c) (h : Frame l K q a r D E)
    (k : Frame l K r b z G H) (p : Full l K) (m : Slim l K) (ρ : Reduction l z F) :
    ∃ t : F,Ratio (ρ.red q) (ρ.red r) t ∧ ∀ x∈Ground l K,ρ.red x∈line t := by
  obtain ⟨i,j,t,u,w,e⟩ := overlap s h k p
  have g : ρ.red i≠0 ∨ ρ.red j≠0 := by rwa [Ne,Ne,zero ρ t,zero ρ u]
  have v := derive (pair s ρ) g (old s ρ t u e)
  refine ⟨_,v,?_⟩
  let a : Ground l K := (-⟨j,u⟩)/⟨i,t⟩
  have b : ρ.red (a:U _)= -ρ.red j/ρ.red i := by
    rw [←embed_apply ρ a.property]
    change embed ρ K (-⟨j,u⟩/⟨i,t⟩)=_
    rw [map_div₀,map_neg,embed_apply ρ u,embed_apply ρ t]
  rw [←b] at v ⊢
  exact fun _ n => SigmaSmallField.image m ρ a.property v.tr n

#print axioms pair
#print axioms parameter
end
end SigmaResidualSlopes

/-! Reduced normalized derivatives are the two explicit slopes up to the same nonzero factor. -/

namespace SigmaResidualSlopes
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame
open SigmaSmallField SigmaResidueRatio

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {ρ : Reduction l z F}
variable {i j t : U u}

omit [CharZero F] in
lemma new_slopes (s : Space l K r b z c v f)
    (k : Frame l K r b z G H) (ρ : Reduction l z F) :
    2*ρ.red c*cycl (ρ.red r)*ρ.red (G z)=lin (ρ.red r) ∧
    2*ρ.red c*cycl (ρ.red r)*ρ.red (H z)=cycl (ρ.red r)^2 := by
  have e := step ρ s.ql.reg s.al.reg s.hr.reg s.bl.reg s.e
  rw [ρ.self s.hr,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add] at e
  obtain ⟨p,t⟩ := slopes s k
  have a := congrArg ρ.red p
  have d := congrArg ρ.red t
  have i : 2*c∈regular l := mul_mem (by norm_num) s.bl.reg
  have g := (s.bl.act k.left).reg
  have h := (s.bl.act k.right).reg
  have u := (s.rl.act k.left).reg
  have w := (s.rl.act k.right).reg
  rw [reduce_slope ρ s.ql.reg s.al.reg,ρ.add (mul_mem s.hr.reg g) (mul_mem i u),
    ρ.mul s.hr.reg g,ρ.mul i u,double ρ s.bl.reg,ρ.self s.hr,zero_mul,zero_add] at a
  rw [reduce_phi ρ s.ql.reg,ρ.add (mul_mem s.hr.reg h) (mul_mem i w),
    ρ.mul s.hr.reg h,ρ.mul i w,double ρ s.bl.reg,ρ.self s.hr,zero_mul,zero_add] at d
  constructor
  · linear_combination -cycl (ρ.red r)*a-lin (ρ.red r)*e
  linear_combination -cycl (ρ.red r)*d

omit [CharZero F] in
lemma combination (s : Space l K r b z c v f) (k : Frame l K r b z G H)
    (ρ : Reduction l z F) (ti : t∈Ground l K) (hi : i∈Ground l K) (hj : j∈Ground l K)
    (e : x=t*z+i*G z+j*H z) :
    2*ρ.red c*cycl (ρ.red r)*ρ.red x=sumOf (ρ.red i) (ρ.red j) (ρ.red r) := by
  have a := ground_reg ti
  have g := ground_reg hi
  have h := ground_reg hj
  have u := (s.rl.act k.left).reg
  have w := (s.rl.act k.right).reg
  rw [e,ρ.add (add_mem (mul_mem a s.hr.reg) (mul_mem g u)) (mul_mem h w),
    ρ.add (mul_mem a s.hr.reg) (mul_mem g u),ρ.mul a s.hr.reg,ρ.mul g u,ρ.mul h w,
    ρ.self s.hr,mul_zero,zero_add]
  obtain ⟨p,q⟩ := new_slopes s k ρ
  unfold sumOf
  linear_combination ρ.red i*p+ρ.red j*q

#print axioms new_slopes
#print axioms combination
end
end SigmaResidualSlopes

/-! The three images at the new pair are independent over the small coefficient field and cannot span both preceding primes. -/

namespace SigmaResidualSlopes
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
open SigmaIntersection SigmaGradeRing SigmaPrimeResidue SigmaPrimeFace
open SigmaGenericPair (variableAt)
open SigmaNormalized
open SigmaFirstFrame
open SigmaSmallField SigmaResidueRatio

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : IntermediateField ℚ (U u)}
variable {q a r b z c v f x y w : U u}
variable {D E G H : Derivation ℚ (U u) (U u)}
variable {F : Type} [Field F] [CharZero F] {ρ : Reduction l z F}
variable {i j t : U u}

def Expression (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) (z : U u)
    (G H : Derivation ℚ (U u) (U u)) (x : U u) :=
  ∃ t i j : U u,t∈Ground l K ∧ i∈Ground l K ∧ j∈Ground l K ∧ x=t*z+i*G z+j*H z

structure Restricted (l : Tendsto N u atTop) (K : IntermediateField ℚ (U u)) (q r z : U u)
    (G H : Derivation ℚ (U u) (U u)) : Prop where
  free : ∀ t i j : U u,t∈Ground l K → i∈Ground l K → j∈Ground l K →
    t*z+i*G z+j*H z=0 → t=0 ∧ i=0 ∧ j=0
  miss : Expression l K z G H q → Expression l K z G H r → False

theorem obstruction (s : Space l K q a r b z c) (d : Space l K r b z c v f)
    (h : Frame l K q a r D E) (k : Frame l K r b z G H) (p : Full l K) (m : Slim l K) :
    Restricted l K q r z G H := by
  obtain ⟨F,_,_,⟨ρ⟩⟩ := SigmaPrimeResidue.field s.hz
  obtain ⟨T,o,b⟩ := parameter s h k p m ρ
  constructor
  · intro t i j u hi hj e
    have g := combination d k ρ u hi hj e.symm
    have w : ρ.red 0=0 := by simpa using ρ.nat 0
    rw [w,mul_zero] at g
    obtain ⟨n,l⟩ := no_sum o.free (b _ hi) (b _ hj) g.symm
    rw [zero ρ hi] at n
    rw [zero ρ hj] at l
    rw [n,l,zero_mul,zero_mul,add_zero,add_zero] at e
    exact ⟨(mul_eq_zero.mp e).resolve_right s.hz.nz,n,l⟩
  rintro ⟨u,i,j,hu,hi,hj,w⟩ ⟨a,y,t,ha,hy,ht,v⟩
  have e := combination d k ρ hu hi hj w
  have z' := combination d k ρ ha hy ht v
  have tr : Transcendental ℚ (ρ.red r) := (pair s ρ).transcendental 1
  have n := (SigmaResidueRatio.nonzero tr).1
  have g := (new_slopes d k ρ).2
  have nz : 2*ρ.red c*cycl (ρ.red r)≠0 :=
    left_ne_zero_of_mul (g.symm ▸ pow_ne_zero 2 n)
  apply exclude o ⟨_,b _ hi⟩ ⟨_,b _ hj⟩ ⟨_,b _ hy⟩ ⟨_,b _ ht⟩
  · exact z' ▸ mul_ne_zero nz tr.ne_zero
  rw [←z',←e]
  ring

#print axioms obstruction
end
end SigmaResidualSlopes
