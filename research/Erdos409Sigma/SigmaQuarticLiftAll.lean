import SigmaQuarticAll

/-! A sample exceeding the degree on one short interval detects coefficientwise divisibility, including divisibility by a square. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

theorem roots (g : p.Prime) (w : F.map (Int.castRingHom (ZMod p))≠0)
    (s : ∀ t∈S,t< p ∧ (p:ℤ)∣F.eval (t:ℤ)) : S.card≤ F.natDegree := by
  let : Fact p.Prime := ⟨g⟩
  let R := F.map (Int.castRingHom (ZMod p))
  apply le_trans _ ((Multiset.toFinset_card_le R.roots).trans
    ((card_roots' _).trans natDegree_map_le))
  apply card_le_card_of_injOn (fun t : ℕ => (t:ZMod p))
  · intro t a
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots w).mpr
    have e := eval_map_apply (p:=F) (Int.castRingHom (ZMod p)) (t:ℤ)
    simp only [Int.coe_castRingHom,Int.cast_natCast] at e
    exact e.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (s t a).2)
  intro x a y b e
  exact (ZMod.val_natCast_of_lt (s x a).1).symm.trans
    ((congrArg ZMod.val e).trans (ZMod.val_natCast_of_lt (s y b).1))


theorem divides (g : p.Prime) (h : F.natDegree< S.card)
    (s : ∀ t∈S,t< p ∧ (p:ℤ)∣F.eval (t:ℤ)) : C (p:ℤ)∣F := by
  have y : F.map (Int.castRingHom (ZMod p))=0 :=
    by_contradiction fun a => h.not_ge (roots g a s)
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have e := congrArg (fun R : (ZMod p)[X] => R.coeff i) y
  simpa only [coeff_map,Int.coe_castRingHom,coeff_zero] using e

theorem square (g : p.Prime) (h : F.natDegree< S.card)
    (s : ∀ t∈S,t< p ∧ (p:ℤ)^2∣F.eval (t:ℤ)) :
    (p:ℤ)^2∣F.leadingCoeff := by
  obtain ⟨G,t⟩ := divides g h fun i a =>
    ⟨(s i a).1,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) (s i a).2⟩
  have n : (p:ℤ)≠0 := by exact_mod_cast g.ne_zero
  have d : G.natDegree< S.card := by rwa [t,natDegree_C_mul n] at h
  have v : C (p:ℤ)∣G := by
    apply divides g d
    intro i a
    have m := (s i a).2
    rw [sq,t,eval_mul,eval_C] at m
    exact ⟨(s i a).1,(mul_dvd_mul_iff_left n).mp m⟩
  rw [t,leadingCoeff_mul,leadingCoeff_C,sq]
  exact mul_dvd_mul_left _ ((C_dvd_iff_dvd_coeff _ _).mp v _)

#print axioms roots
#print axioms divides
#print axioms square
end
end SigmaQuarticLift

/-! The transition is nonzero modulo every prime larger than the leading coefficient of its base, even when the cofactor loses degree. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

def out {R : Type} [Ring R] (F G : R[X]) := (G+1)*(F^2+F+1)-1

lemma out_model (a : Models F f.1) (b : Models G f.2) : Models (out F G) (finish f) := by
  unfold Models at a b
  simp only [out,finish,Models,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_one,a,b]

lemma phi {R : Type} [CommRing R] [IsDomain R] {A : R[X]} (a : 0< A.natDegree) :
    (A^2+A+1).natDegree=2*A.natDegree ∧ (A^2+A+1).leadingCoeff=A.leadingCoeff^2 := by
  have d : A.natDegree<(A^2).natDegree := by rw [natDegree_pow];omega
  have t := natDegree_add_eq_left_of_natDegree_lt d
  have e : (1:R[X]).natDegree<(A^2+A).natDegree := by rw [natDegree_one,t];omega
  exact ⟨by rw [natDegree_add_eq_left_of_natDegree_lt e,t,natDegree_pow],
    by rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree e),
      leadingCoeff_add_of_degree_lt' (degree_lt_degree d),leadingCoeff_pow]⟩

lemma out_ne {R : Type} [CommRing R] [IsDomain R] {A B : R[X]} (a : 0< A.natDegree) :
    out A B≠0 := by
  intro h
  have e := sub_eq_zero.mp h
  have f : A^2+A+1≠0 := by
    intro j
    have k := (phi a).1
    rw [j,natDegree_zero] at k
    omega
  have b : B+1≠0 := by intro d;rw [d,zero_mul] at e;exact zero_ne_one e
  have w := congrArg Polynomial.natDegree e
  rw [natDegree_mul b f,(phi a).1,natDegree_one] at w
  omega

def Clean (N : ℕ) (F : ℤ[X]) :=
  ∀ p : ℕ,p.Prime → N< p → F.map (Int.castRingHom (ZMod p))≠0

lemma clean (a : 0< F.natDegree) (h : F.leadingCoeff.natAbs≤ N) : Clean N (out F G) := by
  intro p g l
  let : Fact p.Prime := ⟨g⟩
  have c := leadingCoeff_ne_zero.mpr (show F≠0 by intro i;rw [i,natDegree_zero] at a;omega)
  have k : Int.castRingHom (ZMod p) F.leadingCoeff≠0 := by
    intro y
    have m := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp y) c
    rw [Int.natAbs_natCast] at m
    omega
  simp only [out,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,
    Polynomial.map_pow,Polynomial.map_one]
  apply out_ne
  rwa [natDegree_map_of_leadingCoeff_ne_zero _ k]

#print axioms out_model
#print axioms out_ne
#print axioms clean
end
end SigmaQuarticLift

/-! Criteria on the current two factors ensuring a quartic integral successor with good reduction at the primes in the run. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

structure State (P : ℚ[X]) (L : ℤ) : Prop where
  deg : P.natDegree=4
  lc : P.leadingCoeff=(L:ℚ)
  whole : Whole P

lemma State.nz (e : State P L) : L≠0 := by
  have n : P≠0 := by intro j;have k := e.deg;rw [j,natDegree_zero] at k;omega
  intro y
  exact leadingCoeff_ne_zero.mpr n (by rw [e.lc,y,Int.cast_zero])

structure Ready (N : ℕ) (P : ℚ[X]) (L : ℤ) : Prop where
  deg : P.natDegree=4
  lc : P.leadingCoeff=(L:ℚ)
  good : ∃ F,Models F P ∧ Clean N F

lemma Ready.state (h : Ready N P L) : State P L := by
  obtain ⟨F,j,_⟩ := h.good
  exact ⟨h.deg,h.lc,F,j⟩

lemma slope (a : s^2∣L) (l : L≠0) : s.natAbs^2≤ L.natAbs := by
  rw [←Int.natAbs_pow]
  exact Int.natAbs_le_of_dvd_ne_zero a l

lemma small (a : s^2∣L) (l : L≠0) (v : L.natAbs< N^2) : s.natAbs≤ N :=
  (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp ((slope a l).trans v.le)

theorem ready (a : Models F f.1) (b : Models G f.2) (x : 0< f.1.natDegree)
    (y : f.2+1≠0) (d : (f.2+1).natDegree+2*f.1.natDegree=4)
    (m : (f.2+1).leadingCoeff*f.1.leadingCoeff^2=(L:ℚ)) (k : F.leadingCoeff.natAbs≤ N) :
    Ready N (finish f) L := by
  obtain ⟨i,j⟩ := phi x
  have r : f.1^2+f.1+1≠0 := SigmaTurning.nz_polynomial (by rw [i];omega)
  have u : ((f.2+1)*(f.1^2+f.1+1)).natDegree=4 := by rw [natDegree_mul y r,i,d]
  have e : (1:ℚ[X]).natDegree<((f.2+1)*(f.1^2+f.1+1)).natDegree := by
    rw [natDegree_one,u];decide
  exact ⟨by rw [finish,natDegree_sub_eq_left_of_natDegree_lt e,u],
    by rw [finish,leadingCoeff_sub_of_degree_lt (degree_lt_degree e),leadingCoeff_mul,j,m],
    _,out_model a b,clean (by rw [a.degree];exact x) k⟩

theorem next (h : Quartic f) (e : Modelled f L) (l : L≠0) (v : L.natAbs< N^2) :
    Ready N (finish f) L := by
  obtain ⟨F,G,m⟩ := e
  have a : (1:ℚ[X]).natDegree< f.2.natDegree := by rw [natDegree_one,h.two];decide
  have b := natDegree_add_eq_left_of_natDegree_lt a
  apply ready m.base m.cofactor (by rw [h.linear];decide)
  · exact SigmaTurning.nz_polynomial (by rw [b,h.two];decide)
  · rw [b,h.linear,h.two]
  · rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree a),m.cofactor.lc,m.base.lc,←m.product]
    push_cast
    rfl
  · exact small (m.product ▸ dvd_mul_left _ _) l v

#print axioms State.nz
#print axioms slope
#print axioms ready
#print axioms next
end
end SigmaQuarticLift

/-! With at least five samples, a state having good reduction produces a primitive linear base and a primitive quadratic cofactor. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

lemma degree (u : Samples N f S) (h : 4< S.card) (e : (start f).natDegree=4) :
    f.2.natDegree+2*f.1.natDegree=4 := by
  obtain ⟨t,k⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨_,q,a,r,y⟩ := u t k
  have x : f.1≠0 := by
    intro j
    have v := y.1
    rw [j,eval_zero] at v
    exact r.primeQ.ne_zero (by exact_mod_cast v.symm)
  have z : f.2≠0 := by
    intro j
    have v := y.2
    rw [j,eval_zero] at v
    exact r.primeA.ne_zero (by exact_mod_cast v.symm)
  rwa [start,natDegree_mul z (pow_ne_zero 2 x),natDegree_pow] at e

lemma proper (y : Samples N g S) (h : 4< S.card) (w : State (start g) L)
    (a : 0< g.1.natDegree) (k : 0< g.2.natDegree) :
    Quartic g ∧ Modelled g L := by
  have l := degree y h w.deg
  have q : SigmaIntegralPaths.PrimeSamples g.1 S := by
    refine ⟨a,by omega,?_⟩
    intro i p
    obtain ⟨_,x,_,s,u,_⟩ := y i p
    exact ⟨x,s.primeQ,u⟩
  have j : SigmaIntegralPaths.PrimeSamples g.2 S := by
    refine ⟨k,by omega,?_⟩
    intro i p
    obtain ⟨_,_,x,s,_,u⟩ := y i p
    exact ⟨x,s.primeA,u⟩
  obtain ⟨⟨A,o⟩,⟨D,c⟩⟩ := SigmaIntegralPaths.factors j q w.whole
  have p : Models D g.1 := c
  have u : Models A g.2 := o
  refine ⟨⟨by omega,by omega⟩,D,A,p,u,p.primitive q,u.primitive j,?_⟩
  have t := w.lc
  rw [start,leadingCoeff_mul,leadingCoeff_pow,p.lc,u.lc] at t
  exact_mod_cast t

theorem lift (v : Ready N (start f) L) (u : Samples N f S) (h : 4< S.card) :
    Quartic f ∧ Modelled f L := by
  suffices 0< f.1.natDegree ∧ 0< f.2.natDegree from proper u h v.state this.1 this.2
  by_contra r
  obtain ⟨F,m,b⟩ := v.good
  obtain ⟨t,k⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨_,q,a,y,j⟩ := u t k
  obtain ⟨p,g,z,e⟩ := fixed (by omega) j y
  apply h.not_ge
  have d := m.degree.trans v.deg
  rw [←d]
  apply roots g (b _ g z)
  intro w i
  obtain ⟨i',x,c,_,s⟩ := u w i
  rw [integer_value m s]
  exact ⟨i'.trans_lt z,by exact_mod_cast e w x c s⟩

#print axioms degree
#print axioms proper
#print axioms lift
end
end SigmaQuarticLift

/-! The squared prime cannot be fixed. When the other prime is fixed, divide it out to obtain a whole square. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

lemma moving (w : State (start f) L) (u : Samples N f S)
    (v : L.natAbs< N^2) (h : 4< S.card) : 0< f.1.natDegree := by
  obtain ⟨F,m⟩ := w.whole
  have y : Models F (start f) := m
  obtain ⟨t,k⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨_,q,a,r,j⟩ := u t k
  by_contra! o
  have i : F.leadingCoeff=L := by exact_mod_cast y.lc.symm.trans w.lc
  have z : (q:ℤ)^2∣F.leadingCoeff := by
    apply square r.primeQ (by rw [y.degree,w.deg];exact h)
    intro b l
    obtain ⟨c,x,d,_,g⟩ := u b l
    refine ⟨c.trans_lt r.lowQ,?_⟩
    rw [integer_value y g,←constant (Nat.eq_zero_of_le_zero o) j.1 g.1]
    push_cast
    exact dvd_mul_left _ _
  rw [i] at z
  have e := slope z w.nz
  rw [Int.natAbs_natCast] at e
  exact v.not_ge ((Nat.pow_le_pow_left r.lowQ.le 2).trans e)

lemma whole_root (x : PrimeSamples Q S) (v : Whole (Q^2)) : Whole Q := by
  obtain ⟨E,p,G,y⟩ := x.clear
  have e : SigmaLattice.Represents 1 1 1 := by simp [SigmaLattice.Represents]
  have r := dvd_content_iff_C_dvd.mpr (SigmaIntegralPaths.product e y (by rwa [one_mul]))
  rw [Nat.cast_one,one_mul,one_mul,sq G,content_mul,←sq] at r
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_pow,
    Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0),Int.natAbs_dvd_natAbs] at r
  exact SigmaIntegralPaths.cancel p y (dvd_content_iff_C_dvd.mp r)

lemma fixed_factor (w : State (start f) L) (u : Samples N f S)
    (h : 4< S.card) (o : f.2.natDegree=0) :
    ∃ p : ℕ,p.Prime ∧ N< p ∧ f.2=C (p:ℚ) ∧ Whole f.1 := by
  obtain ⟨F,m⟩ := w.whole
  have y : Models F (start f) := m
  obtain ⟨t,k⟩ := card_pos.mp (show 0< S.card by omega)
  obtain ⟨_,q,a,r,j⟩ := u t k
  have b : f.2=C (a:ℚ) := by
    have l := j.2
    rw [eq_C_of_natDegree_eq_zero o,eval_C] at l
    exact (eq_C_of_natDegree_eq_zero o).trans (congrArg C l)
  refine ⟨a,r.primeA,r.lowA,b,?_⟩
  have l := degree u h w.deg
  have d : PrimeSamples f.1 S := by
    refine ⟨by omega,by omega,?_⟩
    intro i v
    obtain ⟨_,x,_,s,c,_⟩ := u i v
    exact ⟨x,s.primeQ,c⟩
  apply whole_root d
  have z : SigmaLattice.Represents F a (f.1^2) := by
    unfold start at m
    rw [b] at m
    exact m
  apply SigmaIntegralPaths.cancel r.primeA.pos z
  apply divides r.primeA (by rw [y.degree,w.deg];exact h)
  intro i v
  obtain ⟨c,x,j',_,g⟩ := u i v
  refine ⟨c.trans_lt r.lowA,?_⟩
  rw [integer_value y g,←constant o j.2 g.2]
  push_cast
  exact dvd_mul_right _ _

#print axioms moving
#print axioms whole_root
#print axioms fixed_factor
end
end SigmaQuarticLift

/-! Only the first transition can change the leading coefficient. Its alternatives are indexed by positive divisors. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

def Jump (L L₀ : ℤ) := L₀=L ∨ ∃ (p : ℕ) (y : ℤ),0< p ∧ L=p*y ∧ L₀=((p:ℤ)+1)*y

lemma Jump.bound (h : Jump L L₀) : L₀.natAbs≤2*L.natAbs := by
  rcases h with rfl|⟨p,y,t,e,b⟩
  · omega
  rw [e,b,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,
    show (p:ℤ)+1=((p+1:ℕ):ℤ) by omega,Int.natAbs_natCast,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma special (m : Models F f.1) (o : f.2=C (p:ℚ))
    (h : 0< p) (w : State (start f) L)
    (v : L.natAbs< N^2) (d : f.1.natDegree=2) :
    ∃ L₀,Jump L L₀ ∧ Ready N (finish f) L₀ := by
  have r := w.lc
  rw [start,leadingCoeff_mul,leadingCoeff_pow,o,leadingCoeff_C,m.lc] at r
  have i : L=(p:ℤ)*F.leadingCoeff^2 := by exact_mod_cast r.symm
  have l : F.leadingCoeff^2∣L := by rw [i];exact dvd_mul_left _ _
  refine ⟨_,.inr ⟨p,_,h,i,rfl⟩,?_⟩
  have c : Models (C (p:ℤ)) f.2 := by rw [Models,o,map_C];simp
  have n : f.2+1=C ((p:ℚ)+1) := by rw [o,map_add,map_one]
  apply ready m c (by omega) _ _ _ (small l w.nz v)
  · rw [n]
    exact C_ne_zero.mpr (by positivity)
  · rw [n,natDegree_C,d]
  rw [n,leadingCoeff_C,m.lc]
  push_cast
  rfl

theorem first (w : State (start f) L) (u : Samples N f S) (h : 4< S.card)
    (v : L.natAbs< N^2) : ∃ L₀,Jump L L₀ ∧ Ready N (finish f) L₀ := by
  by_cases o : f.2.natDegree=0
  · obtain ⟨p,r,_,b,F,m⟩ := fixed_factor w u h o
    have d := degree u h w.deg
    exact special m b r.pos w v (by omega)
  obtain ⟨j,y⟩ := proper u h w (moving w u v h) (by omega)
  exact ⟨L,.inl rfl,next j y w.nz v⟩

#print axioms Jump.bound
#print axioms special
#print axioms first
end
end SigmaQuarticLift

/-! Five simultaneous samples of two consecutive rows force the first normalized chart onto the divisor list. -/

namespace SigmaQuarticLift
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaShifts (Modelled)
open SigmaLocalLift (EntryBound Uniform Free Clear)
open SigmaTurning (Run)
open SigmaLongPaths (invLine inverse)
open SigmaQuartic (Quartic chart plain)
open SigmaIntegralPaths (PrimeSamples)
open SigmaLocalLift (Samples fixed integer_value constant)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {w₀ w₁ : ℚ} {H₀ I₀ : ℤ[X]} {s₀ c₀ l : ℤ}
variable {L₀ L₁ : ℤ}

def Listed (f : Frame) (L : ℤ) :=
  Quartic f ∧ Modelled f L ∧ chart f∈SigmaQuartic.alphabet L

theorem pair (w : Ready N (start f) L) (e : start g=finish f)
    (a : Samples N f S) (b : Samples N g S) (h : 4< S.card)
    (v : L.natAbs< N^2) : Listed f L := by
  have n := w.state.nz
  obtain ⟨j,o⟩ := lift w a h
  have y : Ready N (start g) L := by rw [e];exact next j o n v
  obtain ⟨k,r⟩ := lift y b h
  exact ⟨j,o,SigmaQuartic.member n j k e o r⟩

theorem enter (w : State (start f) L) (e : start g=finish f) (r : start g'=finish g)
    (a : Samples N f S) (b : Samples N g S) (c : Samples N g' S)
    (h : 4< S.card) (v : 2*L.natAbs< N^2) :
    ∃ L₀,Jump L L₀ ∧ L₀≠0 ∧ Listed g L₀ := by
  obtain ⟨L₀,t,k⟩ := first w a h (by omega)
  rw [←e] at k
  exact ⟨_,t,k.state.nz,pair k r b c h (t.bound.trans_lt v)⟩

theorem advance (w : Listed f L) (e : start g=finish f) (r : start g'=finish g)
    (b : Samples N g S) (c : Samples N g' S) (h : 4< S.card) (m : L≠0)
    (v : L.natAbs< N^2) (a : Record f t q p) (j : Record g t u i) (s : 3≤ p) :
    Listed g L ∧ SigmaQuartic.height L (chart f)< SigmaQuartic.height L (chart g) := by
  have k := next w.1 w.2.1 m v
  rw [←e] at k
  have y := pair k r b c h v
  exact ⟨y,SigmaQuartic.rises m w.1 y.1 e w.2.1 y.2.1 a j s⟩

#print axioms pair
#print axioms enter
#print axioms advance
end
end SigmaQuarticLift
