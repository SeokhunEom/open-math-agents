import SigmaStateLiftAll

/-! Select integral coordinates for a quintic state with no prior parametrization of either prime. Miss includes the requirement that the actual trajectory avoid the common list. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

def Candidates (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) (S : Finset ℕ) :=
  ∀ t∈S,t≤ N^6 ∧ Miss N K D (P.eval (t:ℚ))

lemma selected (d : P.natDegree=5) (a : Candidates N K D₀ P S)
    (c : 2^5≤ T.card) (k : Kept P S T u v) :
    ∃ L : ℤ,L≠0 ∧ L.natAbs*T.card^5≤ SigmaLattice.cost 5*N^5 ∧ State (within P u v) L := by
  obtain ⟨F,e⟩ := k.integral
  have m : Models F (within P u v) := e
  have j := (within_deg P u k.pos).trans d
  have g := m.degree.trans j
  have h : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i l
    obtain ⟨x,r,b⟩ := box (a _ (k.from_set i l)).2
    have y : (within P u v).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [within_eval,r,Int.cast_natCast]
    rw [m.one.eval y,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact b
  have o := SigmaLattice.volume g c h
  rw [one_mul] at o
  refine ⟨F.leadingCoeff,?_,o,j,m.lc,k.integral⟩
  exact leadingCoeff_ne_zero.mpr (by intro r;rw [r,natDegree_zero] at g;omega)

#print axioms selected
end
end SigmaStateList

/-! A purported large set of avoiding inputs gives a small-leading-coefficient integral state with more than the square root of N avoiding inputs. The parameter transformation retains each actual trajectory. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

theorem dense (h : ℕ) (h₀ : 3≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K D₀,∀ P : ℚ[X],P.natDegree=5 → ∀ S : Finset ℕ,
    Candidates N K D₀ P S → N^(h-1)< S.card^h →
    ∃ R : ℚ[X],∃ L : ℤ,∃ T : Finset ℕ,State R L ∧ L≠0 ∧ L.natAbs^h< N^6 ∧
      N< T.card^2 ∧ ∀ t∈T,Miss N K D₀ (R.eval (t:ℚ)) := by
  obtain ⟨R,r₀⟩ := eventually_atTop.mp
    (SigmaIntegralPaths.keep 5 (5*(2*h)*3) (by decide) (by omega))
  filter_upwards [eventually_ge_atTop R,
    eventually_ge_atTop (SigmaLattice.cost 5^(2*h)),eventually_ge_atTop 23,
    eventually_ge_atTop ((2^5)^(5*(2*h)))] with N c w n r
  intro K D₀ P y S a p
  have s : ¬S.card^(5*(2*h))≤ N*(2^5)^(5*(2*h)) :=
    fun v => (not_le.mpr p) (SigmaIntegralPaths.sparse (by omega) (by decide : 1≤5) r v)
  have j : 5< S.card := by
    by_contra! e
    exact s ((Nat.pow_le_pow_left (e.trans (by decide : 5≤2^5)) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have v (t) (k : t∈S) : t≤ (N^3)^2 ∧ SigmaLattice.IntegralAt P t := by
    obtain ⟨b,l⟩ := a t k
    obtain ⟨x,g,_⟩ := box l
    exact ⟨by rwa [←pow_mul],x,by simpa using g⟩
  obtain ⟨T,u,l,z,q⟩ := r₀ (N^3) (c.trans (Nat.le_self_pow (by decide) _)) P y S j v
  have b : S.card^(5*(2*h))≤ N*T.card^(5*(2*h)) := by
    apply (Nat.pow_le_pow_iff_left (by decide : (3:ℕ)≠0)).mp
    rw [mul_pow,←pow_mul,←pow_mul]
    exact q
  have i : 2^5≤ T.card := by
    by_contra! o
    exact s (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left o.le _)))
  obtain ⟨L,k,x,d⟩ := selected y a i z
  have e := SigmaLongPaths.lead_small h₀ k p (SigmaIntegralPaths.original x b w)
  refine ⟨_,L,T,d,k,e,SigmaLongPaths.many (by omega) h₀ p b,?_⟩
  intro r₀ j₀
  rw [within_eval]
  exact (a _ (z.from_set r₀ j₀)).2

lemma tiny (g : 68≤ k) (w : 2≤ B) (h : B^k≤ N) : (150*B)^2≤ N := by
  have a : 150≤ B^8 := (show (150:ℕ)≤2^8 by decide).trans (Nat.pow_le_pow_left w 8)
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_right B a) 2).trans
  rw [←pow_succ,←pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0< B) (by omega : (8+1)*2≤ k)).trans h

#print axioms dense
#print axioms tiny
end
end SigmaStateList

/-! A common set of prime pairs controls the number of avoiding inputs on every rational quintic state. No description of the individual prime factors is required. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}

def Saving (N k : ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ K,N^130≤ K^k → ∀ P : ℚ[X],P.natDegree=5 → ∀ S : Finset ℕ,
    Candidates N K D P S → S.card^(19*k)≤ N^(19*k-1)

set_option exponentiation.threshold 512 in
theorem saving (k : ℕ) (g : 68≤ k) :
    ∀ᶠ N : ℕ in atTop,∃ D : Finset (ℕ × ℕ),D.card^k≤ N^327 ∧ Saving N k D := by
  have p : 0< k := by omega
  filter_upwards [dense (19*k) (by omega),SigmaContinuation.continuation 5 2 k p,
    SigmaPrefixList.entry_bound k p,eventually_ge_atTop ((2^k)^19),
    eventually_ge_atTop (2^k),eventually_ge_atTop 23] with N y x z s b n
  have j : 2≤ budget k N := (Nat.le_nthRoot_iff p.ne').mpr b
  have v := SigmaShortStart.max_pow p N
  have o : (budget k N)^68≤ N :=
    (Nat.pow_le_pow_right (by omega : 0< budget k N) g).trans v
  obtain ⟨D,c,u⟩ := SigmaShortStart.hit n j o z
  refine ⟨D,SigmaShortStart.cost p c,?_⟩
  intro K l P d S a
  by_contra! t
  obtain ⟨R,L,T,w,m,f,h,i⟩ := y K D P d S a t
  have r : Meets N (budget k N) K D := u K (SigmaShortStart.length p l)
  have q := SigmaStateLift.natural p n (SigmaShortStart.fits p s m f) r w x i
  exact h.not_ge ((Nat.pow_le_pow_left q 2).trans (tiny g j v))

#print axioms saving
end
end SigmaStateList

/-! The starting state determines its two prime factors in their specified roles. Count exact initial pairs for runs avoiding the common list. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}
variable {M₀ : Finset ℚ[X]}

def IsPair (x : ℚ) (y : ℕ × ℕ) :=
  y.1.Prime ∧ y.2.Prime ∧ x=(y.2:ℚ)*y.1^2

def read (x : ℚ) :=
  if h : ∃ y,IsPair x y then Classical.choose h else (0,0)

lemma read_eq (v : Row N q a) {x : ℚ} (u : x=(a:ℚ)*q^2) : read x=(q,a) := by
  have e : ∃ y,IsPair x y := ⟨(q,a),v.primeQ,v.primeA,u⟩
  unfold read
  split
  · obtain ⟨b,_,w⟩ := Classical.choose_spec e
    obtain ⟨m,g⟩ := SigmaAtlas.unique_pair (b:=(Classical.choose e).2) v.primeQ v.primeA b
      (by exact_mod_cast w.symm.trans u)
    exact Prod.ext m g
  next n => exact (n e).elim

def nodes (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (range (N^6+1)).filter (fun t : ℕ => Miss N K D (P.eval (t:ℚ)))

def initial (N K : ℕ) (D : Finset (ℕ × ℕ)) (P : ℚ[X]) :=
  (nodes N K D P).image (fun t : ℕ => read (P.eval (t:ℚ)))

lemma per_state (v : Saving N k D₀) (h : N^130≤ K^k) (d : P.natDegree=5) :
    (initial N K D₀ P).card^(19*k)≤ N^(19*k-1) := by
  apply (Nat.pow_le_pow_left card_image_le _).trans
  apply v K h P d
  intro t e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a),b⟩

lemma initial_mem (w : Run N (K+2) Q₀ A₀) (e : t≤ N^6)
    (u : P.eval (t:ℚ)=(A₀ 0:ℚ)*Q₀ 0^2) (h : Avoids (K+2) Q₀ A₀ D₀) :
    (Q₀ 0,A₀ 0)∈initial N K D₀ P :=
  mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le e),Q₀,A₀,w,u,h⟩,
    read_eq (w.row 0 (Nat.zero_le _)) u⟩

#print axioms read_eq
#print axioms per_state
#print axioms initial_mem
end
end SigmaStateList

/-! Aggregate the exact initial pairs and the smaller universal exceptional set. The length is arbitrary above the stated threshold. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}
variable {M₀ : Finset ℚ[X]}

def Mark (N : ℕ) (V : Finset ℚ[X]) (q a : ℕ) :=
  ∃ P∈V,∃ t≤ N^6,P.eval (t:ℚ)=(a:ℚ)*q^2

def Captures (N K : ℕ) (V : Finset ℚ[X]) (J : Finset (ℕ × ℕ)) :=
  ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → Mark N V (Q₀ 0) (A₀ 0) → ∃ i≤ K+2,(Q₀ i,A₀ i)∈J

lemma collect (v : Saving N k D₀) (p : 0< k) (y : N^130≤ K^k)
    (b : M₀.card^(38*k)≤ N) (h : ∀ P∈M₀,P.natDegree=5) :
    (M₀.biUnion (initial N K D₀)).card^(38*k)≤ N^(38*k-1) := by
  rcases M₀.eq_empty_or_nonempty with rfl|a
  · simp [show 38*k≠0 by omega]
  obtain ⟨P,r,e⟩ := exists_max_image M₀ (fun P => (initial N K D₀ P).card) a
  have u := per_state v y (h P r)
  apply (Nat.pow_le_pow_left (card_biUnion_le_card_mul _ _ _ e) _).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul b (le_refl _)).trans
  rw [show 38*k=19*k*2 by ring,pow_mul (initial N K D₀ P).card]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2)).trans
  rw [←pow_mul,←pow_succ',show (19*k-1)*2+1=19*k*2-1 by omega]

theorem pairs (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ V : Finset ℚ[X],V.card^(38*k)≤ N → (∀ P∈V,P.natDegree=5) →
      ∃ J : Finset (ℕ × ℕ),J.card^(76*k)≤ N^(76*k-1) ∧ Captures N K V J := by
  filter_upwards [saving k (by omega),eventually_ge_atTop (2^(76*k))] with N a l
  intro K y V b h
  obtain ⟨D,c,v⟩ := a
  have s := collect v (by omega) y b h
  refine ⟨_,SigmaPrefixList.unite p l D _ c s,?_⟩
  rintro Q₀ A₀ w ⟨P,r,t,m,e⟩
  by_cases u : Avoids (K+2) Q₀ A₀ D
  · exact ⟨0,Nat.zero_le _,mem_union_right _ (mem_biUnion.mpr ⟨P,r,initial_mem w m e u⟩)⟩
  unfold Avoids at u
  push Not at u
  obtain ⟨i,_,j,x⟩ := u
  exact ⟨i,j,mem_union_left _ x⟩

#print axioms collect
#print axioms pairs
end
end SigmaStateList

/-! The state condition is needed at just the initial position of the tested segment. The signed differences and segment lengths use the conventions of the quintic reduction. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}
variable {M₀ : Finset ℚ[X]}

def Signed (N K : ℕ) (W : Finset ℚ[X]) (E : Finset (ℤ × ℤ)) :=
  ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ j,j+(K+3)≤ H →
    Mark N W (Q₀ j) (A₀ j) →
      ∃ i,j≤ i ∧ i< j+(K+3) ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E

theorem signed (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset ℚ[X],W.card^(38*k)≤ N → (∀ P∈W,P.natDegree=5) →
      ∃ E : Finset (ℤ × ℤ),E.card^(76*k)≤ N^(76*k-1) ∧ Signed N K W E := by
  filter_upwards [pairs k p] with N y
  intro K l W m v
  obtain ⟨D,d,u⟩ := y K l W m v
  obtain ⟨E,e,z⟩ := SigmaAtlas.exceptional D
  refine ⟨E,(Nat.pow_le_pow_left e _).trans d,?_⟩
  intro H Q₀ A₀ w j b f
  obtain ⟨i,h,q⟩ := u _ _ (SigmaPrefixList.slice w (i:=j) (by omega)) f
  have g : j+i< H := by omega
  have r := w.row _ g
  exact ⟨j+i,by omega,by omega,z _ _ _ _ q r.primeQ r.primeA (w.step _ g)⟩

#print axioms signed
end
end SigmaStateList

/-! In particular a single visit to any listed cubic cofactor graph or reverse quadratic graph suffices, whether the argument is the smaller or larger prime. -/

namespace SigmaStateList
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
open SigmaShortStart (Follows Matches Avoids Starts budget)
open SigmaLocalLift (Samples)
open SigmaShortStart (Trail Reject)
open SigmaContinuation (Fits Lifted)
open SigmaStateLift (Miss State Meets box)
open SigmaIntegralPaths (Kept within_deg within_eval)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}
variable {E₀ : Finset (ℕ × ℕ)} {ι : Type*}
variable {M₀ : Finset ℚ[X]}

open SigmaTurning (Model View)

lemma parameter (h : Model f) (a : Record f t q b) (s : Row N q b) : t≤ N^6 := by
  have l : q≤ b*q^2 := (Nat.le_self_pow (by decide : (2:ℕ)≠0) _).trans
    (Nat.le_mul_of_pos_left _ s.primeA.pos)
  have m : b≤ b*q^2 := Nat.le_mul_of_pos_right _ (pow_pos s.primeQ.pos _)
  have n := s.size.trans (Nat.pow_le_pow_right (by
    by_contra! y
    have v := s.primeQ.pos
    have r := s.size
    rw [show N=0 by omega,show (0:ℕ)^5=0 by decide] at r
    omega : 0< N) (by decide : 5≤6))
  rcases a.orient h with d|d <;> omega

theorem graphs (k : ℕ) (p : 328≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ K,N^130≤ K^k →
      ∀ W : Finset Frame,W.card^(38*k)≤ N → (∀ f∈W,Model f ∧ total f=5) →
      ∃ E : Finset (ℤ × ℤ),E.card^(76*k)≤ N^(76*k-1) ∧
      ∀ H Q₀ A₀,Run N H Q₀ A₀ → ∀ j,j+(K+3)≤ H →
        View W (Q₀ j) (A₀ j) →
        ∃ i,j≤ i ∧ i< j+(K+3) ∧ ((Q₀ (i+1):ℤ)-Q₀ i,(A₀ (i+1):ℤ)-A₀ i)∈E := by
  filter_upwards [signed k p] with N x
  intro K m W b h
  have g : ∀ P∈W.image start,P.natDegree=5 := by
    intro P r
    obtain ⟨f,u,rfl⟩ := mem_image.mp r
    exact (h f u).1.start_degree.trans (h f u).2
  obtain ⟨D,y,z⟩ := x K m _ ((Nat.pow_le_pow_left card_image_le _).trans b) g
  refine ⟨D,y,?_⟩
  rintro H Q₀ A₀ w j l ⟨f,r,t,v⟩
  exact z H Q₀ A₀ w j l ⟨_,mem_image_of_mem start r,t,
    parameter (h f r).1 v (w.row j (by omega)),by rw [start,eval_mul,eval_pow,v.1,v.2]⟩

#print axioms parameter
#print axioms graphs
end
end SigmaStateList
