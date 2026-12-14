import SigmaLocalLiftAll

/-! A trail is an integral polynomial prefix agreeing with an actual prime run at a single specified input. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def Matches (K : ℕ) (Z : ℕ → Frame) (t : ℕ) (Q₀ A₀ : ℕ → ℕ) :=
  ∀ i≤ K,Record (Z i) t (Q₀ i) (A₀ i)

structure Trail (B K : ℕ) (Z : ℕ → Frame) (L : ℤ) (t : ℕ) (Q₀ A₀ : ℕ → ℕ) : Prop where
  chain : SigmaLocalShape.Chain K B Z L
  fits : Matches K Z t Q₀ A₀

lemma family (g : ∀ i≤ K,Good (Z i)) (w : ∀ i< K,start (Z (i+1))=finish (Z i)) :
    Family 5 K Z := by
  refine ⟨⟨w,?_⟩,fun i h => (g i h).total⟩
  intro i h
  have k := g i h
  unfold Good at k
  omega

lemma Matches.sample (a : Matches K Z t Q₀ A₀) (r : Run N H Q₀ A₀) (l : K≤ H) :
    Sample N K Z t := fun i h => ⟨_,_,r.row i (h.trans l),a i h⟩

lemma finish_value (a : Record f t q b) (y : p*r^2+1=(b+1)*(q^2+q+1)) :
    (finish f).eval (t:ℚ)=(p:ℚ)*r^2 := by
  simp only [finish,eval_sub,eval_mul,eval_add,eval_one,eval_pow,a.1,a.2]
  rw [sub_eq_iff_eq_add]
  exact_mod_cast y.symm

#print axioms family
#print axioms Matches.sample
#print axioms finish_value
end
end SigmaShortStart

/-! Append the polynomial certificate of the next prime pair. Recover regularity from the same single input to handle a possible change in orientation. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

lemma append (a : Trail B K Z L t Q₀ A₀) (n : 23≤ N) (w : Run N H Q₀ A₀)
    (s : K< H) (v : start g=finish (Z K)) (b : Good g)
    (m : Modelled g L) (c : Record g t (Q₀ (K+1)) (A₀ (K+1))) :
    ∃ Y,Trail B (K+1) Y L t Q₀ A₀ := by
  let Y := Function.update Z (K+1) g
  have old (i) (h : i≤ K) : Y i=Z i := Function.update_of_ne (by omega) _ _
  have last : Y (K+1)=g := Function.update_self _ _ _
  have o : Matches (K+1) Y t Q₀ A₀ := by
    intro i p
    rcases Nat.eq_or_lt_of_le p with rfl|l
    · rw [last]
      exact c
    rw [old i (by omega)]
    exact a.fits i (by omega)
  have j : Family 5 (K+1) Y := by
    apply family
    · intro i p
      rcases Nat.eq_or_lt_of_le p with rfl|l
      · rwa [last]
      rw [old i (by omega)]
      exact a.chain.good i (by omega)
    intro i p
    rw [old i (by omega)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with rfl|l
    · rwa [last]
    rw [old (i+1) l]
    exact a.chain.step i l
  refine ⟨Y,⟨SigmaLongPaths.regular n j (o.sample w s),a.chain.toBound,?_⟩,o⟩
  intro i p
  rcases Nat.eq_or_lt_of_le p with rfl|l
  · rw [last]
    exact m
  rw [old i (by omega)]
  exact a.chain.integral i (by omega)

#print axioms append
end
end SigmaShortStart

/-! Avoiding the common list allows indefinite extension up to the end of the run. All branch choices can be made anew after each successful extension. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def Avoids (K : ℕ) (Q₀ A₀ : ℕ → ℕ) (D : Finset (ℕ × ℕ)) :=
  ∀ i,2≤ i → i≤ K → (Q₀ i,A₀ i)∉D

theorem grow (n : 23≤ N) (u : Uniform N B D₀)
    (w : Run N H Q₀ A₀) (a : Avoids H Q₀ A₀ D₀)
    (e : Trail B 2 Z L t Q₀ A₀) (l : 2≤ K) (h : K≤ H) :
    ∃ Y,Trail B K Y L t Q₀ A₀ := by
  induction K, l using Nat.le_induction with
  | base => exact ⟨Z,e⟩
  | succ i l ih =>
    obtain ⟨Y,k⟩ := ih (by omega)
    have p := w.row i (by omega)
    have y := k.fits i le_rfl
    have z := SigmaLocalLift.free u k.chain l le_rfl (by omega) p y (a i l (by omega))
    obtain ⟨g,v,b,m,c⟩ := z.2 L (k.chain.integral _ le_rfl) k.chain.height
      _ _ (w.row _ h) (finish_value y (w.step _ h))
    exact append k n w h v b m c

lemma drop_two (w : SigmaLocalShape.Chain (K+2) B Z L) :
    SigmaLocalShape.Chain K B (fun i => Z (i+2)) L := by
  refine ⟨⟨fun i p => w.good _ (by omega),?_,?_⟩,w.toBound,fun i p => w.integral _ (by omega)⟩
  · intro i p
    exact w.step (i+2) (by omega)
  intro i p
  exact w.pair (i+2) (by omega)

#print axioms grow
#print axioms drop_two
end
end SigmaShortStart

/-! After dropping two rows, safety is automatic off the common exceptional list. A translated return is incompatible with the prime values on the full run. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

theorem impossible (n : 23≤ N) (v : B^68≤ N) (u : Uniform N B D₀)
    (w : Run N (K+2) Q₀ A₀) (a : Avoids (K+2) Q₀ A₀ D₀)
    (e : Trail B 2 Z L t Q₀ A₀) (l : B^130≤ K) : False := by
  obtain ⟨Y,j⟩ := grow n u w a e (by omega : 2≤ K+2) le_rfl
  have b := j.chain.two
  have k : B^62≤ K := (Nat.pow_le_pow_right (by omega : 0< B) (by decide : 62≤130)).trans l
  apply SigmaTranslated.exclusion (drop_two j.chain) l v (t:=t)
  · intro i p
    exact (j.fits.sample w le_rfl) (i+2) (by omega)
  intro i p
  have q : i+2≤ K+2 := by omega
  exact (SigmaLocalLift.free u j.chain (by omega : 2≤ i+2) q (by omega) (w.row _ q)
    (j.fits _ q) (a _ (by omega) q)).1

theorem hit (n : 23≤ N) (b : 2≤ B) (v : B^68≤ N) (y : EntryBound N B) :
    ∃ D : Finset (ℕ × ℕ),D.card≤ B^327 ∧
      ∀ K,B^130≤ K → ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ →
      ∀ Z L t,Trail B 2 Z L t Q₀ A₀ →
        ∃ i,2≤ i ∧ i≤ K+2 ∧ (Q₀ i,A₀ i)∈D := by
  have l := (Nat.le_self_pow (by decide : (68:ℕ)≠0) B).trans v
  obtain ⟨D,c,u⟩ := SigmaLocalLift.all_charts b l y
  refine ⟨D,c,?_⟩
  intro K h Q₀ A₀ w Z L t e
  by_contra! a
  exact impossible n v u w a e h

#print axioms impossible
#print axioms hit
end
end SigmaShortStart

/-! Keep one original input explicitly in the lattice selection of SigmaLongPaths. This allows us to carry information about its prime run beyond the given polynomial prefix. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

open SigmaLongPaths (regular joint adjust_family adjust_samples lead_small)

theorem keep (h : ℕ) (h₀ : 3≤ h) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family 5 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      N^(h-1)< S.card^h →
      ∃ u v t : ℕ,∃ L : ℤ,u+v*t∈S ∧
        Regular K (fun i => adjust u v (Z i)) ∧ IntegralPath K (fun i => adjust u v (Z i)) L ∧
        L≠0 ∧ L.natAbs^h< N^6 := by
  filter_upwards [SigmaIntegralPaths.keep 5 (5*(2*h)) (by decide) (by omega),
    eventually_ge_atTop (SigmaLattice.cost 5^(2*h)),eventually_ge_atTop 23,
    eventually_ge_atTop ((2^5)^(5*(2*h)))] with N c w n r
  intro K Z y S a p
  have s : ¬S.card^(5*(2*h))≤ N*(2^5)^(5*(2*h)) :=
    fun v => (not_le.mpr p) (SigmaIntegralPaths.sparse (by omega) (by decide : 1≤5) r v)
  have j : 5< S.card := by
    by_contra! e
    exact s ((Nat.pow_le_pow_left (e.trans (by decide : 5≤2^5)) _).trans
      (Nat.le_mul_of_pos_left _ (by omega)))
  have v (t) (k : t∈S) : t≤ N^2 ∧ SigmaLattice.IntegralAt (start (Z 0)) t := by
    obtain ⟨b,x,g,_⟩ := SigmaIntegralPaths.initial a k
    exact ⟨b,x,by simpa using g⟩
  obtain ⟨T,u,l,z,b⟩ := c _ y.degree_start S j v
  have i : 2^5≤ T.card := by
    by_contra! o
    exact s (b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left o.le _)))
  obtain ⟨L,k,x,d⟩ := joint (by decide) y a i z
  have e := lead_small h₀ k p (SigmaIntegralPaths.original x b w)
  obtain ⟨t,m⟩ := card_pos.mp (show 0< T.card by omega)
  exact ⟨u,l,t,L,z.from_set _ m,regular n (adjust_family y u z.pos) (adjust_samples a z m),d,k,e⟩

lemma matches_adjust (e : Matches K Z (u+v*t) Q₀ A₀) :
    Matches K (fun i => adjust u v (Z i)) t Q₀ A₀ := by
  intro i j
  simpa only [adjust,Record,SigmaIntegralPaths.within_eval] using e i j

lemma weaker (p : Bound m L) (b : m≤ B) : Bound B L :=
  ⟨p.two.trans b,p.nz,p.height.trans b,p.error.trans (Nat.pow_le_pow_left b 2)⟩

#print axioms keep
#print axioms matches_adjust
#print axioms weaker
end
end SigmaShortStart

/-! Set one common coefficient bound for every starting path at scale N. The length estimate depends only on that scale. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def budget (k N : ℕ) := Nat.nthRoot k N

lemma fits (g : 0< k) (s : (2^k)^19≤ N) (l : L≠0) (p : L.natAbs^(19*k)< N^6) :
    Bound (budget k N) L :=
  weaker (SigmaLongPaths.scale l)
    ((Nat.le_nthRoot_iff g.ne').mpr (SigmaSmallSteps.budget s p))

lemma max_pow (g : 0< k) (N : ℕ) : (budget k N)^k≤ N :=
  (Nat.le_nthRoot_iff g.ne').mp le_rfl

lemma length (g : 0< k) (h : N^130≤ K^k) : (budget k N)^130≤ K := by
  apply (Nat.pow_le_pow_iff_left g.ne').mp
  rw [←pow_mul,mul_comm,pow_mul]
  exact (Nat.pow_le_pow_left (max_pow g N) 130).trans h

lemma cost (g : 0< k) (h : m≤(budget k N)^d) : m^k≤ N^d := by
  apply (Nat.pow_le_pow_left h k).trans
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (max_pow g N) d

def Reject (N K : ℕ) (Z : ℕ → Frame) (D : Finset (ℕ × ℕ)) (t : ℕ) :=
  ∃ Q₀ A₀,Run N (K+2) Q₀ A₀ ∧ Matches 2 Z t Q₀ A₀ ∧ Avoids (K+2) Q₀ A₀ D

def inputs (N K : ℕ) (Z : ℕ → Frame) (D : Finset (ℕ × ℕ)) :=
  (range (N^2+1)).filter (Reject N K Z D)

lemma realized (N K : ℕ) (Z : ℕ → Frame) (D : Finset (ℕ × ℕ)) :
    Realized N 2 Z (inputs N K Z D) := by
  intro t h
  obtain ⟨a,Q₀,A₀,w,x,_⟩ := mem_filter.mp h
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a),x.sample w (by omega)⟩

#print axioms fits
#print axioms max_pow
#print axioms length
#print axioms cost
#print axioms realized
end
end SigmaShortStart

/-! Separate the long-run argument from the one-step input. The exceptional list is shared by every pair of transitions and every admissible run length at this scale. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

def Starts (k N : ℕ) :=
  ∃ D : Finset (ℕ × ℕ),D.card^k≤ N^327 ∧
    ∀ K,N^130≤ K^k → ∀ Z,Family 5 2 Z → (inputs N K Z D).card^(19*k)≤ N^(19*k-1)

set_option exponentiation.threshold 512 in
theorem short (k : ℕ) (p : 68≤ k) :
    ∀ᶠ N : ℕ in atTop,EntryBound N (budget k N) → Starts k N := by
  filter_upwards [keep (19*k) (by omega),eventually_ge_atTop ((2^k)^19),
    eventually_ge_atTop (2^k),eventually_ge_atTop 23] with N y s b n
  intro z
  have g : 0< k := by omega
  have j : 2≤ budget k N := (Nat.le_nthRoot_iff g.ne').mpr b
  have o : (budget k N)^68≤ N :=
    (Nat.pow_le_pow_right (by omega : 0< budget k N) p).trans (max_pow g N)
  obtain ⟨D,c,h⟩ := hit n j o z
  refine ⟨D,cost g c,?_⟩
  intro K v Z w
  by_contra! t
  obtain ⟨u,l,x,L,i,m,a,r,e⟩ := y 2 Z w _ (realized N K Z D) t
  obtain ⟨_,Q₀,A₀,q,d,f⟩ := mem_filter.mp i
  have j₀ : Trail (budget k N) 2 (fun j => adjust u l (Z j)) L x Q₀ A₀ :=
    ⟨⟨m,fits g s r e,a⟩,matches_adjust d⟩
  obtain ⟨i,l,b,t⟩ := h K (length g v) Q₀ A₀ q _ _ _ j₀
  exact f i l b t

#print axioms short
end
end SigmaShortStart

/-! For a list of rational prefixes, collect only the initial pairs coming from runs missing the universal exceptional set. No polynomial model for later rows is assumed. -/

namespace SigmaShortStart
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

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {W : Finset Frame} {Y : Finset ℕ}
variable {D₀ : Finset (ℕ × ℕ)}
variable {Q₀ A₀ : ℕ → ℕ} {H : ℕ}

open SigmaTurning (pick)

def Follows (N : ℕ) (W : Finset (ℕ → Frame)) (Q₀ A₀ : ℕ → ℕ) :=
  ∃ Z∈W,∃ t≤ N^2,Matches 2 Z t Q₀ A₀

theorem collect (g : Starts k N) (p : 0< k) (y : N^130≤ K^k)
    (W : Finset (ℕ → Frame)) (b : W.card^(38*k)≤ N) (v : ∀ Z∈W,Family 5 2 Z) :
    ∃ D E : Finset (ℕ × ℕ),D.card^k≤ N^327 ∧ E.card^(38*k)≤ N^(38*k-1) ∧
    ∀ Q₀ A₀,Run N (K+2) Q₀ A₀ → Follows N W Q₀ A₀ →
      Avoids (K+2) Q₀ A₀ D → (Q₀ 0,A₀ 0)∈E := by
  obtain ⟨D,c,z⟩ := g
  let M := fun Z : ℕ → Frame => (inputs N K Z D).image (pick (Z 0))
  refine ⟨D,W.biUnion M,c,?_,?_⟩
  · rcases W.eq_empty_or_nonempty with rfl|h
    · simp [show 38*k≠0 by omega]
    obtain ⟨Z,r,e⟩ := exists_max_image W (fun Z => (M Z).card) h
    have a := z K y Z (v Z r)
    have l := card_biUnion_le_card_mul W M _ e
    apply (Nat.pow_le_pow_left (l.trans (Nat.mul_le_mul_left _ card_image_le)) _).trans
    rw [mul_pow]
    apply (Nat.mul_le_mul b (le_refl _)).trans
    rw [show 38*k=19*k*2 by ring,pow_mul (inputs N K Z D).card]
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2)).trans
    rw [←pow_mul,←pow_succ',show (19*k-1)*2+1=19*k*2-1 by omega]
  rintro Q₀ A₀ q ⟨Z,r,t,l,h⟩ a
  exact mem_biUnion.mpr ⟨Z,r,mem_image.mpr
    ⟨t,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le l),Q₀,A₀,q,h,a⟩,
      (h 0 (Nat.zero_le _)).pick_eq⟩⟩

#print axioms collect
end
end SigmaShortStart
