import SigmaQuinticOffsetsAll

/-! Substituting a polynomial with denominator c into an integral polynomial of degree at most d costs at most the d-th power of c. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

theorem scale (h : Whole P) (e : P.natDegree≤ d) (a : Whole (C (D:ℚ)*Q)) :
    ∃ F,Represents F (D^d) (P.comp Q) := by
  obtain ⟨F,g⟩ := h
  obtain ⟨G,b⟩ := a
  have k : F.natDegree≤ d := (Models.degree g).trans_le e
  refine ⟨∑ i ∈ range (F.natDegree+1), C (F.coeff i*(D:ℤ)^(d-i))*G^i,?_⟩
  unfold Represents
  rw [←g,congrArg (Polynomial.map (Int.castRingHom ℚ)) F.as_sum_range_C_mul_X_pow,
    Polynomial.map_sum,Polynomial.map_sum,Polynomial.sum_comp,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i h
  have z : i≤ d := (Nat.le_of_lt_succ (mem_range.mp h)).trans k
  simp only [Polynomial.map_mul,Polynomial.map_pow,map_C,Polynomial.map_X,b,
    Int.coe_castRingHom,Int.cast_natCast,Nat.cast_pow,
    mul_comp,C_comp,pow_comp,X_comp,map_mul,map_pow,mul_pow]
  rw [mul_assoc (C ((F.coeff i:ℤ):ℚ)),←mul_assoc (C (D:ℚ)^(d-i)),←pow_add,
    Nat.sub_add_cancel z,mul_left_comm]

#print axioms scale
end
end SigmaRationalMesh

/-! Separate two rational factors of an integral state from just one sample whose values are coprime to the common denominator. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

lemma content (h : Represents F D P) (v : P.eval 0=(a:ℚ)) :
    F.content.natAbs∣D*a := by
  have b := SigmaIntegralPaths.content_value F (0:ℕ)
  rw [h.eval (t:=0) (x:=(a:ℤ)) (by simpa using v),←Int.natAbs_dvd_natAbs,
    Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at b
  exact b

lemma cancel_nat (h : Represents F D P) (p : 0< D) (v : D∣F.content.natAbs) :
    Whole P := by
  have u : (D:ℤ)∣F.content := by
    rwa [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact SigmaIntegralPaths.cancel p h (dvd_content_iff_C_dvd.mp u)

theorem separate (e : Represents F D P) (y : Represents G D Q) (p : 0< D)
    (v : P.eval 0=(a:ℚ)) (u : Q.eval 0=(q:ℚ)) (ha : D.Coprime a) (hq : D.Coprime q)
    (s : Whole (P*Q^2)) : Whole P ∧ Whole Q := by
  have r := dvd_content_iff_C_dvd.mpr (SigmaIntegralPaths.product e y s)
  rw [content_mul,sq G,content_mul,←sq,←Int.natAbs_dvd_natAbs,
    Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,Int.natAbs_natCast] at r
  constructor
  · apply cancel_nat e p
    have w := r.trans (Nat.mul_dvd_mul_left _ (pow_dvd_pow_of_dvd (content y u) 2))
    rw [mul_pow,mul_left_comm, mul_comm D (D^2)] at w
    exact (hq.pow_right 2).dvd_of_dvd_mul_right
      ((Nat.dvd_of_mul_dvd_mul_left (pow_pos p 2)) w)
  · apply cancel_nat y p
    have w := r.trans (Nat.mul_dvd_mul_right (content e v) _)
    rw [mul_assoc D a,mul_comm a] at w
    have b := (ha.pow_left 2).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left p w)
    exact (Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0)).mp b

#print axioms content
#print axioms cancel_nat
#print axioms separate
end
end SigmaRationalMesh

/-! Integrality propagates from one state along the changed polynomial path. The sample at zero supplies cancellation at every row. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

def Grid (N t : ℕ) (Q : ℚ[X]) :=
  Q.eval 0=(t:ℚ) ∧ ∃ D : ℕ,0< D ∧ D≤ N ∧ Whole (C (D:ℚ)*Q)

lemma small (e : D≤ N) (p : 0< D) (h : a.Prime) (v : N< a) : (D^5).Coprime a :=
  (Nat.Coprime.symm (h.coprime_iff_not_dvd.mpr
    (fun x => (not_le.mpr (e.trans_lt v)) (Nat.le_of_dvd p x)))).pow_left 5

lemma row (h : Good f) (z : Modelled f L) (m : Grid N t Q) (r : Row N q a)
    (j : Record f t q a) (s : Whole (start (pull Q f))) :
    Whole (pull Q f).1 ∧ Whole (pull Q f).2 := by
  obtain ⟨F,G,b⟩ := z
  obtain ⟨k,D,p,e,w⟩ := m
  obtain ⟨I,x⟩ := scale (P:=f.1) (d:=5) ⟨F,b.base⟩
    (by rcases h with h|h <;> omega) w
  obtain ⟨J,y⟩ := scale (P:=f.2) (d:=5) ⟨G,b.cofactor⟩
    (by rcases h with h|h <;> omega) w
  exact (separate y x (pow_pos p _) (by rw [eval_comp,k,j.2]) (by rw [eval_comp,k,j.1])
    (small e p r.primeA r.lowA) (small e p r.primeQ r.lowQ) s).symm

theorem integral (w : Chain K B Z L) (r : Sample N K Z t) (m : Grid N t Q)
    (s : Whole (start (pull Q (Z i)))) (a : i≤ j) (b : j≤ K) :
    Whole (pull Q (Z j)).1 ∧ Whole (pull Q (Z j)).2 := by
  induction j, a using Nat.le_induction with
  | base =>
    obtain ⟨q,u,y,c⟩ := r _ b
    exact row (w.good _ b) (w.integral _ b) m y c s
  | succ j _ ih =>
    obtain ⟨q,u,y,c⟩ := r _ b
    apply row (w.good _ b) (w.integral _ b) m y c
    rw [SigmaQuinticOffsets.step_pull (w.step _ b) Q]
    exact SigmaIntegralPaths.next_whole (ih (by omega)).1 (ih (by omega)).2

#print axioms small
#print axioms row
#print axioms integral
end
end SigmaRationalMesh

/-! The inverse of an integral linear coordinate has denominator the absolute value of its slope. This also gives a common denominator for the normalized state. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

lemma whole_comp (a : Whole P) (b : Whole Q) : Whole (P.comp Q) := by
  obtain ⟨F,h⟩ := a
  obtain ⟨G,k⟩ := b
  exact ⟨F.comp G,by rw [Polynomial.map_comp,h,k]⟩

lemma absolute (h : Whole (C (c:ℚ)*P)) : Whole (C (c.natAbs:ℚ)*P) := by
  obtain ⟨F,e⟩ := h
  rcases le_total 0 c with j|j
  · have g : (c.natAbs:ℚ)=(c:ℚ) := by rw [←Int.cast_natCast,show (c.natAbs:ℤ)=c by omega]
    exact ⟨F,by rw [e,g]⟩
  have g : (c.natAbs:ℚ)= -(c:ℚ) := by rw [←Int.cast_natCast,show (c.natAbs:ℤ)= -c by omega,Int.cast_neg]
  exact ⟨-F,by rw [Polynomial.map_neg,e,g,map_neg,neg_mul]⟩

lemma axis_clear (m : Models F P) (n : P.natDegree=1) :
    Whole (C (F.leadingCoeff.natAbs:ℚ)*invLine P) := by
  apply absolute
  have l : P.coeff 1=(F.leadingCoeff:ℚ) := by
    simpa only [leadingCoeff,n] using m.lc
  have u : P.coeff 0=(F.coeff 0:ℚ) := by rw [←m,coeff_map];rfl
  have t : (F.leadingCoeff:ℚ)≠0 := m.lc ▸ leadingCoeff_ne_zero.mpr
    (SigmaTurning.nz_polynomial (by omega))
  refine ⟨X-C (F.coeff 0),?_⟩
  rw [Polynomial.map_sub,map_C,Polynomial.map_X,invLine,l,u,←mul_assoc,←map_mul,
    mul_inv_cancel₀ t,map_one,one_mul]
  rfl

lemma whole_start (m : Modelled f L) : Whole (start f) := by
  obtain ⟨F,G,h⟩ := m
  exact ⟨G*F^2,by rw [Polynomial.map_mul,Polynomial.map_pow,h.base,h.cofactor];rfl⟩

lemma degree_start (h : Good f) : (start f).natDegree=5 := by
  unfold Good at h
  rw [start,natDegree_mul (SigmaTurning.nz_polynomial (by omega))
    (pow_ne_zero 2 (SigmaTurning.nz_polynomial (by omega))),natDegree_pow]
  omega

lemma normalized (p : Good f) (v : Modelled f L) (m : Models F (axis f)) :
    ∃ G,Represents G (F.leadingCoeff.natAbs^5) (start (norm f)) := by
  have h := scale (whole_start v) (degree_start p).le (axis_clear m p.pick.1)
  simpa only [start,mul_comp,pow_comp,SigmaQuinticOffsets.norm,pull] using h

#print axioms whole_comp
#print axioms absolute
#print axioms axis_clear
#print axioms whole_start
#print axioms degree_start
#print axioms normalized
end
end SigmaRationalMesh

/-! A lattice with at least two nodes permits the signed step in either temporal direction. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

def line (u : ℕ) (z : ℤ) : ℚ[X] := C (u:ℚ)+C (z:ℚ)*X

lemma line_whole (u : ℕ) (z : ℤ) : Whole (line u z) := by
  exact ⟨C (u:ℤ)+C z*X,by simp [line]⟩

lemma flip (h : Whole (within P u z.natAbs)) : Whole (P.comp (line u z)) := by
  rcases le_total 0 z with k|k
  · have e : (z.natAbs:ℚ)=(z:ℚ) := by rw [←Int.cast_natCast,show (z.natAbs:ℤ)=z by omega]
    simpa only [within,affine,SigmaLattice.line,line,Polynomial.map_add,Polynomial.map_mul,map_C,
      Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,e] using h
  have e : (z.natAbs:ℚ)= -(z:ℚ) := by
    rw [←Int.cast_natCast,show (z.natAbs:ℤ)= -z by omega,Int.cast_neg]
  have r : Whole (-X : ℚ[X]) := ⟨-X,by simp⟩
  simpa only [within,affine,SigmaLattice.line,line,Polynomial.map_add,Polynomial.map_mul,map_C,
      Polynomial.map_X,Int.coe_castRingHom,Int.cast_natCast,e,comp_assoc,add_comp,mul_comp,
      C_comp,X_comp,map_neg,neg_comp,neg_mul_neg]
    using whole_comp h r

theorem aligned (p : 0< D) (e : Represents F D P) (n : P.natDegree≤ d)
    (h : ∀ a∈S,SigmaLattice.IntegralAt P a) (l : D.divisors.card^d< S.card) :
    ∃ U⊆S,1< U.card ∧ ∀ a∈U,∀ b∈U,Whole (P.comp (line a ((b:ℤ)-a))) := by
  have g : SigmaLattice.Values F D S := by
    intro a j
    obtain ⟨c,v⟩ := h a j
    exact ⟨c,e.eval v⟩
  obtain ⟨U,t,b,v,_,w,q⟩ := SigmaLattice.extract p ((e.deg p).trans_le n) g
  refine ⟨U,t,?_,?_⟩
  · by_contra! z
    exact (not_le.mpr l) (b.trans (by simpa using (Nat.mul_le_mul_right (D.divisors.card^d) z)))
  intro a j y k
  apply flip
  apply SigmaIntegralPaths.within_whole p e
  apply q a j
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (w y k a j)

#print axioms line_whole
#print axioms flip
#print axioms aligned
end
end SigmaRationalMesh

/-! Distinct visits to one normalized state have distinct nodes since actual states increase strictly. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

def node (f : Frame) (t : ℕ) := ((axis f).eval (t:ℚ)).num.toNat

lemma node_value (h : Sample N K Z t) (b : i≤ K) :
    (axis (Z i)).eval (t:ℚ)=(node (Z i) t:ℚ) := by
  obtain ⟨q,a,_,e,u⟩ := h i b
  unfold node axis
  split
  · simp [e]
  simp [u]

lemma at_node (w : Regular K Z) (h : Sample N K Z t) (b : i≤ K)
    (e : norm (Z i)=g) :
    (start g).eval (node (Z i) t:ℚ)=(start (Z i)).eval (t:ℚ) := by
  rw [←e,←node_value h b,←eval_comp,SigmaQuinticOffsets.state (w.good _ b)]

lemma represents_node (w : Regular K Z) (h : Sample N K Z t) (b : i≤ K)
    (e : norm (Z i)=g) : SigmaLattice.IntegralAt (start g) (node (Z i) t) := by
  obtain ⟨q,a,_,v,u⟩ := h i b
  refine ⟨(a:ℤ)*q^2,?_⟩
  rw [at_node w h b e,start,eval_mul,eval_pow,v,u]
  push_cast
  rfl

lemma ordered (w : Regular K Z) (h : Sample N K Z t) (a : i< j) (b : j≤ K) :
    (start (Z i)).eval (t:ℚ)<(start (Z j)).eval (t:ℚ) := by
  induction j,a using Nat.le_induction with
  | base => exact SigmaTranslated.grow w h b
  | succ j _ ih => exact (ih (by omega)).trans (SigmaTranslated.grow w h b)

lemma distinct (w : Regular K Z) (h : Sample N K Z t)
    (m : ∀ i∈T,i≤ K ∧ norm (Z i)=g) :
    Set.InjOn (fun i => node (Z i) t) (↑T : Set ℕ) := by
  intro i x j y e
  have v := at_node w h (m i x).1 (m i x).2
  have u := at_node w h (m j y).1 (m j y).2
  have k : (start (Z i)).eval (t:ℚ)=(start (Z j)).eval (t:ℚ) := by
    rw [←v,←u,show node (Z i) t=node (Z j) t from e]
  rcases lt_trichotomy i j with l|l|l
  · exact False.elim ((ordered w h l (m j y).1).ne k)
  · exact l
  exact False.elim ((ordered w h l (m i x).1).ne k.symm)

#print axioms node_value
#print axioms at_node
#print axioms represents_node
#print axioms ordered
#print axioms distinct
end
end SigmaRationalMesh

/-! Pigeonhole the visits on one lattice and sort two of the retained nodes by the time of the visit. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

def step (f g : Frame) (t : ℕ) : ℤ := (node g t:ℤ)-node f t

structure Paired (f g : Frame) (t : ℕ) : Prop where
  slope : (axis f).leadingCoeff=(axis g).leadingCoeff
  same : norm f=norm g
  diff : step f g t≠0
  whole : Whole ((start (norm f)).comp (line (node f t) (step f g t)))

lemma select (w : Chain K B Z L) (h : Sample N K Z t) (a : H≤ K)
    (b : size L^5< T.card) (m : ∀ i∈T,i< H ∧ view (Z i)=(w₀,g)) :
    ∃ i j,i< j ∧ j< H ∧ Paired (Z i) (Z j) t := by
  have k (i) (r : i∈T) : i≤ K ∧ norm (Z i)=g :=
    ⟨(m i r).1.le.trans a,congrArg Prod.snd (m i r).2⟩
  obtain ⟨i,r⟩ := card_pos.mp (show 0< T.card by omega)
  have p := (k i r).1
  have y := w.good i p
  obtain ⟨F,e,v⟩ := w.axis_model p
  obtain ⟨G,d⟩ := normalized y (w.integral i p) e
  rw [(k i r).2] at d
  have u : 0< F.leadingCoeff.natAbs^5 :=
    pow_pos (Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero w.nz v)) _
  have j : (start g).natDegree≤5 := by
    rw [←(k i r).2]
    exact (degree_start (SigmaQuinticOffsets.good_pull y (inverse y.pick.1).2.2)).le
  let S := T.image (fun j => node (Z j) t)
  have y₀ : ∀ x∈S,SigmaLattice.IntegralAt (start g) x := by
    intro x l
    obtain ⟨z,c,rfl⟩ := mem_image.mp l
    exact represents_node w.toRegular h (k z c).1 (k z c).2
  have o : S.card=T.card := card_image_of_injOn (distinct w.toRegular h k)
  obtain ⟨U,c,l,z⟩ := aligned u d j y₀
    ((Nat.pow_le_pow_left (SigmaQuinticOffsets.divisors v w.nz) 5).trans_lt (b.trans_eq o.symm))
  obtain ⟨x,xu,y,yu,ne⟩ := one_lt_card.mp l
  obtain ⟨s,m₁,rfl⟩ := mem_image.mp (c xu)
  obtain ⟨r,m₂,rfl⟩ := mem_image.mp (c yu)
  have pair (i j) (r : i∈T) (s : j∈T) (v : node (Z i) t∈U)
      (q : node (Z j) t∈U) (n : node (Z i) t≠node (Z j) t) :
      Paired (Z i) (Z j) t := by
    refine ⟨congrArg Prod.fst ((m i r).2.trans (m j s).2.symm),
      (k i r).2.trans (k j s).2.symm,?_,?_⟩
    · unfold step
      omega
    rw [(k i r).2]
    exact z _ v _ q
  rcases lt_trichotomy s r with e|e|e
  · exact ⟨s,r,e,(m r m₂).1,pair _ _ m₁ m₂ xu yu ne⟩
  · subst r
    exact (ne rfl).elim
  exact ⟨r,s,e,(m s m₁).1,pair _ _ m₂ m₁ yu xu ne.symm⟩

theorem pair (w : Chain K B Z L) (h : Sample N K Z t) (a : 2*width L+1≤ K) :
    ∃ i j,i< j ∧ j<2*width L ∧ Paired (Z i) (Z j) t := by
  obtain ⟨T,⟨z,g⟩,b,m⟩ := SigmaQuinticOffsets.visits w a
  exact select w h (by omega) b m

#print axioms select
#print axioms pair
end
end SigmaRationalMesh

/-! Reparametrize at the first node in units of the signed difference, allowing a rational displacement in the old variable. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

def chart (f : Frame) (t : ℕ) (z : ℤ) :=
  (invLine (axis f)).comp (line (node f t) z)

lemma axis_chart (h : Good f) (t : ℕ) (z : ℤ) :
    (axis f).comp (chart f t z)=line (node f t) z := by
  rw [chart,←comp_assoc,(inverse h.pick.1).1,X_comp]

lemma chart_eval (h : Good f) (t : ℕ) (z : ℤ) (x : ℚ) :
    (axis f).eval ((chart f t z).eval x)=(node f t:ℚ)+(z:ℚ)*x := by
  rw [←eval_comp,axis_chart h,line,eval_add,eval_C,eval_mul,eval_C,eval_X]

lemma displacement (b : Good f) (e : (axis f).eval (t:ℚ)=(node f t:ℚ))
    (m : Models F (axis f)) (z : ℤ) (x : ℚ) :
    (F.leadingCoeff:ℚ)*((chart f t z).eval x-t)=(z:ℚ)*x := by
  have h := chart_eval b t z x
  rw [←e,affine_value m b.pick.1,affine_value m b.pick.1] at h
  linear_combination h

lemma grid (w : Chain K B Z L) (h : Sample N K Z t) (n : B≤ N) (p : i≤ K) (z : ℤ) :
    Grid N t (chart (Z i) t z) := by
  obtain ⟨F,m,v⟩ := w.axis_model p
  have b := w.good i p
  have a := ne_zero_of_dvd_ne_zero w.nz v
  refine ⟨?_,F.leadingCoeff.natAbs,Int.natAbs_pos.mpr a,
    (Int.natAbs_le_of_dvd_ne_zero v w.nz).trans (w.height.trans n),?_⟩
  · have x := displacement b (node_value h p) m z 0
    rw [mul_zero] at x
    exact sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left (by exact_mod_cast a))
  have u := whole_comp (axis_clear m b.pick.1) (line_whole (node (Z i) t) z)
  rwa [mul_comp,C_comp] at u

lemma Paired.start (p : Paired f g t) :
    Whole (SigmaTurning.start (pull (chart f t (step f g t)) f)) := by
  simpa only [SigmaTurning.start,pull,chart,SigmaQuinticOffsets.norm,
    mul_comp,pow_comp,comp_assoc] using p.whole

#print axioms axis_chart
#print axioms chart_eval
#print axioms displacement
#print axioms grid
#print axioms Paired.start
end
end SigmaRationalMesh

/-! At two matching visits, one step on the new grid exactly translates both coordinates. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

lemma advance (h : P.natDegree=1) (x y : ℚ) :
    P.eval x=P.eval y+P.leadingCoeff*(x-y) := by
  have v (w : ℚ) : P.eval w=P.coeff 1*w+P.coeff 0 := by
    have e := congrArg (eval w) (SigmaLocalShape.affine h.le)
    simpa only [eval_add,eval_C,eval_mul,eval_X] using e
  rw [v,v,leadingCoeff,h]
  ring

lemma Paired.moves (p : Paired f g t) (a : Good f) (b : Good g)
    (e : (axis f).eval (t:ℚ)=(node f t:ℚ))
    (d : (axis g).eval (t:ℚ)=(node g t:ℚ)) (x : ℚ) :
    (axis g).eval ((chart f t (step f g t)).eval x)=
      (axis f).eval ((chart f t (step f g t)).eval (x+1)) := by
  have h := chart_eval a t (step f g t) x
  rw [advance a.pick.1 _ t,e] at h
  rw [advance b.pick.1 _ t,d,←p.slope,chart_eval a]
  unfold step at h ⊢
  push_cast at h ⊢
  linear_combination h

theorem Paired.returns (p : Paired f g t) (a : Good f) (b : Good g)
    (e : (axis f).eval (t:ℚ)=(node f t:ℚ))
    (d : (axis g).eval (t:ℚ)=(node g t:ℚ)) :
    Return (pull (chart f t (step f g t)) f) (pull (chart f t (step f g t)) g) 1 := by
  let P := chart f t (step f g t)
  intro m
  have y := values b (P.eval (m:ℚ))
  have z := values a (P.eval ((m:ℚ)+1))
  rw [←p.same,p.moves a b e d] at y
  simpa only [pull,eval_comp,Int.cast_add,Int.cast_one,P] using
    And.intro (y.1.symm.trans z.1) (y.2.symm.trans z.2)

#print axioms advance
#print axioms Paired.moves
#print axioms Paired.returns
end
end SigmaRationalMesh

/-! Estimate the integer step by evaluating the two parallel axes at nearby integral centers. -/

namespace SigmaRationalMesh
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
open SigmaSmallSteps (Pick choose_axis affine_zero affine_value norm_dvd next_zero scaled contact)
open SigmaQuinticOffsets (pull view norm size values width)
open SigmaLattice (Represents)
open SigmaLocalShape (Chain)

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
variable {r₂ r₃ : Frame} {α₀ β₀ : ℚ} {k₀ k₁ : ℤ} {i₀ j₀ : Bool}
variable {W₀ W₁ : ℚ[X]} {J₀ : ℤ[X]}

lemma bound (w : Chain K B Z L) (h : Sample N K Z t)
    (a : i≤ j) (b : j≤ K) (l : j≤ B^62) (p : Paired (Z i) (Z j) t) :
    (step (Z i) (Z j) t).natAbs≤ B^69 := by
  obtain ⟨V,k⟩ := w.centers
  obtain ⟨x,e,u⟩ := k i (a.trans b)
  obtain ⟨y,d,v⟩ := k j b
  obtain ⟨F,m,r⟩ := w.axis_model (a.trans b)
  have ci := advance (w.good i (a.trans b)).pick.1 (t:ℚ) (V i)
  have cj := advance (w.good j b).pick.1 (t:ℚ) (V j)
  rw [node_value h (a.trans b),e,m.lc] at ci
  rw [node_value h b,d,←p.slope,m.lc] at cj
  have z : step (Z i) (Z j) t=y-x+F.leadingCoeff*(V i-V j) := by
    unfold step
    apply Int.cast_injective (α:=ℚ)
    push_cast
    linear_combination cj-ci
  have t₀ : F.leadingCoeff.natAbs≤ B := (Int.natAbs_le_of_dvd_ne_zero r w.nz).trans w.height
  have o := (w.spread k a b).trans (Nat.mul_le_mul_right _ l)
  rw [←pow_add] at o
  have q : (F.leadingCoeff*(V i-V j)).natAbs≤ B^67 := by
    rw [Int.natAbs_mul,pow_succ' B 66]
    exact Nat.mul_le_mul t₀ o
  have s := SigmaTranslated.plus w.two (by decide : 1≤67)
  have g := SigmaTranslated.plus w.two (by decide : 1≤68)
  rw [pow_one,show 67+1=68 by decide] at s
  rw [pow_one,show 68+1=69 by decide] at g
  rw [z]
  have f := Int.natAbs_add_le (y-x) (F.leadingCoeff*(V i-V j))
  have c : (y-x).natAbs≤ B+B := by omega
  omega

#print axioms bound
end
end SigmaRationalMesh
