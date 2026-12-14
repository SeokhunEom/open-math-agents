import SigmaShortProgressionAll

/-! At a zero of either next coordinate, the norm of a linear base or the translated numerator of a linear cofactor divides the fifth power of the next slope. -/

namespace SigmaQuinticOffsets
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

lemma plus (m : Models F f.1) (h : f.1.natDegree=2)
    (k : (s:ℚ)*w₀=z) (e : (finish f).eval w₀=0) (b : (s:ℚ)*f.2.eval w₀=x) :
    x+s∣s^5 := by
  obtain ⟨y,j⟩ := scaled m k
  rw [h] at j
  refine ⟨y^2+y*s^2+s^4,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←j,←b]
  linear_combination -(s:ℚ)^5*(contact e)

def Offset (L s x : ℤ) :=
  (x^2+x*s+s^2∣L^5) ∨ (x+s∣L^5)

theorem divides (p : Good f) (m : IntegralRow f L F G) (k : (s:ℚ)*w₀=z)
    (a : s∣L) (e : (finish f).eval w₀=0) (b : (s:ℚ)*(axis f).eval w₀=x) :
    Offset L s x := by
  have t := pow_dvd_pow_of_dvd a 5
  rcases p with ⟨h,u⟩|⟨h,u⟩
  · left
    have j : (s:ℚ)^f.1.natDegree*f.1.eval w₀=x := by simpa [axis,h] using b
    have i := norm_dvd m.cofactor k e j
    rw [h,pow_one,total,h,u] at i
    exact dvd_trans i t
  · right
    exact dvd_trans (plus m.base h k e (by simpa [axis,h] using b)) t

#print axioms plus
#print axioms divides
end
end SigmaQuinticOffsets

/-! The two possible forms of a numerator have a common finite list with at most three options per signed divisor. -/

namespace SigmaQuinticOffsets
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

def digits (L : ℤ) := SigmaQuartic.choices (L^5)
def size (L : ℤ) := 2*((L^5).natAbs^2).divisors.card

lemma digits_card (L : ℤ) : (digits L).card≤ size L := SigmaQuartic.choices_card _

lemma digit (l : L≠0) (v : x∣L^5) : x∈digits L := by
  exact SigmaQuartic.mem_choices (pow_ne_zero 5 l)
    (dvd_trans v (dvd_pow_self _ (by decide : 2≠0)))

lemma factor (l : L≠0) (v : x∣L) : x∈digits L :=
  digit l (dvd_trans v (dvd_pow_self _ (by decide : 5≠0)))

def Roots (s y : ℤ) (i : Bool) (x : ℤ) :=
  x^2+x*s+s^2=y ∧ decide (0≤2*x+s)=i

lemma unique (u : Roots s z i₀ x) (v : Roots s z i₀ y) : x=y := by
  have a := u.1.trans v.1.symm
  have b := u.2.trans v.2.symm
  have h : (x-y)*(x+y+s)=0 := by linear_combination a
  rcases mul_eq_zero.mp h with k|k
  · exact sub_eq_zero.mp k
  by_cases m : 0≤2*x+s
  · rw [decide_eq_true m,eq_comm,decide_eq_true_eq] at b
    omega
  rw [decide_eq_false m,eq_comm,decide_eq_false_iff_not] at b
  omega

def solve (s z : ℤ) (i : Bool) :=
  if h : ∃ x : ℤ,Roots s z i x then h.choose else (0:ℤ)

def options (L s : ℤ) :=
  (digits L).image (fun y => y-s) ∪
    (digits L ×ˢ (univ : Finset Bool)).image (fun a => solve s a.1 a.2)

lemma options_card (L s : ℤ) : (options L s).card≤3*size L := by
  have a := digits_card L
  unfold options
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [card_product,card_univ,Fintype.card_bool]
  omega

theorem option_mem (l : L≠0) (b : Offset L s x) : x∈options L s := by
  rcases b with d|d
  · apply mem_union_right
    let i := decide (0≤2*x+s)
    have m : Roots s (x^2+x*s+s^2) i x := ⟨rfl,rfl⟩
    refine mem_image.mpr ⟨(_,i),mem_product.mpr ⟨digit l d,mem_univ _⟩,?_⟩
    unfold solve
    split
    next h => exact unique h.choose_spec m
    next h => exact False.elim (h ⟨_,m⟩)
  exact mem_union_left _ (mem_image.mpr ⟨_,digit l d,add_sub_cancel_right _ _⟩)

#print axioms digits_card
#print axioms unique
#print axioms options_card
#print axioms option_mem
end
end SigmaQuinticOffsets

/-! Successive linear coordinates satisfy an exact affine identity with all coefficients drawn from the divisor lists. -/

namespace SigmaQuinticOffsets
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

def offsets (L : ℤ) := (digits L).biUnion (options L)

lemma offsets_card (L : ℤ) : (offsets L).card≤ size L*(3*size L) :=
  (card_biUnion_le_card_mul _ _ _ (fun s _ => options_card L s)).trans
    (Nat.mul_le_mul_right _ (digits_card L))

def Link (L : ℤ) (P Q : ℚ[X]) :=
  ∃ c∈digits L,∃ s∈digits L,∃ x∈offsets L,c≠0 ∧
    ∀ w : ℚ,(s:ℚ)*P.eval w-(c:ℚ)*Q.eval w=x

theorem link (l : L≠0) (e : start g=finish f) (p : Good f) (r : Good g)
    (m : Modelled f L) (n : Modelled g L) : Link L (axis f) (axis g) := by
  obtain ⟨F,G,h⟩ := m
  obtain ⟨H,I,v⟩ := n
  obtain ⟨A,t,b⟩ := choose_axis h p.pick
  obtain ⟨D,k,a⟩ := choose_axis v r.pick
  obtain ⟨w,j,d⟩ := affine_zero k r.pick.1
  let x := D.leadingCoeff*A.coeff 0-A.leadingCoeff*D.coeff 0
  have i (y : ℚ) : (D.leadingCoeff:ℚ)*(axis f).eval y-
      (A.leadingCoeff:ℚ)*(axis g).eval y=x := by
    rw [affine_value t p.pick.1,affine_value k r.pick.1]
    unfold x
    push_cast
    ring
  have o := i w
  rw [d,mul_zero,sub_zero] at o
  have z := divides p h j a (next_zero e r.pick d) o
  exact ⟨_,factor l b,_,factor l a,x,
    mem_biUnion.mpr ⟨_,factor l a,option_mem l z⟩,ne_zero_of_dvd_ne_zero l b,i⟩

def after (L : ℤ) (D : Finset ℚ[X]) :=
  (D ×ˢ digits L ×ˢ digits L ×ˢ offsets L).image fun t =>
    C ((t.2.1:ℚ)⁻¹)*(C (t.2.2.1:ℚ)*t.1-C (t.2.2.2:ℚ))

lemma after_card (L : ℤ) (D : Finset ℚ[X]) :
    (after L D).card≤ D.card*(3*size L^4) := by
  apply card_image_le.trans
  simp only [card_product]
  exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul (digits_card L)
    (Nat.mul_le_mul (digits_card L) (offsets_card L))).trans (by exact le_of_eq (by ring)))

lemma Link.composed {U : Finset ℚ[X]} {R : ℚ[X]}
    (j : Link L P Q) (b : P.comp R∈U) : Q.comp R∈after L U := by
  obtain ⟨c,y,s,u,x,h,n,t⟩ := j
  refine mem_image.mpr ⟨(P.comp R,c,s,x),mem_product.mpr ⟨b,mem_product.mpr
    ⟨y,mem_product.mpr ⟨u,h⟩⟩⟩,?_⟩
  apply Polynomial.funext
  intro w
  simp only [eval_mul,eval_C,eval_sub,eval_comp]
  rw [←t (R.eval w),sub_sub_cancel,inv_mul_cancel_left₀ (by exact_mod_cast n : (c:ℚ)≠0)]

#print axioms offsets_card
#print axioms link
#print axioms after_card
#print axioms Link.composed
end
end SigmaQuinticOffsets

/-! A change to the linear coordinate is reversible. We retain its original slope so equal normalized rows differ by translation alone. -/

namespace SigmaQuinticOffsets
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

def pull (P : ℚ[X]) (f : Frame) : Frame := (f.1.comp P,f.2.comp P)
def norm (f : Frame) : Frame := pull (invLine (axis f)) f
def view (f : Frame) := ((axis f).leadingCoeff,norm f)

lemma axis_pull (f : Frame) (e : P.natDegree=1) : axis (pull P f)=(axis f).comp P := by
  simp only [pull,axis,natDegree_comp,e,mul_one]
  split <;> rfl

lemma good_pull (h : Good f) (e : P.natDegree=1) : Good (pull P f) := by
  simpa only [Good,pull,natDegree_comp,e,mul_one] using h

lemma step_pull (a : start g=finish f) (P : ℚ[X]) :
    start (pull P g)=finish (pull P f) := by
  have h := congrArg (fun A : ℚ[X] => A.comp P) a
  simpa only [pull,start,finish,mul_comp,add_comp,pow_comp,sub_comp,one_comp] using h

lemma triple_pull (a : Triple f g r₀) (e : P.natDegree=1) :
    Triple (pull P f) (pull P g) (pull P r₀) :=
  ⟨good_pull a.left e,by rw [pull,natDegree_comp,e,mul_one,a.middle],
    good_pull a.last e,step_pull a.first P,step_pull a.second P⟩

lemma undo (h : Good f) : pull (axis f) (norm f)=f := by
  have m := (inverse h.pick.1).2.1
  simp only [pull,norm,comp_assoc,m,comp_X]

lemma state (h : Good f) : (start (norm f)).comp (axis f)=start f := by
  have e := congrArg start (undo h)
  simpa only [pull,start,mul_comp,pow_comp] using e

lemma values (h : Good f) (t : ℚ) :
    (norm f).1.eval ((axis f).eval t)=f.1.eval t ∧
    (norm f).2.eval ((axis f).eval t)=f.2.eval t := by
  have e := congrArg (fun g : Frame => (g.1.eval t,g.2.eval t)) (undo h)
  simpa only [pull,eval_comp,Prod.mk.injEq] using e

#print axioms axis_pull
#print axioms triple_pull
#print axioms undo
#print axioms state
#print axioms values
end
end SigmaQuinticOffsets

/-! The two leading coefficients after normalization belong to a finite grid of quotients of signed divisors. -/

namespace SigmaQuinticOffsets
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

def slopes (L : ℤ) : Finset ℚ := (digits L).image fun s : ℤ => (s:ℚ)
def coeffs (L : ℤ) : Finset ℚ :=
  (slopes L ×ˢ slopes L ×ˢ range 4).image fun a => a.1*(a.2.1⁻¹)^a.2.2

lemma slopes_card (L : ℤ) : (slopes L).card≤ size L := card_image_le.trans (digits_card L)

lemma coeffs_card (L : ℤ) : (coeffs L).card≤ size L*(size L*4) := by
  apply card_image_le.trans
  rw [card_product,card_product,card_range]
  exact Nat.mul_le_mul (slopes_card L) (Nat.mul_le_mul_right _ (slopes_card L))

lemma slope_mem (l : L≠0) (p : Good f) (h : Modelled f L) :
    (axis f).leadingCoeff∈slopes L := by
  obtain ⟨F,G,w⟩ := h
  obtain ⟨J,v,m⟩ := choose_axis w p.pick
  exact mem_image.mpr ⟨_,factor l m,v.lc.symm⟩

lemma inv_lc (p : P.natDegree=1) :
    (invLine P).leadingCoeff=P.leadingCoeff⁻¹ := by
  rw [invLine,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_sub_C,mul_one]
  rw [leadingCoeff,p]

lemma coeff_mem (l : L≠0) (p : Good f) (h : Modelled f L)
    (m : Models F P) (v : F.leadingCoeff∣L) (d : P.natDegree<4) :
    (P.comp (invLine (axis f))).leadingCoeff∈coeffs L := by
  have a := (inverse p.pick.1).2.2
  rw [leadingCoeff_comp (by omega),inv_lc p.pick.1]
  have i : P.leadingCoeff∈slopes L := mem_image.mpr ⟨_,factor l v,m.lc.symm⟩
  exact mem_image.mpr ⟨(P.leadingCoeff,(axis f).leadingCoeff,P.natDegree),
    mem_product.mpr ⟨i,mem_product.mpr ⟨slope_mem l p h,mem_range.mpr d⟩⟩,rfl⟩

theorem top (l : L≠0) (p : Good f) (h : Modelled f L) :
    (norm f).1.leadingCoeff∈coeffs L ∧ (norm f).2.leadingCoeff∈coeffs L := by
  obtain ⟨F,G,w⟩ := h
  have m : Modelled f L := ⟨_,_,w⟩
  have a : F.leadingCoeff∣L := w.product ▸ dvd_mul_of_dvd_right
    (dvd_pow_self _ (by decide : 2≠0)) _
  have b : G.leadingCoeff∣L := w.product ▸ dvd_mul_right _ _
  exact ⟨coeff_mem l p m w.base a (by unfold Good at p;omega),
    coeff_mem l p m w.cofactor b (by unfold Good at p;omega)⟩

#print axioms slopes_card
#print axioms coeffs_card
#print axioms slope_mem
#print axioms top
end
end SigmaQuinticOffsets

/-! A catalog for the entire first row of a normalized triple, including the slope in the original parameter. -/

namespace SigmaQuinticOffsets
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

def codes (L : ℤ) : Finset Code :=
  ({X} : Finset ℚ[X]) ×ˢ after L {X} ×ˢ after L (after L {X}) ×ˢ
    range 3 ×ˢ coeffs L ×ˢ coeffs L ×ˢ (univ : Finset Bool)

def Represents (k : Code) (f : Frame) := ∃ g u,Triple f g u ∧ code f g u=k

def read (k : Code) := if h : ∃ f,Represents k f then h.choose else ((0,0) : Frame)

def catalog (L : ℤ) := slopes L ×ˢ (codes L).image read

lemma read_eq (h : Triple f g r₀) : read (code f g r₀)=f := by
  unfold read
  split
  next j =>
    obtain ⟨u,v,e,b⟩ := j.choose_spec
    exact SigmaLocalShape.decode e h b
  next j => exact False.elim (j ⟨f,g,r₀,h,rfl⟩)

lemma codes_card (L : ℤ) : (codes L).card≤2592*size L^16 := by
  have a := after_card L ({X} : Finset ℚ[X])
  rw [card_singleton,one_mul] at a
  have b := (after_card L (after L {X})).trans (Nat.mul_le_mul_right _ a)
  have c := coeffs_card L
  simp only [codes,card_product,card_range,card_univ,Fintype.card_bool,card_singleton,one_mul]
  apply (Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul_left 3
    (Nat.mul_le_mul c (Nat.mul_le_mul_right 2 c))))).trans
  exact le_of_eq (by ring)

theorem catalog_card (L : ℤ) : (catalog L).card≤2592*size L^17 := by
  rw [catalog,card_product]
  apply (Nat.mul_le_mul (slopes_card L) (card_image_le.trans (codes_card L))).trans
  exact le_of_eq (by ring)

theorem catalog_mem (l : L≠0) (a : Triple f g r₀) (b : Good g)
    (m : Modelled f L) (n : Modelled g L) (u : Modelled r₀ L) :
    view f∈catalog L := by
  let P := invLine (axis f)
  obtain ⟨e,_,h⟩ := inverse a.left.pick.1
  have t : Triple (norm f) (pull P g) (pull P r₀) := triple_pull a h
  have x : axis (norm f)∈({X} : Finset ℚ[X]) := by
    rw [norm,axis_pull f h,e]
    exact mem_singleton_self _
  have y : axis (pull P g)∈after L {X} := by
    rw [axis_pull g h]
    exact (link l a.first a.left b m n).composed (mem_singleton.mpr e)
  have z : axis (pull P r₀)∈after L (after L {X}) := by
    rw [axis_pull r₀ h]
    rw [axis_pull g h] at y
    exact (link l a.second b a.last n u).composed y
  have w := top l a.left m
  have d : (norm f).1.natDegree<3 := by have i := t.left;unfold Good at i;omega
  refine mem_product.mpr ⟨slope_mem l a.left m,mem_image.mpr ⟨_,?_,read_eq t⟩⟩
  simp only [codes,code,mem_product,mem_range,mem_univ]
  exact ⟨x,y,z,d,w.1,w.2,trivial⟩

#print axioms read_eq
#print axioms codes_card
#print axioms catalog_card
#print axioms catalog_mem
end
end SigmaQuinticOffsets

/-! Within every two candidate starting indices one has a linear base in the middle. Many such starts share a full normalized row and slope. -/

namespace SigmaQuinticOffsets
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

open SigmaLocalShape (Chain)

def starts (M : ℕ) (Z : ℕ → Frame) :=
  (range (2*M)).filter fun i => (Z (i+1)).1.natDegree=1

lemma starts_card (w : Chain K B Z L) (l : 2*M+1≤ K) : M≤(starts M Z).card := by
  have p : range M⊆(starts M Z).image (fun i => i/2) := by
    intro i h
    have j := mem_range.mp h
    rcases w.pair (2*i+1) (by omega) with a|a
    · exact mem_image.mpr ⟨2*i,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,by omega⟩
    exact mem_image.mpr ⟨2*i+1,mem_filter.mpr ⟨mem_range.mpr (by omega),a⟩,by omega⟩
  exact (card_range M).symm.le.trans ((card_le_card p).trans card_image_le)

lemma maps (w : Chain K B Z L) (l : 2*M+1≤ K) (i : ℕ) (j : i∈starts M Z) :
    view (Z i)∈catalog L := by
  have h := mem_range.mp (mem_filter.mp j).1
  have a : Triple (Z i) (Z (i+1)) (Z (i+2)) :=
    ⟨w.good i (by omega),(mem_filter.mp j).2,w.good _ (by omega),w.step i (by omega),
      w.step (i+1) (by omega)⟩
  exact catalog_mem w.nz a (w.good _ (by omega)) (w.integral _ (by omega))
    (w.integral _ (by omega)) (w.integral _ (by omega))

def width (L : ℤ) := 2592*size L^22+1

theorem visits (w : Chain K B Z L) (l : 2*width L+1≤ K) :
    ∃ T : Finset ℕ,∃ y : ℚ × Frame,(size L)^5< T.card ∧
      ∀ i∈T,i<2*width L ∧ view (Z i)=y := by
  have a := starts_card w l
  have m : 0< width L := Nat.succ_pos _
  obtain ⟨i,j⟩ := card_pos.mp (m.trans_le a)
  let S := starts (width L) Z
  let f := fun i => view (Z i)
  obtain ⟨y,_,h⟩ := exists_max_image (catalog L)
    (fun k => (S.filter (fun i => f i=k)).card) ⟨_,maps w l i j⟩
  have b := card_le_mul_card_image_of_maps_to (f:=f) (maps w l) _ h
  refine ⟨S.filter (fun i => f i=y),y,?_,?_⟩
  · by_contra! q
    have u := a.trans (b.trans (Nat.mul_le_mul q (catalog_card L)))
    have e : size L^5*(2592*size L^17)=2592*size L^22 := by ring
    exact (Nat.lt_succ_self _).not_ge (u.trans e.le)
  intro t y
  obtain ⟨k,r⟩ := mem_filter.mp y
  exact ⟨mem_range.mp (mem_filter.mp k).1,r⟩

#print axioms starts_card
#print axioms maps
#print axioms visits
end
end SigmaQuinticOffsets

/-! The number of rows needed for the repeated normalized shape grows more slowly than any fixed positive power. -/

namespace SigmaQuinticOffsets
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

lemma base (l : L≠0) :
    2*width L+1≤(5187*2^22)*((L^5).natAbs^2).divisors.card^22 := by
  have o : 1∈((L^5).natAbs^2).divisors :=
    Nat.mem_divisors.mpr ⟨one_dvd _,pow_ne_zero _ (Int.natAbs_ne_zero.mpr (pow_ne_zero 5 l))⟩
  have r := card_pos.mpr ⟨_,o⟩
  have h := Nat.one_le_pow 22 (size L) (by unfold size;omega)
  rw [mul_assoc,←mul_pow]
  change 2*(2592*size L^22+1)+1≤5187*size L^22
  omega

theorem subpower (d k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ L : ℤ,L≠0 → L.natAbs≤ N^d → (2*width L+1)^k≤ N := by
  filter_upwards [SigmaLattice.divisors (d*5*2) (22*(k*2)) (by omega),
    eventually_ge_atTop ((5187*2^22)^(k*2))] with N y a
  intro L l b
  have m : (L^5).natAbs^2≤ N^(d*5*2) := by
    rw [Int.natAbs_pow,pow_mul N _ 2,pow_mul N d 5]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left b _) _
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [←pow_mul,sq N]
  apply (Nat.pow_le_pow_left (base l) _).trans
  rw [mul_pow,←pow_mul]
  exact Nat.mul_le_mul a (y _ m)

lemma divisors (v : c∣L) (l : L≠0) : (c.natAbs^5).divisors.card≤ size L := by
  have k : c.natAbs^5∣(L^5).natAbs^2 := by
    rw [Int.natAbs_pow]
    exact dvd_trans (pow_dvd_pow_of_dvd (Int.natAbs_dvd_natAbs.mpr v) _)
      (dvd_pow_self _ (by decide))
  unfold size
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  apply card_le_card
  intro u j
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp j).1 k,
    pow_ne_zero _ (Int.natAbs_ne_zero.mpr (pow_ne_zero 5 l))⟩

#print axioms base
#print axioms subpower
#print axioms divisors
end
end SigmaQuinticOffsets
