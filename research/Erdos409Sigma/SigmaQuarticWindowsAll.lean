import SigmaQuarticLiftAll

/-! Every relevant integer input lies in one of twenty intervals found from the complex roots of a quartic. -/

namespace SigmaQuarticWindows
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
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)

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
variable {A : ℂ[X]} {w₂ : ℂ}

lemma root (n : 0< N) (d : A.natDegree=4) (l : 1≤‖A.leadingCoeff‖)
    (u : ‖A.eval w₂‖≤(N:ℝ)^4) :
    ∃ w∈A.roots,‖w₂-w‖<2*(N:ℝ) := by
  have h := IsAlgClosed.splits A
  by_contra! g
  have k := lower A.roots (by positivity : 0≤2*(N:ℝ)) g
  rw [←h.natDegree_eq_card_roots,d] at k
  rw [h.eval_eq_prod_roots,norm_mul] at u
  have y := (le_mul_of_one_le_left (norm_nonneg _) l).trans u
  have r : (N:ℝ)<2*N := by exact_mod_cast (show N<2*N by omega)
  exact (pow_lt_pow_left₀ r (by positivity) (by decide : 4≠0)).not_ge (k.trans y)

def tiles (N : ℕ) (P : ℚ[X]) :=
  if P.natDegree=4 then (overC P).roots.toFinset.biUnion (offsets N) else ∅

lemma tiles_card (N : ℕ) (P : ℚ[X]) : (tiles N P).card≤20 := by
  unfold tiles
  split
  next h =>
    have a := (Multiset.toFinset_card_le (overC P).roots).trans (card_roots' _)
    rw [cdegree,h] at a
    exact (card_biUnion_le_card_mul _ _ _ (fun w _ => offsets_card N w)).trans
      (Nat.mul_le_mul_right _ a)
  simp

lemma cover (n : 0< N) (d : P.natDegree=4) (l : P.leadingCoeff=(L:ℚ)) (g : L≠0)
    (u : P.eval (z:ℚ)=(m:ℚ)) (h : m≤ N^4) :
    ∃ s∈tiles N P,∃ t : ℕ,1≤ t ∧ t≤ N ∧ z=s+t := by
  have f : 1≤‖(overC P).leadingCoeff‖ := by
    rw [overC,leadingCoeff_map_of_injective (Rat.castHom ℂ).injective,l]
    simp only [Rat.coe_castHom,Rat.cast_intCast,Complex.norm_intCast]
    exact_mod_cast (show (1:ℤ)≤|L| by have := abs_pos.mpr g;omega)
  have y : ‖(overC P).eval (z:ℂ)‖≤(N:ℝ)^4 := by
    have a := eval_map_apply (p:=P) (Rat.castHom ℂ) (z:ℚ)
    rw [u] at a
    simp only [Rat.coe_castHom,Rat.cast_intCast,Rat.cast_natCast] at a
    rw [overC,a,Complex.norm_natCast]
    exact_mod_cast h
  obtain ⟨w,r,e⟩ := root n ((cdegree P).trans d) f y
  obtain ⟨s,k,t,j,x,b⟩ := locate n e
  simp only [tiles,d,ite_true]
  exact ⟨s,mem_biUnion.mpr ⟨w,Multiset.mem_toFinset.mpr r,k⟩,t,j,x,b⟩

#print axioms root
#print axioms tiles_card
#print axioms cover
end
end SigmaQuarticWindows

/-! Subdivide each interval into windows of length N to count samples at distinct residues modulo every prime above N. -/

namespace SigmaQuarticWindows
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
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)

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
variable {A : ℂ[X]} {w₂ : ℂ}

def portions (N M : ℕ) (s : ℤ) := (range M).image (fun j : ℕ => s+(j*N:ℕ))

def windows (N M : ℕ) (P : ℚ[X]) := (tiles (M*N) P).biUnion (portions N M)

lemma windows_card (N M : ℕ) (P : ℚ[X]) : (windows N M P).card≤20*M := by
  apply le_trans _ (Nat.mul_le_mul_right M (tiles_card (M*N) P))
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (card_range _).le

lemma portion (n : 0< N) (p : 1≤ t) (l : t≤ M*N) (v : z=s+t) :
    ∃ r∈portions N M s,∃ u : ℕ,1≤ u ∧ u≤ N ∧ z=r+u := by
  have e := Nat.div_add_mod (t-1) N
  rw [mul_comm N] at e
  have a := Nat.mod_lt (t-1) n
  have b : (t-1)/N< M := (Nat.div_lt_iff_lt_mul n).mpr (by omega)
  refine ⟨_,mem_image_of_mem _ (mem_range.mpr b),(t-1)%N+1,by omega,by omega,?_⟩
  rw [v,add_assoc,←Int.natCast_add]
  exact congrArg (fun x : ℕ => s+(x:ℤ)) (by omega)

theorem window (n : 0< N) (a : N≤ M^4) (w : State P L)
    (u : P.eval (z:ℚ)=(m:ℚ)) (h : m≤ N^5) :
    ∃ s∈windows N M P,∃ t : ℕ,1≤ t ∧ t≤ N ∧ z=s+t := by
  have o : 0< M := Nat.pos_of_ne_zero (by intro t;rw [t] at a;norm_num at a;omega)
  have l : m≤(M*N)^4 := by
    apply h.trans
    rw [mul_pow,pow_succ' N 4]
    exact Nat.mul_le_mul_right _ a
  obtain ⟨s,c,t,r,b,e⟩ := cover (Nat.mul_pos o n) w.deg w.lc w.nz u l
  obtain ⟨y,m,k⟩ := portion n r b e
  exact ⟨y,mem_biUnion.mpr ⟨_,c,m⟩,k⟩

#print axioms windows_card
#print axioms portion
#print axioms window
end
end SigmaQuarticWindows

/-! Integral translations leave the normalized graph unchanged and preserve all its arithmetic properties. -/

namespace SigmaQuarticWindows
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
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)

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
variable {A : ℂ[X]} {w₂ : ℂ}

lemma translated (w : Quartic f) (z : ℤ) : Quartic (shift z f) :=
  ⟨(move_deg z f.1).trans w.linear,(move_deg z f.2).trans w.two⟩

lemma chart_shift (w : Quartic f) (z : ℤ) : chart (shift z f)=chart f := by
  have j : (chart f).comp (shift z f).1=(shift z f).2 := by
    change (chart f).comp (f.1.comp (X+C (z:ℚ)))=f.2.comp (X+C (z:ℚ))
    rw [←comp_assoc,w.recover]
  have i := (inverse (translated w z).linear).1
  unfold chart at *
  rw [←j,comp_assoc,i,comp_X]

lemma listed (w : Listed f L) (z : ℤ) : Listed (shift z f) L :=
  ⟨translated w.1 z,w.2.1.shifted z,by rw [chart_shift w.1];exact w.2.2⟩

lemma state (w : Listed f L) : State (start f) L := by
  obtain ⟨F,G,a⟩ := w.2.1
  have p : 0< f.1.natDegree := by rw [w.1.linear];decide
  have q : 0< f.2.natDegree := by rw [w.1.two];decide
  refine ⟨(SigmaIntegralPaths.degree p q).trans w.1.four,w.2.1.lc,G*F^2,?_⟩
  rw [start,Polynomial.map_mul,Polynomial.map_pow,←a.base,←a.cofactor]

lemma moved (w : State P L) (z : ℤ) : State (move z P) L := by
  obtain ⟨F,m⟩ := w.whole
  exact ⟨(move_deg z P).trans w.deg,(move_lc z P).trans w.lc,_,SigmaShifts.slide_model m z⟩

#print axioms chart_shift
#print axioms listed
#print axioms state
#print axioms moved
end
end SigmaQuarticWindows

/-! Reduce the constant term of an integral line modulo its slope. Pair the resulting line with a member of the normalized alphabet. -/

namespace SigmaQuarticWindows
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
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)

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
variable {A : ℂ[X]} {w₂ : ℂ}

def line (s x : ℤ) : ℚ[X] := C (s:ℚ)*X+C (x:ℚ)
def frame (P : ℚ[X]) (s x : ℤ) : Frame := (line s x,P.comp (line s x))

def representatives (L : ℤ) (D : ℕ) : Finset Frame :=
  (SigmaQuartic.alphabet L ×ˢ SigmaQuartic.choices L ×ˢ Icc (-(D:ℤ)) (D:ℤ)).image
    (fun a => frame a.1 a.2.1 a.2.2)

lemma rep_card (L : ℤ) (D : ℕ) (d : 0< D) : (representatives L D).card≤
    SigmaQuartic.count L*(SigmaQuartic.count L*(3*D)) := by
  apply card_image_le.trans
  rw [card_product,card_product]
  refine Nat.mul_le_mul (SigmaQuartic.alphabet_card L) (Nat.mul_le_mul ?_ ?_)
  · apply (SigmaQuartic.choices_card L).trans
    exact (Nat.le_self_pow (by decide : (3:ℕ)≠0) _).trans (Nat.le_mul_of_pos_left _ (by decide))
  rw [Int.card_Icc]
  omega

lemma reduce_line (m : Models F P) (a : P.natDegree=1) (z : ℤ) :
    move z P=line F.leadingCoeff (F.leadingCoeff*z+F.coeff 0) := by
  apply Polynomial.funext
  intro w
  rw [move_eval,SigmaSmallSteps.affine_value m a,line,eval_add,eval_mul,eval_C,eval_X,eval_C]
  push_cast
  ring

lemma frame_eq (w : Quartic f) (e : f.1=line s x) :
    frame (chart f) s x=f := by
  unfold frame
  rw [←e,w.recover]

theorem represent (l : L.natAbs≤ D^2) (w : Listed f L) :
    ∃ z : ℤ,shift z f∈representatives L D := by
  obtain ⟨F,G,m⟩ := w.2.1
  have v : F.leadingCoeff^2∣L := m.product ▸ dvd_mul_left _ _
  have u : F.leadingCoeff∣L := dvd_trans (dvd_pow_self _ (by decide : 2≠0)) v
  have y := (state w).nz
  have a := SigmaQuarticLift.slope v y
  have k := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp (a.trans l)
  obtain ⟨z,h⟩ := SigmaLocalShape.reduce (ne_zero_of_dvd_ne_zero y u) (F.coeff 0)
  have b : F.leadingCoeff*z+F.coeff 0∈Icc (-(D:ℤ)) (D:ℤ) := mem_Icc.mpr (by omega)
  have c := SigmaQuartic.mem_choices y (dvd_trans u (dvd_pow_self _ (by decide : 2≠0)))
  refine ⟨z,mem_image.mpr ⟨(chart f,F.leadingCoeff,_),
    mem_product.mpr ⟨w.2.2,mem_product.mpr ⟨c,b⟩⟩,?_⟩⟩
  have e := frame_eq (translated w.1 z) (reduce_line m.base w.1.linear z)
  rw [chart_shift w.1] at e
  exact e

#print axioms rep_card
#print axioms reduce_line
#print axioms represent
end
end SigmaQuarticWindows

/-! A single finite family handles the current row at every time. Recentring has no effect on the height. -/

namespace SigmaQuarticWindows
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
open SigmaLocalShape (move_eval move_deg move_lc)
open SigmaShifts (overC cdegree lower locate offsets offsets_card)
open SigmaQuarticLift (State Listed)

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
variable {A : ℂ[X]} {w₂ : ℂ}

def charts (L : ℤ) (N M D : ℕ) : Finset Frame :=
  (representatives L D).biUnion fun f =>
    (windows N M (start f)).image fun z => shift z f

theorem charts_card (L : ℤ) (N M D : ℕ) (d : 0< D) :
    (charts L N M D).card≤ SigmaQuartic.count L*(SigmaQuartic.count L*(3*D))*(20*M) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _ (rep_card L D d))
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => card_image_le.trans (windows_card _ _ _)

theorem locate_row (n : 0< N) (a : N≤ M^4) (l : L.natAbs≤ D^2)
    (w : Listed f L) (r : Row N q b) (p : Record f t q b) :
    ∃ g∈charts L N M D,Listed g L ∧ chart g=chart f ∧
      ∃ u : ℕ,1≤ u ∧ u≤ N ∧ Record g u q b := by
  obtain ⟨z,o⟩ := represent l w
  have y := listed w z
  have e : (t:ℤ)=z+((t:ℤ)-z) := by ring
  obtain ⟨s,c,u,j,k,h⟩ := window n a (state y) (SigmaShifts.state_sample p e) r.size
  refine ⟨shift s (shift z f),mem_biUnion.mpr ⟨_,o,mem_image.mpr ⟨_,c,rfl⟩⟩,
    listed y s,(chart_shift y.1 s).trans (chart_shift w.1 z),u,j,k,?_⟩
  rw [SigmaShifts.shift_shift]
  apply SigmaShifts.record_shift p
  omega

#print axioms charts_card
#print axioms locate_row
end
end SigmaQuarticWindows
