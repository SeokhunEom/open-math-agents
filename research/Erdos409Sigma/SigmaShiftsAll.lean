import SigmaLastRowsAll

/-! Localize the inputs using all complex roots. The absolute value of a polynomial of degree five with leading coefficient of modulus at least one exceeds the box bound away from these roots. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

lemma lower (Z : Multiset ℂ) (b : 0≤α)
    (h : ∀ w∈Z,α≤‖w₀-w‖) :
    α^Z.card≤‖(Z.map (fun w => w₀-w)).prod‖ := by
  induction Z using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (h _ (Multiset.mem_cons_self _ _))
      (ih (fun w r => h _ (Multiset.mem_cons_of_mem r))) (by positivity) (norm_nonneg _)

lemma root (n : 0< N) (d : A.natDegree=5) (l : 1≤‖A.leadingCoeff‖)
    (u : ‖A.eval w₀‖≤(N:ℝ)^5) :
    ∃ w∈A.roots,‖w₀-w‖<2*(N:ℝ) := by
  have h := IsAlgClosed.splits A
  by_contra! g
  have k := lower A.roots (by positivity : 0≤2*(N:ℝ)) g
  rw [←h.natDegree_eq_card_roots,d] at k
  rw [h.eval_eq_prod_roots,norm_mul] at u
  have y := (le_mul_of_one_le_left (norm_nonneg _) l).trans u
  have r : (N:ℝ)<2*N := by exact_mod_cast (show N<2*N by omega)
  exact (pow_lt_pow_left₀ r (by positivity) (by decide : 5≠0)).not_ge (k.trans y)

#print axioms lower
#print axioms root
end
end SigmaShifts

/-! Each complex root supplies five integer offsets. An integer within distance 2N of the root has translated coordinate between one and N for one of those offsets. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

def offsets (N : ℕ) (w : ℂ) : Finset ℤ :=
  {⌊w.re⌋-2*N-1,⌊w.re⌋-N-1,⌊w.re⌋-1,⌊w.re⌋+N-1,⌊w.re⌋+2*N-1}

lemma offsets_card (N : ℕ) (w : ℂ) : (offsets N w).card≤5 := by
  unfold offsets
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  apply (card_insert_le _ _).trans
  apply Nat.succ_le_succ
  exact card_le_two

lemma locate (n : 0< N) (e : ‖(z:ℂ)-w₀‖<2*(N:ℝ)) :
    ∃ s∈offsets N w₀,∃ t : ℕ,1≤ t ∧ t≤ N ∧ z=s+t := by
  have g := (Complex.abs_re_le_norm _).trans_lt e
  rw [Complex.sub_re,Complex.intCast_re,abs_lt] at g
  have l : z-2*N≤⌊w₀.re⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have r : ⌊w₀.re⌋≤ z+2*N := by
    apply le_of_lt
    rw [Int.floor_lt]
    push_cast
    linarith
  suffices h : ∃ s∈offsets N w₀,1≤ z-s ∧ z-s≤ N by
    obtain ⟨s,u,v,y⟩ := h
    exact ⟨s,u,(z-s).toNat,by omega,by omega,by omega⟩
  simp only [offsets,mem_insert,mem_singleton,or_and_right,exists_or,exists_eq_left]
  omega

#print axioms offsets_card
#print axioms locate
end
end SigmaShifts

/-! Twenty-five offsets suffice for every quintic with nonzero integral leading coefficient, independently of the size of the other coefficients. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

def overC (P : ℚ[X]) := P.map (Rat.castHom ℂ)

def tiles (N : ℕ) (P : ℚ[X]) :=
  if P.natDegree=5 then (overC P).roots.toFinset.biUnion (offsets N) else ∅

lemma cdegree (P : ℚ[X]) : (overC P).natDegree=P.natDegree :=
  natDegree_map_eq_of_injective (Rat.castHom ℂ).injective _

lemma tiles_card (N : ℕ) (P : ℚ[X]) : (tiles N P).card≤25 := by
  unfold tiles
  split
  next h =>
    have a := (Multiset.toFinset_card_le (overC P).roots).trans (card_roots' _)
    rw [cdegree,h] at a
    exact (card_biUnion_le_card_mul _ _ _ (fun w _ => offsets_card N w)).trans
      (Nat.mul_le_mul_right _ a)
  simp

lemma cover (n : 0< N) (d : P.natDegree=5) (l : P.leadingCoeff=(L:ℚ)) (g : L≠0)
    (u : P.eval (z:ℚ)=(m:ℚ)) (h : m≤ N^5) :
    ∃ s∈tiles N P,∃ t : ℕ,1≤ t ∧ t≤ N ∧ z=s+t := by
  have f : 1≤‖(overC P).leadingCoeff‖ := by
    rw [overC,leadingCoeff_map_of_injective (Rat.castHom ℂ).injective,l]
    simp only [Rat.coe_castHom,Rat.cast_intCast,Complex.norm_intCast]
    exact_mod_cast (show (1:ℤ)≤|L| by have := abs_pos.mpr g;omega)
  have y : ‖(overC P).eval (z:ℂ)‖≤(N:ℝ)^5 := by
    have a := eval_map_apply (p:=P) (Rat.castHom ℂ) (z:ℚ)
    rw [u] at a
    simp only [Rat.coe_castHom,Rat.cast_intCast,Rat.cast_natCast] at a
    rw [overC,a,Complex.norm_natCast]
    exact_mod_cast h
  obtain ⟨w,r,e⟩ := root n ((cdegree P).trans d) f y
  obtain ⟨s,k,t,j,x,b⟩ := locate n e
  simp only [tiles,d,ite_true]
  exact ⟨s,mem_biUnion.mpr ⟨w,Multiset.mem_toFinset.mpr r,k⟩,t,j,x,b⟩

#print axioms cdegree
#print axioms tiles_card
#print axioms cover
end
end SigmaShifts

/-! Integral translations are invertible over the integers. In particular they preserve primitive factors and the leading coefficient of the state. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

def slide (z : ℤ) (F : ℤ[X]) := F.comp (X+C z)

lemma slide_model (l : Models F P) (z : ℤ) : Models (slide z F) (move z P) := by
  unfold Models slide move
  rw [map_comp,l,Polynomial.map_add,map_X,map_C]
  rfl

lemma slide_lc (z : ℤ) (F : ℤ[X]) : (slide z F).leadingCoeff=F.leadingCoeff := by
  rw [slide,leadingCoeff_comp (by rw [natDegree_X_add_C];decide),leadingCoeff_X_add_C,
    one_pow,mul_one]

lemma slide_primitive (p : F.IsPrimitive) (z : ℤ) : (slide z F).IsPrimitive := by
  intro d h
  obtain ⟨G,g⟩ := h
  apply p d
  refine ⟨slide (-z) G,?_⟩
  have a := congrArg (fun H : ℤ[X] => H.comp (X+C (-z))) g
  simp only [slide,comp_assoc,add_comp,X_comp,C_comp,mul_comp,map_neg,add_assoc,
    neg_add_cancel,add_zero,comp_X] at a
  simpa only [slide,map_neg] using a

def Modelled (f : Frame) (L : ℤ) := ∃ F G : ℤ[X],IntegralRow f L F G

lemma Modelled.shifted (l : Modelled f L) (z : ℤ) : Modelled (shift z f) L := by
  obtain ⟨F,G,a⟩ := l
  refine ⟨_,_,slide_model a.base z,slide_model a.cofactor z,
    slide_primitive a.first z,slide_primitive a.second z,?_⟩
  rw [slide_lc,slide_lc,a.product]

lemma Modelled.lc (l : Modelled f L) : (start f).leadingCoeff=(L:ℚ) := by
  obtain ⟨F,G,a⟩ := l
  rw [start,leadingCoeff_mul,leadingCoeff_pow,a.base.lc,a.cofactor.lc,←a.product]
  push_cast
  rfl

lemma Modelled.whole (l : Modelled f L) : Whole (finish f) := by
  obtain ⟨F,G,a⟩ := l
  refine ⟨(G+1)*(F^2+F+1)-1,?_⟩
  simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_pow,
    Polynomial.map_one,finish]
  rw [a.base,a.cofactor]

#print axioms slide_model
#print axioms slide_lc
#print axioms slide_primitive
#print axioms Modelled.shifted
#print axioms Modelled.lc
#print axioms Modelled.whole
end
end SigmaShifts

/-! Compose the integer translations from the three-row normalization and the finite covering of the box. Keep track of the input represented by a translated row. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

lemma move_move (z s : ℤ) (P : ℚ[X]) :
    move s (move z P)=move (z+s) P := by
  apply Polynomial.funext
  intro v
  rw [move_eval,move_eval,move_eval,Int.cast_add,add_assoc,add_comm (s:ℚ)]

lemma shift_shift (z s : ℤ) (f : Frame) : shift s (shift z f)=shift (z+s) f := by
  simp only [shift,move_move]

lemma unshift (z : ℤ) (f : Frame) : shift (-z) (shift z f)=f := by
  rw [shift_shift,add_neg_cancel]
  simp [shift,move]

lemma start_shift (z : ℤ) (f : Frame) : start (shift z f)=move z (start f) := by
  simp only [start,shift,move,mul_comp,pow_comp]

lemma record_shift (a : Record f t q b) (e : (t:ℤ)=z+u) :
    Record (shift z f) u q b := by
  have x : (u:ℚ)+z=t := by
    rw [add_comm]
    exact_mod_cast e.symm
  simp only [Record,shift,move_eval,x,a.1,a.2,and_self]

lemma state_sample (a : Record f t q b) (e : (t:ℤ)=z+x) :
    (start (shift z f)).eval (x:ℚ)=((b*q^2:ℕ):ℚ) := by
  have c : (x:ℚ)+z=t := by
    rw [add_comm]
    exact_mod_cast e.symm
  rw [start_shift,move_eval,c,start,eval_mul,eval_pow,a.1,a.2]
  push_cast
  rfl

lemma good_degree (v : Good f) : (start f).natDegree=5 := by
  have a := v.total
  rw [SigmaIntegralPaths.degree _ _,a] <;> unfold Good at v <;> omega

#print axioms move_move
#print axioms shift_shift
#print axioms unshift
#print axioms start_shift
#print axioms record_shift
#print axioms state_sample
#print axioms good_degree
end
end SigmaShifts

/-! Every realized row from position two on belongs, after translation, to one finite list and has input in the first positive interval of length N. No upper bound on the original parameter is needed. -/

namespace SigmaShifts
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaLocalShape (Regular Good Bound axis Return)
open SigmaSafeSamples (Sample Safe)
open SigmaLocalShape (Triple shift move code Code table lines grid Centers entry)
open SigmaLastRows (alphabet)
open SigmaLocalShape (move_eval move_deg move_lc)

variable {M N B m n d k h i j q r p a b t u v K D E R : ℕ}
variable {P Q : ℚ[X]} {F G J : ℤ[X]}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L s z x y c : ℤ} {w α β γ : ℝ}
variable {S T U V : Finset ℕ}
variable {f' g' r₀ r₁ : Frame}
variable {A : ℂ[X]} {w₀ : ℂ}

def pieces (N : ℕ) (f : Frame) := (tiles N (start f)).image (fun s => shift s f)

def charts (N B : ℕ) := (alphabet B).biUnion (pieces N)

theorem charts_card (u : 2≤ B) (N : ℕ) : (charts N B).card≤ B^177*25 := by
  apply le_trans (card_biUnion_le_card_mul _ _ 25 _)
  · exact Nat.mul_le_mul_right _ (SigmaLastRows.alphabet_card u)
  exact fun f _ => card_image_le.trans (tiles_card _ _)

theorem window (w : SigmaLocalShape.Chain K B Z L) (l : 2≤ i) (p : i≤ K)
    (n : 0< N) (r : Row N q a) (e : Record (Z i) t q a) :
    ∃ z : ℤ,∃ u : ℕ,1≤ u ∧ u≤ N ∧ (t:ℤ)=z+u ∧ shift z (Z i)∈charts N B := by
  obtain ⟨x,j⟩ := SigmaLastRows.later w l p
  have d := good_degree ((w.good i p).shifted x)
  have m : Modelled (Z i) L := w.integral i p
  have h := (m.shifted x).lc
  have c := state_sample (x:=(t:ℤ)-x) (z:=x) e (by omega)
  obtain ⟨s,b,k,v,y,g⟩ := cover n d h w.nz c r.size
  exact ⟨x+s,k,v,y,by omega,mem_biUnion.mpr
    ⟨_,j,mem_image.mpr ⟨s,b,shift_shift x s (Z i)⟩⟩⟩

theorem back (e : start g=finish (shift z f)) (k : Modelled g L)
    (c : (t:ℤ)=z+u) (a : Record g u q b) :
    start (shift (-z) g)=finish f ∧ Modelled (shift (-z) g) L ∧
      Record (shift (-z) g) t q b := by
  have h := SigmaLocalShape.translate_step e (-z)
  rw [unshift] at h
  exact ⟨h,k.shifted _,record_shift a (by omega)⟩

#print axioms charts_card
#print axioms window
#print axioms back
end
end SigmaShifts
