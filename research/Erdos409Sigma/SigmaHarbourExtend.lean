import SigmaHarbourPacket
import SigmaShaleWindow

/-! The cofactor display is extended by two repeated multiplications
when a new square is present. -/

namespace SigmaHarbourPacket
noncomputable section
open Filter Finset SigmaLookup
open scoped Classical
open OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta SigmaUltralog
open SigmaTables (plain)
open SigmaQuint (Offset span)
open SigmaIris (current after)
open SigmaProbes (form sample)
open SigmaForecast (Vec Duo Machine readAt)
open SigmaHeron (Plan Actual Reads low)
open SigmaShale (Fits Layout Picked)
open SigmaHeavy (Rough)
open SigmaFinch (Packet Displays Complements twice put single)
variable {u : Ultrafilter ℕ} {V p x n b q c r a s : ℕ → ℕ}
variable {l : Tendsto V u atTop} {T : Set (U u)}
variable {j : Offset u V} {d k m : ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {C : ℕ → Machine I d} {D : ℕ → Vec I}
variable {e f g : ℕ → Duo I} {R : ℕ → Finset (Vec I)}

lemma supplied {w : ℕ} (h : Plan l x p T k m Z C)
    (y : N u (current x p j.val)∈span l Z)
    (u₀ : Packet l Z R a w) (v : Actual l Z f a r)
    (e₀ : Reads l Z (fun i => (e i).1) b)
    (p₀ : ∀ᶠ i in u,(r i).Prime) (t : ∀ᶠ i in u,b i=a i ∨ b i=a i*r i^2)
    (d : ∀ᶠ i in u,b i∣current x p j.val i) :
    Packet l Z (fun i => supply (C i) (e i) (f i) (R i)) b (2*(2*w)) := by
  have tag : ∀ᶠ i in u,(e i).1=(f i).1 ↔ b i=a i := by
    filter_upwards [e₀.atPoint,v.1.atPoint,SigmaFinch.listed_eq h.frame.free e₀.1 v.1.1]
      with i s u q
    constructor
    · intro e
      rw [e,u] at s
      exact_mod_cast s.symm
    intro r
    exact q (s.trans ((congrArg Nat.cast r).trans u.symm))
  by_cases z : ∀ᶠ i in u,b i=a i
  · apply (u₀.transfer (b:=b) (z.mono fun _ h => h.symm)).congr _ (by omega)
    filter_upwards [tag,z] with i x y
    rw [supply,ite_eq_left (x.mpr y)]
  have v₁ := Ultrafilter.eventually_not.mpr z
  have v₂ := (t.and v₁).mono fun _ s => s.1.resolve_left s.2
  have v₃ := u₀.square h y v.2 p₀ ((v₂.and d).mono fun _ s => s.1 ▸ s.2)
  apply (v₃.transfer (b:=b) (v₂.mono fun _ h => h.symm)).congr _ le_rfl
  filter_upwards [tag,v₁] with i x y
  rw [supply,ite_eq_right (mt x.mp y)]

lemma nested {L n b q c r a s : ℕ} (w : Layout L n b q c r a s) :
    a∣c ∧ c∣b ∧ b∣n := by
  refine ⟨?_,?_,by rw [w.state];exact dvd_mul_right _ _⟩
  · rcases w.tail with h|h
    · exact dvd_of_eq h.1.symm
    rw [h]
    exact dvd_mul_right _ _
  rcases w.shape with h|h
  · exact dvd_of_eq h.1.symm
  rw [h]
  exact dvd_mul_right _ _

lemma inside {L n b q c r a s : ℕ} (w : Layout L n b q c r a s) :
    q∣n ∧ r∣n ∧ s∣n := by
  have q₁ : q∣n := by
    rw [w.state]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  obtain ⟨_,t,u⟩ := nested w
  have r₁ : r∣n := by
    rcases w.shape with h|h
    · rwa [←h.2]
    apply dvd_trans _ u
    rw [h]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  refine ⟨q₁,r₁,?_⟩
  rcases w.tail with h|h
  · rwa [←h.2]
  apply dvd_trans _ (t.trans u)
  rw [h]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _

lemma complete (h : Plan l x p T k m Z C)
    (y : N u (current x p j.val)∈span l Z)
    (v : Picked l m Z C D (current x p j.val) e f g b q c r a s) :
    Packet l Z (fun i => rows (C i) (e i) (f i) (g i)) (current x p j.val) 128 := by
  have d := v.layout.mono fun _ t => nested t
  have w : Packet l Z (fun i => single (C i) (g i)) a 2 := by
    have o := (SigmaFinch.seed h).extend h y v.right.1 (v.layout.mono fun _ t => t.base) (by
      filter_upwards [d] with i t
      rw [mul_one]
      exact t.1.trans (t.2.1.trans t.2.2))
    exact o.transfer (.of_forall fun _ => mul_one _)
  have r₀ := supplied h y w v.right v.middle.1 (v.layout.mono fun _ t => t.three.1)
    (v.layout.mono fun _ t => t.tail.imp_left And.left)
    (d.mono fun _ t => t.2.1.trans t.2.2)
  have q₀ := supplied h y r₀ v.middle v.left.1 (v.layout.mono fun _ t => t.two.1)
    (v.layout.mono fun _ t => t.shape.imp_left And.left) (d.mono fun _ t => t.2.2)
  have z := v.layout.mono fun _ t => t.state.symm
  exact (q₀.square h y v.left.2 (v.layout.mono fun _ w => w.one.1)
    (z.mono fun _ e => dvd_of_eq e)).transfer z

theorem extend_of (w : SigmaShale.Window u V x p m) (h : Plan l x p T k m Z C)
    (j : Offset u V) (v : Reads l Z D (current x p j.val))
    (y : SigmaShale.Aligned l m Z C D (current x p j.val)) :
    ∃ e f g : ℕ → Duo I,Small u V plain e ∧ Small u V plain f ∧ Small u V plain g ∧
      ∀ᶠ i in u,Round (low m V i) (C i) (D i) (sample Z i)
        (current x p j.val i) (after x p j.val i) (e i) (f i) (g i) := by
  obtain ⟨e,f,g,b,q,c,r,a,s,t⟩ := y
  have u₀ := complete h (h.descend v (w.high j)) t
  have z := SigmaFinch.distinct l h.frame.free u₀.listed u₀.card
  have d := t.layout.mono fun _ t => inside t
  have d₁ := u₀.contains h t.left.2 (d.mono fun _ h => h.1)
  have d₂ := u₀.contains h t.middle.2 (d.mono fun _ h => h.2.1)
  have d₃ := u₀.contains h t.right.2 (d.mono fun _ h => h.2.2)
  refine ⟨e,f,g,t.left.listed,t.middle.listed,t.right.listed,?_⟩
  filter_upwards [v.atPoint,t.layout,t.left.1.atPoint,t.left.2.atPoint,t.middle.1.atPoint,
    t.middle.2.atPoint,t.right.1.atPoint,t.right.2.atPoint,t.fits,u₀.holds,u₀.pairs h v,
    d₁,d₂,d₃,SigmaShale.rough w j,z,SigmaPin.one h.setup.one]
    with i p₁ y b₁ q₁ c₁ r₁ a₁ s₁ t₀ v₁ v₂ v₃ v₄ v₅ k₀ h₀ o
  refine ⟨p₁,?_,⟨b i,q i,c i,r i,a i,s i,y,⟨b₁,q₁⟩,⟨c₁,r₁⟩,a₁,s₁⟩,t₀,k₀,v₁,v₂,v₃,v₄,v₅⟩
  have a₀ : 0< current x p j.val i := lt_trans zero_lt_one (w.chain.gt _)
  exact next_value v₁ h₀ o a₀.ne' (w.chain.edge _)

#print axioms supplied
#print axioms nested
#print axioms inside
#print axioms complete
#print axioms extend_of

end
end SigmaHarbourPacket
