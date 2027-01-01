import ShortPeriods
import Examples

/-! Integer consequences of the two Euler identities. The first table
uses only the 36 possible triples of short-cycle counts. -/
namespace PlaneSix.Darts
open PlaneSix.Examples

abbrev Candidate (n a p u f g : ℕ) : Prop := n ∈ sizes ∨
    (n=40 ∧ a=30 ∧ p=0 ∧ u=0 ∧ g=1) ∨ (n=48 ∧ a=36 ∧ p=1 ∧ f=0)

abbrev Entry (d z f g : ℕ) : Prop :=
  d=1 ∨ d=5 ∨ d=6 ∨ (d=10 ∧ z=0 ∧ g=1) ∨ (d=12 ∧ z=2 ∧ f=0) ∨
  d=15 ∨ d=20 ∨ d=30 ∨ d=60

set_option maxRecDepth 4000 in
private theorem table : ∀ (z : Fin 3) (f : Fin 4) (g : Fin 3),
    let d := 60-(24*z.val+15*f.val+20*g.val)
    60%d=0 → Entry d z.val f.val g.val := by
  unfold Entry
  decide +kernel

theorem entry_of_counts {z f g d : ℕ} (law : d + 24*z + 15*f + 20*g=60)
    (dvd : d ∣ 60) : Entry d z f g := by
  have pos := Nat.pos_of_dvd_of_pos dvd (by decide)
  have zz : z<3 := by omega
  have ff : f<4 := by omega
  have gg : g<3 := by omega
  have t := table ⟨z,zz⟩ ⟨f,ff⟩ ⟨g,gg⟩
  change 60%(60-(24*z+15*f+20*g))=0 → Entry (60-(24*z+15*f+20*g)) z f g at t
  rw [show 60-(24*z+15*f+20*g)=d by omega] at t
  exact t (Nat.mod_eq_zero_of_dvd dvd)

end PlaneSix.Darts

namespace PlaneSix.Darts
open PlaneSix.Examples

private lemma forty {a p q f g : ℕ} (h : p+q=0) (ng : g=1)
    (ea : 3*a=2*(4*10)+10) : Candidate (4*10) a p (2*q+p) f g := by
  right
  left
  exact ⟨rfl,by omega,by omega,by omega,ng⟩

private lemma forty_eight {a p q f g : ℕ} (h : p+q=2) (nf : f=0)
    (ea : 3*a=2*(4*12)+12) (ap : a%5=p%5) :
    Candidate (4*12) a p (2*q+p) f g := by
  right
  right
  exact ⟨rfl,by omega,by omega,nf⟩

private lemma allowed {k a p q f g d : ℕ} (hk : k=1 ∨ k=2 ∨ k=4 ∨ k=7)
    (row : Entry d (p+q) f g) (ea : 3*a=2*(k*d)+d)
    (ap : a%5=p%5) (na : (k*d)%2=a%2) : Candidate (k*d) a p (2*q+p) f g := by
  rcases hk with rfl|rfl|rfl|rfl
  · rcases row with rfl|rfl|rfl|⟨rfl,-,-⟩|⟨rfl,-,-⟩|rfl|rfl|rfl|rfl <;> left <;> decide
  · clear ap na
    rcases row with rfl|rfl|rfl|⟨rfl,-,-⟩|⟨rfl,-,-⟩|rfl|rfl|rfl|rfl
    · exfalso; omega
    · exfalso; omega
    · left; decide
    · exfalso; omega
    · left; decide
    · left; decide
    · exfalso; omega
    · left; decide
    · left; decide
  · rcases row with rfl|rfl|rfl|⟨rfl,zz,gg⟩|⟨rfl,zz,ff⟩|rfl|rfl|rfl|rfl
    · exfalso; clear ap; omega
    · exfalso; clear ap; omega
    · left; decide
    · exact forty zz gg ea
    · exact forty_eight zz ff ea ap
    · exfalso; clear ap; omega
    · left; decide
    · left; decide
    · left; decide
  · rcases row with rfl|rfl|rfl|⟨rfl,-,-⟩|⟨rfl,-,-⟩|rfl|rfl|rfl|rfl <;> left <;> decide

private lemma projection_numbers {n a h k : ℕ} (hp : 0<h)
    (hn : n*h=60*k) (ha : a*h=40*k+20) :
    ∃ d, d ∣ 60 ∧ k*d=n ∧ 3*a=2*n+d := by
  have above : (3*a)*h=2*n*h+60 := by
    rw [mul_assoc, mul_assoc 2,hn,ha]
    omega
  have pos : 2*n < 3*a := by
    by_contra! contra
    have := Nat.mul_le_mul_right h contra
    omega
  let d := 3*a-2*n
  have dh : d*h=60 := by
    unfold d
    rw [Nat.sub_mul,above,Nat.add_sub_cancel_left]
  refine ⟨d,⟨h,dh.symm⟩,?_,by unfold d; omega⟩
  apply Nat.eq_of_mul_eq_mul_right hp
  rw [mul_assoc,dh,hn,mul_comm]

theorem integer_sieve {n a p u f g h k q : ℕ} (hp : 0<h)
    (hk : k=1 ∨ k=2 ∨ k=4 ∨ k=7) (hn : n*h=60*k) (ha : a*h=40*k+20)
    (eq : 3*a+12*(p+u)+15*f+20*g=2*n+60) (hu : u=2*q+p)
    (ap : a%5=p%5) (na : n%2=a%2) : Candidate n a p u f g := by
  obtain ⟨d,dvd,en,ea⟩ := projection_numbers hp hn ha
  have law : d+24*(p+q)+15*f+20*g=60 := by clear hk ap na; omega
  have row := entry_of_counts law dvd
  subst n u
  exact allowed hk row ea ap na

end PlaneSix.Darts

/-! Exact size classification of the finite and unrestricted orbits. -/
noncomputable section
namespace PlaneSix.Darts
open Function Finset
open PlaneSix.DiscreteCurvature.Triangulation
open Surface
open PlaneSix.Examples
open scoped Classical

theorem transitive_size {D : Type*} [Surface D] [Fintype D] (x : D)
    (conn : Connected r s x) : Fintype.card D ∈ sizes := by
  obtain ⟨h,k,ph,hk,hn,ha⟩ := double_projection x conn
  have eq := integral_curvature x conn
  obtain ⟨q,hu⟩ := fixed_on_fixed (r : D → D) (by decide : Nat.Prime 2)
  obtain ⟨j,hj⟩ := fixed_on_fixed (r : D → D) (by decide : Nat.Prime 5)
  have per (a : D) : (r^[5])^[2] a=a := by rw [←iterate_mul]; exact rotate_ten _
  obtain ⟨i,hi⟩ := prime_fixed ((r : D → D)^[5]) (by decide : Nat.Prime 2) per
  rcases integer_sieve ph hk hn ha eq hu (by omega) (by omega) with size|e|e
  · exact size
  · exact (exclude40 x conn e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2).elim
  · exact (exclude48 x conn e.1 e.2.1 e.2.2.1 e.2.2.2).elim

theorem classification (n : ℕ) : Realized n ↔ n ∈ sizes := by
  refine ⟨?_,all_attained⟩
  rintro ⟨r,s,ten,two,three,sep,x,h⟩
  letI : Surface (Fin n) := ⟨r,s,ten,two,three,sep⟩
  simpa only [Fintype.card_fin] using transitive_size x h

theorem orbit_size {α : Type*} (r s : α → α) (hr : ∀ x, r^[10] x=x)
    (hs : Involutive s) (ht : ∀ x, (r ∘ s)^[3] x=x)
    (hn : ∀ x, r^[5] x=x ∨ r^[5] (s x)=s x) (x : α) :
    ∃ V : Finset α, V.card ∈ sizes ∧ ∀ y,
      y ∈ V ↔ Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y := by
  let P := {y | Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y}
  have hp : P.Finite := PlaneSix.DiscreteCurvature.finite_orbit r s hr hs ht hn x
  let R : P → P := fun a => ⟨r a.val,a.property.tail (Or.inl rfl)⟩
  let S : P → P := fun a => ⟨s a.val,a.property.tail (Or.inr rfl)⟩
  let a : P := ⟨x,.refl⟩
  have conn : Connected R S a := by
    rintro ⟨y,hy⟩
    change Relation.ReflTransGen (fun a b => b = r a ∨ b = s a) x y at hy
    induction hy with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with rfl|rfl
      · exact ih.tail (Or.inl rfl)
      · exact ih.tail (Or.inr rfl)
  letI : Surface P := {
    r := R
    s := S
    rotate_ten := fun u => Subtype.ext (hr u.val)
    edge_involution := fun u => Subtype.ext (hs u.val)
    triangle := fun u => Subtype.ext (ht u.val)
    no_adjacent_centers := fun u =>
      (hn u.val).imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) }
  letI : Fintype P := hp.fintype
  have h := transitive_size a conn
  refine ⟨hp.toFinset, ?_, fun y => hp.mem_toFinset⟩
  rwa [Set.Finite.toFinset_eq_toFinset,Set.toFinset_card]

end PlaneSix.Darts
end
