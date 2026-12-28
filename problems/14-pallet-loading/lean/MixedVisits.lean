import StackTables

/-! The repeated-visit charge. We isolate the counting implications
of the prefix identities, using integer cuts. All order and sample
hypotheses are explicit. Constructing the path from a packing is a
separate part of the argument. -/
namespace PalletLoading.MixedVisits
open Finset

variable {a b h d δ C T S i g : ℤ}

private theorem outside (low : i*a+h*δ<C) (high : C<(i+1)*a)
    (rep : C=g*a+S) (lo : 0≤S) (hi : S≤h*δ) (ap : 0<a) : False := by
  rcases le_or_gt g i with l|l
  · have := mul_le_mul_of_nonneg_right l ap.le
    omega
  have := mul_le_mul_of_nonneg_right (show i+1≤g by omega) ap.le
  omega

/-- A prefix through an interior cut of a singly deficient sample
lies strictly between the clean maximum and b. -/
theorem interior (ap : 0<a) (hp : 0<h) (inv : h*b=d*a+1)
    (low : i*a+h*δ<C) (high : C<(i+1)*a)
    (count : C+S=g*a+h*T) (sp : 0≤S) (unit : S≤1) (sub : S≤T)
    (last : T≤b+δ) (ending : T=b+δ → S=1) :
    δ<T ∧ T<b := by
  constructor
  · by_contra! small
    have v := mul_le_mul_of_nonneg_left small hp.le
    have bound := mul_le_mul_of_nonneg_right (show 1≤h by omega)
      (show 0≤T by omega)
    rw [one_mul] at bound
    exact outside low high (show C=g*a+(h*T-S) by omega) (by omega) (by omega) ap
  by_contra! large
  let r := 1+h*(T-b)-S
  have rep : C=(g+d)*a+r := by
    unfold r
    rw [add_mul,mul_sub]
    omega
  have rest := mul_nonneg hp.le (show 0≤T-b by omega)
  have le : r≤h*δ := by
    unfold r
    by_cases fin : T=b+δ
    · rw [fin,ending fin,show b+δ-b=δ by omega]
      omega
    have gap := mul_le_mul_of_nonneg_left (show T-b+1≤δ by omega) hp.le
    rw [mul_add,mul_one] at gap
    omega
  exact outside low high rep (by unfold r;omega) le ap

/-- No prefix value at such a cut can occur at a clean cut. -/
theorem forbidden {j t : ℤ} (bp : 0<b) (inv : h*b=d*a+1)
    (mid : δ<T ∧ T<b) (tn : 0≤t) (hi : t≤δ) :
    b*i+d*T≠b*j+d*t := by
  intro eq
  have id : T-t=b*(h*(T-t)+a*(i-j)) := by
    have e1 := congrArg (fun z => z*a) eq
    have e2 := congrArg (fun z => z*(T-t)) inv
    dsimp only at e1 e2
    nlinarith only [e1,e2]
  rcases le_or_gt (h*(T-t)+a*(i-j)) 0 with le|gt
  · have := mul_nonpos_of_nonneg_of_nonpos bp.le le
    omega
  have := mul_le_mul_of_nonneg_left (show 1≤h*(T-t)+a*(i-j) by omega) bp.le
  rw [mul_one] at this
  omega

/-- Successive clean cuts of a common plateau bracket intervening
dirty cuts. The total rise is at least their number. -/
theorem bracket {n : ℕ} (bp : 0<b) (inv : h*b=d*a+1) (dp : 0<d)
    (G : ℤ) (clean dark levels : ℕ → ℤ)
    (small : ∀ i, i≤n → 0≤clean i ∧ clean i≤δ)
    (mid : ∀ i, i<n → δ<dark i ∧ dark i<b)
    (between : ∀ i, i<n → b*G+d*clean i≤b*levels i+d*dark i ∧
        b*levels i+d*dark i≤b*G+d*clean (i+1)) :
    clean 0+n ≤ clean n := by
  have step (i : ℕ) (hi : i<n) : clean i<clean (i+1) := by
    obtain ⟨l,r⟩ := between i hi
    have bad := forbidden (i:=levels i) (j:=G) bp inv (mid _ hi)
      (small i hi.le).1 (small i hi.le).2
    have gt : d*clean i < d*clean (i+1) := by omega
    exact lt_of_mul_lt_mul_left gt dp.le
  have rise (v : ℕ) (le : v≤n) : clean 0+v≤clean v := by
    induction v with
    | zero => simp
    | succ v ih =>
      have := step v le
      have := ih (by omega)
      omega
  exact rise n le_rfl

/-- At a join all first indices occur before every second index.
The congruence need not say which first index comes earliest. -/
theorem repeats {A r u : ℕ} (S : Finset ℕ) (next : ℕ → ℕ)
    (cut : ∀ k ∈ S, k<u ∧ u≤next k)
    (short : ∀ k ∈ S, next k-k<A)
    (offset : ∀ k ∈ S, (next k-k)%A=r%A) :
    S.card≤r := by
  have inside : S ⊆ Ico (u-r) u := by
    intro k hk
    have eq := offset k hk
    rw [Nat.mod_eq_of_lt (short k hk)] at eq
    have bound := Nat.mod_le r A
    obtain ⟨lo,hi⟩ := cut k hk
    exact mem_Ico.mpr ⟨by omega,lo⟩
  have le := card_le_card inside
  rw [Nat.card_Ico] at le
  omega

/-- Data recorded at a join with a repeated pair. The distance in
periods between its two underlying rows is r+1. -/
structure Join (a b d δ : ℤ) where
  indices : Finset ℕ
  next : ℕ → ℕ
  split : ℕ
  r : ℕ
  cut : ∀ k ∈ indices, k<split ∧ split≤next k
  short : ∀ k ∈ indices, next k-k<a.toNat
  residue : ∀ k ∈ indices, (next k-k)%a.toNat=r%a.toNat
  plateau : ℤ
  clean : ℕ → ℤ
  dark : ℕ → ℤ
  levels : ℕ → ℤ
  small : ∀ i, i≤r → 0≤clean i ∧ clean i≤δ
  mid : ∀ i, i<r → δ<dark i ∧ dark i<b
  between : ∀ i, i<r →
    b*plateau+d*clean i ≤ b*levels i+d*dark i ∧
    b*levels i+d*dark i ≤ b*plateau+d*clean (i+1)

theorem Join.cost (v : Join a b d δ) (bp : 0<b) (inv : h*b=d*a+1) (dp : 0<d) :
    v.clean 0+v.indices.card ≤ v.clean v.r := by
  have size := repeats v.indices v.next v.cut v.short v.residue
  have charge := bracket bp inv dp v.plateau v.clean v.dark v.levels v.small v.mid v.between
  omega

/-- A single clean sample works at every charged join. -/
theorem charge {n : ℕ} (bp : 0<b) (inv : h*b=d*a+1) (dp : 0<d)
    (v : ℕ → Join a b d δ) (stock : ℕ → ℤ)
    (zero : 0≤stock 0) (endpt : stock n≤δ)
    (order : ∀ i, i<n → stock i ≤ (v i).clean 0 ∧
      (v i).clean (v i).r≤stock (i+1)) :
    (∑ i ∈ range n, ((v i).indices.card:ℤ))≤δ := by
  have bound (k : ℕ) (hk : k≤n) :
      (∑ i ∈ range k, ((v i).indices.card:ℤ))≤stock k := by
    induction k with
    | zero => simpa using zero
    | succ k ih =>
      rw [sum_range_succ]
      have cap := ih (by omega)
      have q := (v k).cost bp inv dp
      have l := order k hk
      omega
  exact (bound n le_rfl).trans endpt

#print axioms interior
#print axioms forbidden
#print axioms repeats
#print axioms charge
end PalletLoading.MixedVisits
