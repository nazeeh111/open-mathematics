import BinaryPeriod
import BinaryCard

/-! Any shift-stable subspace of the even kernel has
dimension divisible by 36. The rank is stated by cardinality
of the actual space of binary linear combinations of translates. -/
namespace Legendre.Binary
open Finset
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 512

def step (u : ZMod 37) : C := 9*(u.val : C)
set_option maxHeartbeats 4000000 in
theorem step_plus : ∀ i j, step (i+j) = step i + step j := by decide

theorem step_zero : step 0 = 0 := by decide

theorem step_diff (i j : ZMod 37) : step (i-j) = step i - step j := by
  apply eq_sub_iff_add_eq.mpr
  rw [← step_plus,sub_add_cancel]

theorem step_inj : ∀ i, step i = 0 ∨ step i = 111 ∨ step i = 222 → i=0 := by decide

def Stable (S : AddSubgroup R) : Prop := ∀ x ∈ S, ∀ y, x*y ∈ S

theorem kernel_stable (d : R) : Stable (kernel d) :=
  fun _ h _ => mult_k h _

theorem Data.count {p q : R} (h : Data p q) {s : C} (S : AddSubgroup R)
    (closed : Stable S) (sub : S ≤ kernel (dis p q s)) :
    ∃ k ≤ 333, Nat.card S = 2^k ∧ 36 ∣ k := by
  classical
  obtain ⟨k,hk,hc⟩ := card_eq_pow cardR S
  refine ⟨k,hk,hc,pow_dvd k ?_⟩
  let A (i : ZMod 37) (x : S) : S :=
    ⟨x.val * e (step i),closed _ x.property _⟩
  letI : Fintype S := Fintype.ofFinite S
  let D : Finset S := univ.erase 0
  have hd (x : S) : x ∈ D ↔ x ≠ 0 := by simp [D]
  have a0 : ∀ x, A 0 x = x := by
    intro x
    apply Subtype.ext
    change x.val * e (step 0) = x.val
    rw [step_zero,e_zero,mul_one]
  have act : ∀ i j x, A i (A j x) = A (i+j) x := by
    intro i j x
    apply Subtype.ext
    change x.val * e (step j) * e (step i) = x.val * e (step (i+j))
    rw [mul_assoc,e_add,step_plus,add_comm (step i)]
  have nz : ∀ x : S, x ≠ 0 → x.val ≠ 0 := fun x a b => a (Subtype.ext b)
  have free : ∀ x ∈ D, Function.Injective (fun i => A i x) := by
    intro x hx i j eq
    have u := congrArg (fun t : S => t.val) eq
    change x.val * e (step i) = x.val * e (step j) at u
    have v : x.val ∈ per (step (i-j)) := by
      rw [inP,step_diff,sub_eq_add_neg,← e_add,mul_comm _ x.val,
        ← mul_assoc,u,mul_assoc,e_add,add_neg_cancel,e_zero,mul_one]
    exact sub_eq_zero.mp (step_inj _ (h.stab (sub x.property) v (nz x ((hd x).mp hx))))
  have kept : ∀ x ∈ D, ∀ i, A i x ∈ D := by
    intro x hx i
    apply (hd _).mpr
    intro z
    have f : A (-i) 0 = 0 := Subtype.ext (zero_mul _)
    exact (hd x).mp hx (by
      have t := congrArg (A (-i)) z
      rw [act,neg_add_cancel,a0,f] at t
      exact t)
  have z := count_free A a0 act D kept free
  have cc : D.card = Fintype.card S-1 := by rw [show D = univ.erase 0 from rfl,
    card_erase_of_mem (mem_univ _),card_univ]
  rw [ZMod.card,cc,← Nat.card_eq_fintype_card,hc] at z
  exact z

theorem Data.small {p q : R} (h : Data p q) (s : C) :
    Nat.card (kernel (dis p q s)) ^ 2 ≤ 2^333 := by
  let K := kernel (dis p q s)
  let f : K × K → R := fun y => y.1.val + rev y.2.val
  have inj : Function.Injective f := by
    rintro ⟨u,v⟩ ⟨x,y⟩ eq
    change u.val + rev v.val = x.val + rev y.val at eq
    have a : u.val-x.val=rev y.val-rev v.val := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact eq.trans (add_comm _ _)
    have b (t : K) : rev (dis p q s) * rev t.val = 0 := by
      rw [← rev_mul,((inK _ _).mp t.property).1,rev_zero]
    have c := h.elim (s:=s) (K.sub_mem u.property x.property) (by
      rw [a,mul_sub,b,b,sub_self])
    have d := sub_eq_zero.mp c
    rw [d,add_right_inj] at eq
    exact Prod.ext (Subtype.ext d) (Subtype.ext (by simpa only [rev_rev] using congrArg rev eq))
  rw [sq,← Nat.card_prod,← cardR]
  exact Nat.card_le_card_of_injective f inj

theorem const_count : Nat.card {z : R // G*z=z} = 2 := by
  let v : F ≃ {z : R // G*z=z} :=
    { toFun := fun a => ⟨word (fun _ => a),by
        ext i
        rw [mul_comm,timesG,word_apply]
        simp only [word_apply,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
          show ((333:ℕ):F) = 1 by decide,one_mul]⟩
      invFun := fun z => z.val 0
      left_inv := by intro a; exact word_apply _ _
      right_inv := by
        intro z
        apply Subtype.ext
        ext i
        change word (fun _ => z.val 0) i = z.val i
        rw [word_apply]
        have a : ∀ s : C, (∑ j, z.val j) = z.val s := by
          intro s
          rw [← timesG _ s,mul_comm,z.property]
        exact (a 0).symm.trans (a i) }
  rw [← Nat.card_congr v,Nat.card_eq_fintype_card,ZMod.card]

theorem split_kernel {d : R} (h : d*G=0) : Nat.card (ann d) = 2 * Nat.card (kernel d) := by
  let V := {z : R // G*z=z}
  let a (x : ann d) : V := ⟨G*x.val,by rw [← mul_assoc,GG]⟩
  let b (x : ann d) : kernel d := ⟨x.val-G*x.val,(inK _ _).mpr (by
    rw [mul_sub,← mul_assoc d,h,zero_mul,((inA _ _).mp x.property),sub_zero,
        mul_sub,← mul_assoc,GG,sub_self]
    exact ⟨rfl,rfl⟩)⟩
  let c (z : V × kernel d) : ann d := ⟨z.2.val + z.1.val,(inA _ _).mpr (by
    have t : d*z.1.val=0 := by
      calc
        _ = d * (G*z.1.val) := congrArg (d * ·) z.1.property.symm
        _ = 0 := by rw [← mul_assoc,h,zero_mul]
    rw [mul_add,t,((inK _ _).mp z.2.property).1,zero_add])⟩
  let e : ann d ≃ V × kernel d :=
    { toFun := fun x => (a x,b x)
      invFun := c
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨y,x⟩
        have h1 : G*(x.val+y.val)=y.val := by
          rw [mul_add,((inK _ _).mp x.property).2,zero_add,y.property]
        apply Prod.ext
        · exact Subtype.ext h1
        · apply Subtype.ext
          change x.val+y.val-G*(x.val+y.val)=x.val
          rw [h1,add_sub_cancel_right] }
  rw [Nat.card_congr e,Nat.card_prod,const_count]

def space (d : R) := (AddMonoidHom.mulLeft d).range

theorem rank_relation {d : R} (h : d*G=0) :
    Nat.card (space d) * (2 * Nat.card (kernel d)) = 2^333 := by
  rw [← split_kernel h,← cardR]
  exact card_image_ker (AddMonoidHom.mulLeft d)

theorem Data.possible {p q : R} (h : Data p q) (s : C) :
    ∃ r : ℕ, Nat.card (space (dis p q s)) = 2^r ∧ r ∈ [188,224,260,296,332] := by
  obtain ⟨r,_,hr⟩ := card_eq_pow cardR (space (dis p q s))
  obtain ⟨d,_,hd,u,hu⟩ := h.count (s:=s) _ (kernel_stable _) le_rfl
  have bound := h.small s
  rw [hd,← pow_mul,Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))] at bound
  have q0 := rank_relation (h.disG s)
  rw [hr,hd,← pow_succ',← pow_add] at q0
  have k := (Nat.pow_right_injective (by decide : 1 < (2:ℕ))) q0
  refine ⟨r,hr,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

end
end Legendre.Binary
