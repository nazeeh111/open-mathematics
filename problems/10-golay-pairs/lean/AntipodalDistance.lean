import Golay

namespace AntipodalDistance
open Golay

private def sum (n : Nat) (x : Row) := ((List.range n).map x).sum

private theorem snoc (xs : List Int) (v : Int) : (xs ++ [v]).sum = xs.sum+v := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem succSum (n : Nat) (x : Row) : sum (n+1) x = sum n x + x n := by
  simp [sum,List.range_succ,snoc]

private theorem revSum (n : Nat) (f : Row) : sum n (fun i => f (n-1-i)) = sum n f := by
  unfold sum
  have rev : (List.range n).reverse = (List.range n).map (fun i => n-1-i) := by
    simpa [← List.range_eq_range'] using (List.reverse_range' (s:=0) (n:=n))
  have rs (xs : List Int) : xs.reverse.sum = xs.sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [snoc,ih,Int.add_comm]
  have he := rs ((List.range n).map f)
  rwa [← List.map_reverse,rev,List.map_map] at he

private theorem congrSum (n : Nat) (x y : Row) (h : ∀ i, i<n → x i=y i) :
    sum n x=sum n y := by
  unfold sum; congr 1
  exact List.map_congr_left (fun i hi => h i (List.mem_range.mp hi))

private theorem addSum (n : Nat) (x y : Row) :
    sum n (fun i => x i+y i)=sum n x+sum n y := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [succSum,ih]; omega

private theorem mulSum (n : Nat) (x : Row) (c : Int) :
    sum n (fun i => x i*c)=sum n x*c := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp [succSum,ih,Int.add_mul]

private def off (n : Nat) (x : Row) := sum n (fun i => corr n (i+1) x)

private theorem offSucc (n : Nat) (x : Row) :
    off (n+1) x=off n x + sum n x*x n := by
  unfold off
  rw [succSum,show corr (n+1) (n+1) x=0 by simp [corr],Int.add_zero]
  have step (i : Nat) (hi : i<n) :
      corr (n+1) (i+1) x = corr n (i+1) x + x (n-1-i)*x n := by
    change sum ((n+1)-(i+1)) _ = sum (n-(i+1)) _ + _
    rw [show n+1-(i+1)=(n-(i+1))+1 by omega,succSum]
    simp only [show n-(i+1)=n-1-i by omega,show n-1-i+(i+1)=n by omega]
  rw [congrSum _ _ _ step,addSum,mulSum,revSum]

private theorem square (n : Nat) (x : Row) (h : binary n x) :
    sum n x * sum n x = n + 2*off n x := by
  induction n with
  | zero => simp [sum,off]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    rw [succSum,offSucc,Int.add_mul,Int.mul_add,Int.mul_add,hh]
    have hx := h n (by omega)
    rcases hx with e|e <;> rw [e] <;> simp <;> omega

private theorem totalZero (n : Nat) (x : Row) (h : ∀ i, i<n → x i=0) :
    sum n x=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succSum,ih (fun i hi => h i (by omega)),h n (by omega)]; rfl

private theorem spectrum (n : Nat) (x y : Row) (hx : binary n x) (hy : binary n y)
    (hc : complementary n x y) : sum n x*sum n x + sum n y*sum n y = 2*n := by
  have hz : off n x + off n y=0 := by
    unfold off; rw [← addSum]; apply totalZero
    intro i hi
    by_cases h : i+1<n
    · exact hc _ (by omega) h
    · simp [corr,show n-(i+1)=0 by omega]
  rw [square n x hx,square n y hy]; omega

private theorem sumMod (n : Nat) (x y : Row) (h : ∀ i, i<n → x i%4=y i%4) :
    sum n x%4=sum n y%4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi := ih (fun i hi => h i (by omega))
    have hj := h n (by omega)
    rw [succSum,succSum]; omega

private theorem splitSum (m n : Nat) (x : Row) :
    sum (m+n) x=sum m x+sum n (fun i => x (m+i)) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [show m+(n+1)=(m+n)+1 by omega,succSum,ih,succSum]; omega

/-- Ordinary Hamming distance between the antipodal products and their reversal. -/
def distance (q : Nat) (x : Row) : Int :=
  sum (2*q) (fun i => if x i*x (i+2*q) = x (2*q-1-i)*x (2*q-1-i+2*q) then 0 else 1)

private theorem groupSum (q : Nat) (x : Row) :
    sum (4*q) x = sum q (fun i => x i + x (2*q-1-i) + x (i+2*q) + x (2*q-1-i+2*q)) := by
  let y : Row := fun i => x (i+2*q)
  have halves (a : Row) : sum (2*q) a=sum q a+sum q (fun i => a (2*q-1-i)) := by
    rw [show 2*q=q+q by omega,splitSum]
    congr 1
    rw [← revSum q (fun i => a (q+i))]
    apply congrSum
    intro i hi
    congr 1; omega
  rw [show 4*q=2*q+2*q by omega,splitSum]
  have sh : sum (2*q) (fun i => x (2*q+i))=sum (2*q) y := by
    apply congrSum; intro i _; simp [y,Nat.add_comm]
  rw [sh,halves x,halves y,addSum,addSum,addSum]
  dsimp [y]; omega

private theorem rowDistance (q : Nat) (x : Row) (hx : binary (4*q) x) :
    distance q x % 4=sum (4*q) x%4 := by
  let mismatch : Row := fun i => if x i*x (i+2*q)=x (2*q-1-i)*x (2*q-1-i+2*q) then 0 else 1
  change sum (2*q) mismatch % 4 = _
  have h : sum (2*q) mismatch=sum q (fun i => mismatch i+mismatch i) := by
    rw [show 2*q=q+q by omega,splitSum,addSum]
    congr 1
    rw [← revSum q (fun i => mismatch (q+i))]
    apply congrSum
    intro i hi
    simp only [mismatch,show q+(q-1-i)=2*q-1-i by omega,
      show 2*q-1-(2*q-1-i)=i by omega]
    simp only [eq_comm (a:=x (2*q-1-i)*x (2*q-1-i+2*q))]
  rw [h,groupSum q x]; apply sumMod
  intro i hi
  rcases hx i (by omega) with a|a <;> rcases hx (2*q-1-i) (by omega) with b|b <;>
    rcases hx (i+2*q) (by omega) with c|c <;> rcases hx (2*q-1-i+2*q) (by omega) with d|d <;>
    simp [mismatch,a,b,c,d]

private theorem squareResidues (a b q : Int) (h : a*a+b*b=8*q) :
    a%4=(2*q)%4 ∧ b%4=(2*q)%4 := by
  let i : Fin 16 := ⟨(a%16).toNat, by omega⟩
  let j : Fin 16 := ⟨(b%16).toNat, by omega⟩
  let k : Fin 2 := ⟨(q%2).toNat, by omega⟩
  have hi : (i.val:Int)=a%16 := by dsimp [i]; omega
  have hj : (j.val:Int)=b%16 := by dsimp [j]; omega
  have hk : (k.val:Int)=q%2 := by dsimp [k]; omega
  have table : ∀ (i j : Fin 16) (k : Fin 2),
      (((i.val:Int)*i.val+(j.val:Int)*j.val)%16=8*k.val) →
      (i.val:Int)%4=2*k.val ∧ (j.val:Int)%4=2*k.val := by decide
  have congruence : ((a%16)*(a%16)+(b%16)*(b%16))%16=8*(q%2) := by
    calc
      _ = (a*a+b*b)%16 := by simp only [Int.add_emod,Int.mul_emod,Int.emod_emod]
      _ = _ := by rw [h]; omega
  have both := table i j k (by rwa [hi,hj,hk])
  rw [hi,hj,hk] at both
  omega

/-- Each raw row of an ordinary binary Golay pair of length 4q has antipodal
reversal distance congruent to 2q modulo four. -/
theorem both_distance_mod_four (q : Nat) (x y : Row)
    (hx : binary (4*q) x) (hy : binary (4*q) y) (hc : complementary (4*q) x y) :
    distance q x%4=(2*(q:Int))%4 ∧ distance q y%4=(2*(q:Int))%4 := by
  have spec := spectrum (4*q) x y hx hy hc
  have num : (2*((4*q : Nat) : Int))=8*(q:Int) := by omega
  rw [num] at spec
  rw [rowDistance q x hx,rowDistance q y hy]
  exact squareResidues _ _ _ spec

#print axioms both_distance_mod_four
end AntipodalDistance
