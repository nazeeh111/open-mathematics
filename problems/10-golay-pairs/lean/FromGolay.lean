import Mirror
import SelectorIdentity

namespace FromGolay
open Golay GolaySelector

def leftHalf (x y : Row) : Row := fun i => (x i + y i)/2
def rightHalf (x y : Row) : Row := fun i => (x i - y i)/2
def reflect (n : Nat) (x : Row) : Row := intReverse (n-1) x
def Urow (n : Nat) (x y : Row) : Row := fun i =>
  if i < n then leftHalf (leftHalf x y) (reflect n (rightHalf x y)) i else 0
def Vrow (n : Nat) (x y : Row) : Row := fun i =>
  if i < n then rightHalf (leftHalf x y) (reflect n (rightHalf x y)) i else 0
def agree (n : Nat) (x y : Row) : Coefficients :=
  fun i => decide (i < n ∧ x i = y i)
def unitRow (n : Nat) : Coefficients := fun i => decide (i < n)

private theorem split_at (f g : Int) (hf : f = 1 ∨ f = -1) (hg : g = 1 ∨ g = -1) :
    f = (f+g)/2 + (f-g)/2 ∧ g = (f+g)/2 - (f-g)/2 := by
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> decide

private theorem lookup (a b c d : Int)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=1 ∨ c= -1) (hd : d=1 ∨ d= -1)
    (hm : a=b ↔ c≠d) :
    let p := (a+b)/2
    let r := (c-d)/2
    let u := (p+r)/2
    let v := (p-r)/2
    p=u+v ∧ r=u-v ∧ (parity u ^^ parity v) = decide (a=b) ∧
    parity v = (decide (a=b) && decide (a=d)) ∧
    (parity v ^^ parity (((c+d)/2 + (a-b)/2)/2)) = decide (a=d) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | decide | simp_all

private theorem local_data (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y)
    (i : Nat) (hi : i<n) :
    let p := leftHalf x y
    let r := reflect n (rightHalf x y)
    let u := Urow n x y
    let v := Vrow n x y
    p i=u i+v i ∧ r i=u i-v i ∧ (parity (u i) ^^ parity (v i)) = agree n x y i ∧
    parity (v i) = (agree n x y i && agree n x (reflect n y) i) ∧
    (parity (v i) ^^ parity (u (n-1-i))) = agree n x (reflect n y) i := by
  have hj : n-1-i<n := by omega
  have hi' : i ≤ n-1 := by omega
  have hj' : n-1-i ≤ n-1 := by omega
  have he : n-1-(n-1-i)=i := by omega
  simpa only [leftHalf,rightHalf,reflect,intReverse,Urow,Vrow,agree,hi,hj,hi',hj',
    if_true,he,true_and] using lookup (x i) (y i) (x (n-1-i)) (y (n-1-i))
      (hx i hi) (hy i hi) (hx _ hj) (hy _ hj) (mirror_agreement n hn x y hx hy hc i hi)

private def sigma (f : Row) (m : Nat) : Int := ((List.range m).map f).sum

private theorem snoc (xs : List Int) (v : Int) : (xs ++ [v]).sum = xs.sum+v := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.add_assoc]

private theorem sigma_succ (f : Row) (m : Nat) :
    sigma f (m+1) = sigma f m+f m := by simp [sigma,List.range_succ,snoc]

private theorem sigma_congr (m : Nat) (f g : Row) (h : ∀ i, i<m → f i=g i) :
    sigma f m = sigma g m := by
  unfold sigma
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

private theorem reverse_sum (xs : List Int) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [snoc,ih,Int.add_comm]

private theorem sigma_reflect (f : Row) (m : Nat) :
    sigma (fun i => f (m-1-i)) m = sigma f m := by
  unfold sigma
  have rev : (List.range m).reverse = (List.range m).map (fun i => m-1-i) := by
    simpa [← List.range_eq_range'] using (List.reverse_range' (s:=0) (n:=m))
  have he := reverse_sum ((List.range m).map f)
  rwa [← List.map_reverse,rev,List.map_map] at he

theorem corr_reflect (n k : Nat) (x : Row) : corr n k (reflect n x) = corr n k x := by
  change sigma _ _ = sigma _ _
  rw [← sigma_reflect (fun j => x j*x (j+k)) (n-k)]
  apply sigma_congr
  intro i hi
  have h1 : i ≤ n-1 := by omega
  have h2 : i+k ≤ n-1 := by omega
  simp only [reflect,intReverse,h1,h2,if_true]
  rw [show n-k-1-i = n-1-(i+k) by omega, show n-1-(i+k)+k = n-1-i by omega,Int.mul_comm]

private theorem dot (u v r s : Int) :
    (u+v)*(r+s)+(u-v)*(r-s) = 2*(u*r+v*s) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

private theorem double_corr (n k : Nat) (x y u v : Row)
    (h : ∀ i, i<n → x i=u i+v i ∧ y i=u i-v i) :
    corr n k x + corr n k y = 2*(corr n k u + corr n k v) := by
  have aux (m : Nat) (hm : m ≤ n-k) :
      sigma (fun i => x i*x (i+k)) m + sigma (fun i => y i*y (i+k)) m =
      2*(sigma (fun i => u i*u (i+k)) m + sigma (fun i => v i*v (i+k)) m) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have hi := ih (by omega)
      have h1 := h m (by omega)
      have h2 := h (m+k) (by omega)
      have t := dot (u m) (v m) (u (m+k)) (v (m+k))
      rw [←h1.1,←h1.2,←h2.1,←h2.2] at t
      repeat' rw [sigma_succ]
      omega
  exact aux _ (by omega)

theorem quadruple_corr (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (k : Nat) :
    corr n k x + corr n k y = 4*(corr n k (Urow n x y)+corr n k (Vrow n x y)) := by
  have first := double_corr n k x y (leftHalf x y) (rightHalf x y)
    (fun i hi => split_at _ _ (hx i hi) (hy i hi))
  have second := double_corr n k (leftHalf x y) (reflect n (rightHalf x y))
      (Urow n x y) (Vrow n x y) (fun i hi => by
        have l := local_data n hn x y hx hy hc i hi
        exact ⟨l.1,l.2.1⟩)
  rw [corr_reflect] at second
  omega


private theorem sigma_shift (f : Row) (m : Nat) :
    sigma f (m+1) = f 0 + sigma (fun j => f (j+1)) m := by
  induction m with
  | zero => simp [sigma,List.range_succ]
  | succ m ih =>
    rw [sigma_succ, ih, sigma_succ]
    omega

private theorem sigma_split (f : Row) (a b : Nat) :
    sigma f (a+b) = sigma f a + sigma (fun j => f (j+a)) b := by
  induction b with
  | zero => simp [sigma]
  | succ b ih =>
    rw [show a+(b+1)=a+b+1 by omega,sigma_succ,ih,sigma_succ,Nat.add_comm b a]
    omega

private theorem sigma_zero (m : Nat) (f : Row) (hz : ∀ i, i<m → f i=0) : sigma f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sigma_succ,ih (by intro i hi; exact hz i (by omega)),hz m (by omega)]; rfl

private theorem convolution (f g : Row) (t : Nat) :
    intMul f g t = sigma (fun i => f i * g (t-i)) (t+1) := by
  induction t generalizing f with
  | zero => simp [intMul,sigma,List.range_succ]
  | succ t ih =>
    rw [intMul,ih,sigma_shift (fun i => f i*g (t+1-i)) (t+1)]
    simp

/-- Interpret an ordinary polynomial product with full-width reversal as
the nonwrapping autocorrelation at the distance from its middle degree. -/
private theorem norm_lag (n : Nat) (hn : 0<n) (f : Row) (hf : ∀ i, n ≤ i → f i=0)
    (t : Nat) : intMul f (intReverse (n-1) f) t =
      corr n (if t ≤ n-1 then n-1-t else t-(n-1)) f := by
  rw [convolution]
  by_cases ht : t ≤ n-1
  · rw [if_pos ht]
    change sigma _ _ = sigma _ _
    rw [show n-(n-1-t)=t+1 by omega]
    apply sigma_congr
    intro i hi
    simp only [intReverse,if_pos (show t-i≤n-1 by omega)]
    rw [show n-1-(t-i)=i+(n-1-t) by omega]
  · rw [if_neg ht]
    let k := t-(n-1)
    let term : Row := fun i => f i*intReverse (n-1) f (t-i)
    change sigma term (t+1) = sigma (fun i => f i*f (i+k)) (n-k)
    rw [show t+1=k+n by dsimp [k]; omega,sigma_split]
    rw [sigma_zero k term (by
      intro i hi
      have h : ¬t-i ≤ n-1 := by dsimp [k] at hi; omega
      simp [term,intReverse,h])]
    rw [Int.zero_add]
    let rest := n-(n-k)
    have eq : n = (n-k)+rest := by dsimp [rest]; omega
    calc
      _ = sigma (fun i => term (i+k)) ((n-k)+rest) := by rw [←eq]
      _ = _ := by
        rw [sigma_split, sigma_zero rest _ (by
          intro i hi
          have h : n ≤ i+(n-k)+k := by omega
          simp [term,hf _ h])]
        rw [Int.add_zero]
        apply sigma_congr
        intro i hi
        have h : t-(i+k) ≤ n-1 := by dsimp [k]; omega
        have h' : n-1-(t-(i+k))=i := by dsimp [k] at *; omega
        simp only [term,intReverse,if_pos h,h']
        exact Int.mul_comm _ _

private theorem corr_zero (n : Nat) (x : Row) (hx : binary n x) : corr n 0 x = n := by
  have aux (m : Nat) (hm : m ≤ n) : sigma (fun i => x i*x (i+0)) m = m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [sigma_succ,ih (by omega)]
      rcases hx m (by omega) with he | he <;> simp [he]
  exact aux n (by omega)

private theorem split_norm (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (t : Nat) :
    let u := Urow n x y
    let v := Vrow n x y
    intMul u (intReverse (n-1) u) t + intMul v (intReverse (n-1) v) t =
      if t = n-1 then ((n / 2 : Nat) : Int) else 0 := by
  dsimp only
  rw [norm_lag n (by omega) _ (by intro i hi; simp [Urow,show ¬i<n by omega]),
      norm_lag n (by omega) _ (by intro i hi; simp [Vrow,show ¬i<n by omega])]
  let k := if t≤n-1 then n-1-t else t-(n-1)
  have h := quadruple_corr n hn x y hx hy hc k
  change corr n k _ + corr n k _ = _
  by_cases ht : t=n-1
  · have hk : k=0 := by simp [k,ht]
    rw [if_pos ht,hk]
    rw [hk,corr_zero n x hx,corr_zero n y hy] at h
    omega
  · rw [if_neg ht]
    by_cases hk : k<n
    · have hp : 0<k := by dsimp [k]; split <;> omega
      rw [hc k hp hk] at h
      omega
    · simp [corr,show n-k=0 by omega]


private theorem parity_sum (a b : Int) : parity (a+b) = (parity a ^^ parity b) := by
  have ha : a%2=0 ∨ a%2=1 := by omega
  have hb : b%2=0 ∨ b%2=1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [parity,Int.add_emod a b 2,ha,hb]

private theorem parity_reverse (w : Nat) (f : Row) :
    parity ∘ intReverse w f = reverse w (parity ∘ f) := by
  funext i
  by_cases hi : i≤w <;> simp [intReverse,reverse,hi,parity]

/-- Every ordinary product coefficient of the two actual agreement
selectors. The correction is the parity of n/2 at the central degree. -/
theorem from_golay (n : Nat) (hn : 1<n) (x y : Row)
    (hx : binary n x) (hy : binary n y) (hc : complementary n x y) (t : Nat) :
    let s := agree n x y
    let a := agree n x (reflect n y)
    (mul s a t ^^ mul (unitRow n) (fun i => s i && a i) t) =
      if t=n-1 then parity ((n/2 : Nat) : Int) else false := by
  let u := parity ∘ Urow n x y
  let v := parity ∘ Vrow n x y
  let s := agree n x y
  let a := agree n x (reflect n y)
  have hs : add u v = s := by
    funext i
    by_cases hi : i<n
    · exact (local_data n hn x y hx hy hc i hi).2.2.1
    · simp [add,u,v,s,Urow,Vrow,agree,hi,parity]
  have ha : add v (reverse (n-1) u) = a := by
    funext i
    by_cases hi : i<n
    · simpa only [add,reverse,if_pos (show i≤n-1 by omega)] using
        (local_data n hn x y hx hy hc i hi).2.2.2.2
    · simp [v,add,reverse,a,agree,hi,show ¬i≤n-1 by omega,Vrow,parity]
  have hv : v = fun i => s i && a i := by
    funext i
    by_cases hi : i<n
    · exact (local_data n hn x y hx hy hc i hi).2.2.2.1
    · simp [v,s,a,agree,Vrow,hi,parity]
  have hj : add (add u v) (reverse (n-1) (add u v)) = unitRow n := by
    rw [hs]
    funext i
    by_cases hi : i<n
    · have hm := mirror_agreement n hn x y hx hy hc i hi
      have h1 : i ≤ n-1 := by omega
      have h2 : n-1-i<n := by omega
      by_cases he : x i=y i
      · simp [s,agree,add,reverse,h1,h2,hi,he,hm.mp he,unitRow]
      · have hr : x (n-1-i)=y (n-1-i) := by omega
        simp [s,agree,add,reverse,h1,h2,hi,he,hr,unitRow]
    · simp [s,agree,add,reverse,hi,show ¬i≤n-1 by omega,unitRow]
  have iden := selector_identity (n-1) u v _ hj t
  rw [hs,ha] at iden
  change (mul s a t ^^ mul (unitRow n) (fun i => s i && a i) t) = _
  rw [←hv,iden]
  have h := congrArg parity (split_norm n hn x y hx hy hc t)
  simp only [parity_sum,parity_intMul,parity_reverse] at h
  by_cases he : t=n-1 <;> simpa [he,parity] using h

#print axioms from_golay
end FromGolay
