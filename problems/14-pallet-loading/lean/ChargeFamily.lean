import RAMVerifier

/-! The normalized hard family. The reduction really leaves the k
target tiles and k vacancies for search. -/
namespace PalletLoading.Waste.RAM.Lower
open Lines Grids
variable {k : ℕ}

def p (k : ℕ) := k*(k+1)
def g (k : ℕ) := 2^k
def small (k : ℕ) : Board := ⟨p k + 1,k,k,k+1,k⟩
def raw (k : ℕ) : Board := ⟨g k*(p k+1),g k*k,g k*k,g k*(k+1),k⟩

theorem cop (k : ℕ) : k.Coprime (k+1) := by
  change k.gcd (k+1)=1
  rw [Nat.add_comm k 1,Nat.gcd_add_self_right,Nat.gcd_one_right]

theorem normalized (k : ℕ) :
    let x := raw k
    normal x.W x.H x.a x.b x.n=small k := by
  have pos : 0<g k := Nat.pow_pos (by decide : 0<2)
  have div (y : ℕ) : g k*y/g k=y := Nat.mul_div_cancel_left _ pos
  simp only [normal,raw,small,Nat.gcd_mul_left,(cop k).gcd_eq_one,mul_one,div,
    min_eq_left (Nat.le_succ _),max_eq_right (Nat.le_succ _)]

theorem area (k : ℕ) : (p k+1)*k=k*(k*(k+1))+k := by unfold p; ring

theorem pack (h : 2≤k) : RealPacks (p k + 1) k k (k+1) k := by
  let q : Box := ⟨0,0,p k,k⟩
  have align : Aligned k (k+1) q := Or.inr ⟨dvd_mul_left _ _,dvd_rfl⟩
  have room : Within (p k+1) k q := by simp [Within,q]
  have c := one q align room
  have e : q.w*q.h=k*(k*(k+1)) := by dsimp [q,p]; ring
  rw [e] at c
  exact c.sound (by omega) (by omega)

theorem cut (h : 2≤k) : (small k).cut k=.search (small k) := by
  have lt : k<p k := by unfold p; nlinarith
  have pos : 0<p k := by omega
  have low : (p k+1)/p k=1 := by
    rw [add_comm,Nat.add_div_right _ pos,Nat.div_eq_of_lt (by omega)]
  have high : k/p k=0 := Nat.div_eq_of_lt lt
  have short : ¬(small k).Long := by
    unfold Board.Long small
    dsimp only
    change ¬ (3≤(p k+1)/p k ∧ 3≤k/p k ∧ _)
    omega
  have hard : ¬ (small k).Easy k := by
    rw [Board.Easy]
    exact fun g => g.elim (by dsimp only [small]; omega) (fun e => short e.1)
  have retainedPos : 0<retained k (k+1) k k :=
    Nat.mul_pos (by omega) (by omega)
  have per : periods (p k+1) k k (k+1) k=0 := by
    change (p k+1)/p k-retained k (k+1) k k=0
    omega
  rw [Board.cut,if_neg hard,if_neg short]
  have cond : ¬ 3*((small k).a*(small k).b)≤(small k).H := by
    change ¬ 3*p k≤k
    omega
  rw [if_neg cond]
  simp only [small,per,true_or,if_true,reducedWidth,reducedCount,zero_mul,Nat.sub_zero]

theorem same (h : 2≤k) :
    let x := raw k
    kernel x.W x.H x.a x.b x.n=.search (small k) ∧
    parameter x.W x.H x.a x.b x.n=k := by
  have slackEq : slack (small k)=k := by
    change (p k+1)*k-k*(k*(k+1))=k
    rw [area]
    omega
  have ok : (small k).Ok k :=
    ⟨Nat.succ_pos _,by change 0<k; omega,by change 0<k; omega,
      Nat.le_succ _,cop k,by change 0<k; omega,area k⟩
  have f := pack h
  have u := bar_lower f (area k) (.inl rfl) (by omega)
  have v := bar_lower f (area k) (.inr rfl) (by omega)
  have order : k≤p k+1 := (Nat.le_mul_of_pos_right k (Nat.succ_pos k)).trans (Nat.le_succ _)
  have sort : (small k).sort=small k := by
    simp only [Board.sort,small,max_eq_left order,min_eq_right order]
  have base : ((Plan.choose (small k) k).result (small k) k)=small k :=
    by rw [Plan.result,if_pos (show (small k).b≤2*k from by change k+1≤_; omega)]
  let x := raw k
  change calculate (normal x.W x.H x.a x.b x.n)=_ ∧
    max 1 (slack (normal x.W x.H x.a x.b x.n))=_
  have eq : normal x.W x.H x.a x.b x.n=small k := normalized k
  have tests : bar (small k).W (small k).H (small k).a≤k ∧
      bar (small k).W (small k).H (small k).b≤k := ⟨u,v⟩
  rw [eq,calculate]
  rw [slackEq,if_pos ok,if_neg (by omega : k≠0),if_pos tests,Plan.outcome,base,sort]
  exact ⟨cut h,max_eq_right (by omega)⟩

#print axioms normalized
#print axioms pack
#print axioms same
end PalletLoading.Waste.RAM.Lower
