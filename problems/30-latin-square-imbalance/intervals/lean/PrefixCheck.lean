import Orthogonal
import RankBlocks
import Witnesses

open Balance Balance.Frame Finset

example {n : ℕ} {L : Fin n → Fin n → Fin n} (hL : IsLatin L) (hn : n % 3 = 1)
    (h : (layoutOf hL).imbalance = 4*(n:ℚ)*(n-1)/9)
    (x y : Fin n → ℤ) (hx : ∑ r, x r = 0) (k : ℕ) (hk : k ≤ n) :
    16 * (∑ s, (∑ r, if ((layoutOf hL).pos r s).val < k then x r else 0) * y s)^6 ≤
      (((n : ℤ)-1)*(n+4))^2 * ((∑ r, x r^2)*(∑ s, y s^2))^3 :=
  prefix_sixth _ hn (((layoutOf hL).equality hn).mp h) x y hx k hk

#print axioms Layout.equality
#print axioms Layout.long_degree
#print axioms through85
#print axioms order97
#print axioms prefix_sixth

example (P : Layout 88) (h : P.imbalance = 10208/3) (S : Finset (Fin 88))
    (ho : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      (∑ r, (if (P.pos r s).val < 44 then (1:ℤ) else -1) *
             (if (P.pos r t).val < 44 then (1:ℤ) else -1)) = 0) :
    S.card ≤ 75 := by
  exact orthogonal88 P ((P.equality (by decide)).mp (by norm_num; norm_num at h; exact h)) S ho

#print axioms orthogonal_omissions
#print axioms orthogonal88

open Balance.Partition

example {n b m : ℕ} (P : Layout n) (hb : 0 < b) (hm : 0 < m) (hn : n = b*m)
    (f : Fin n → Fin b) (hf : ∀ a, #{i | f i = a} = m)
    (S : Finset (Fin n)) (hs : ∀ s ∈ S, ∀ i k,
      f i = f k ↔ (P.pos i s).val / m = (P.pos k s).val / m) :
    (n:ℚ)*(m-1)*(b-1)*((S.card:ℚ)*(m+1)-n)/3 ≤ P.imbalance := by
  unfold Layout.imbalance
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast repeated_blocks P f hb hm hn hf S hs

example (P : Layout 88) (hw : P.window) (f : Fin 88 → Fin 8)
    (hf : ∀ a, #{i | f i = a} = 11) (S : Finset (Fin 88))
    (hs : ∀ s ∈ S, InBlocks P f 11 s) : S.card ≤ 7 := by
  have h := repeated_blocks P f (by decide) (by decide) (by decide) hf S hs
  have t := (P.equality_int (by decide)).mpr hw
  norm_num at h t
  omega

#print axioms cut_floor
#print axioms selected_cost
#print axioms repeated_blocks
