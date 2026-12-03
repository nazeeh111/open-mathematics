import BalancedTrace

namespace UniversalInvolutionGroup.BalancedRelative

open CayleyRelators

/-- The actual left-normed group commutator with two occurrences of mark 3. -/
def W (M : Model 4 A) (x z : A) : A :=
  let G := M.groupLaws
  G.comm (G.comm (G.comm x (M.gen 3)) z) (M.gen 3)

private def commWord (u v : List (Fin 4)) : List (Fin 4) :=
  (u ++ v) ++ (u ++ v)

private def raw : List (Fin 4) :=
  commWord (commWord (commWord [1, 0] [3]) [2, 0]) [3]

private theorem value_mark (M : Model 4 A) (i : Fin 4) :
    value M [i] = M.gen i :=
  M.oneMul _

private theorem value_mark_pair (M : Model 4 A) (i j : Fin 4) :
    value M [i, j] = M.mul (M.gen i) (M.gen j) := by
  change value M ([i] ++ [j]) = _
  rw [value_append, value_mark, value_mark]

private theorem value_commWord (M : Model 4 A) (u v : List (Fin 4))
    (hu : square M.mul (value M u) = M.one)
    (hv : square M.mul (value M v) = M.one) :
    value M (commWord u v) = M.groupLaws.comm (value M u) (value M v) := by
  rw [M.groupLaws.comm_eq_square hu hv]
  simp only [commWord, value_append, square]
  rfl

private theorem value_commWord_square_one (M : Model 4 A) (u v : List (Fin 4))
    (hu : square M.mul (value M u) = M.one)
    (hv : square M.mul (value M v) = M.one) :
    square M.mul (value M (commWord u v)) = M.one := by
  simp only [commWord, value_append, square]
  exact M.pair _ _ hu hv

private theorem raw_value (M : Model 4 A)
    (hx : square M.mul (value M [1, 0]) = M.one)
    (hz : square M.mul (value M [2, 0]) = M.one) :
    value M raw = W M (value M [1, 0]) (value M [2, 0]) := by
  have hd : square M.mul (value M [3]) = M.one := by
    rw [value_mark]
    exact M.genSq 3
  have hxd := value_commWord_square_one M [1, 0] [3] hx hd
  have hxdz := value_commWord_square_one M (commWord [1, 0] [3]) [2, 0] hxd hz
  unfold raw W
  rw [value_commWord M _ _ hxdz hd, value_commWord M _ _ hxd hz,
    value_commWord M _ _ hx hd, value_mark]

private theorem red_value (M : Model 4 A) (word : List (Fin 4)) :
    value M (red word) = value M word :=
  walk_red M M.one word

private theorem balanced_of_trace (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (htz : M.groupLaws.Commutes (M.gen 0) (M.gen 2))
    (he : value M (red raw) = value (BalancedTrace.erased M) (red raw)) :
    W M (M.mul (M.gen 1) (M.gen 0)) (M.mul (M.gen 2) (M.gen 0)) =
      W M (M.gen 1) (M.gen 2) := by
  let N := BalancedTrace.erased M
  have hx : square M.mul (value M [1, 0]) = M.one := by
    rw [value_mark_pair]
    have hs := M.groupLaws.square_mul_of_commutes htx.symm
    change square M.mul (M.mul (M.gen 1) (M.gen 0)) =
      M.mul (square M.mul (M.gen 1)) (square M.mul (M.gen 0)) at hs
    rw [hs, M.genSq, M.genSq, M.mulOne]
  have hz : square M.mul (value M [2, 0]) = M.one := by
    rw [value_mark_pair]
    have hs := M.groupLaws.square_mul_of_commutes htz.symm
    change square M.mul (M.mul (M.gen 2) (M.gen 0)) =
      M.mul (square M.mul (M.gen 2)) (square M.mul (M.gen 0)) at hs
    rw [hs, M.genSq, M.genSq, M.mulOne]
  have hNx : value N [1, 0] = M.gen 1 := by
    rw [value_mark_pair]
    change M.mul (BalancedTrace.eraseMark M 1) (BalancedTrace.eraseMark M 0) = _
    simp [BalancedTrace.eraseMark, M.mulOne]
  have hNz : value N [2, 0] = M.gen 2 := by
    rw [value_mark_pair]
    change M.mul (BalancedTrace.eraseMark M 2) (BalancedTrace.eraseMark M 0) = _
    simp [BalancedTrace.eraseMark, M.mulOne]
  have hNd : N.gen 3 = M.gen 3 := by
    change BalancedTrace.eraseMark M 3 = _
    simp [BalancedTrace.eraseMark]
  have hNl : N.groupLaws = M.groupLaws := rfl
  have hNsx : square N.mul (value N [1, 0]) = N.one := by
    rw [hNx]
    exact M.genSq 1
  have hNsz : square N.mul (value N [2, 0]) = N.one := by
    rw [hNz]
    exact M.genSq 2
  rw [red_value, red_value, raw_value M hx hz, raw_value N hNsx hNsz,
    value_mark_pair, value_mark_pair, hNx, hNz] at he
  simpa only [W, hNl, hNd] using he

/-- Replacing both outer inputs by their products with mark 0 leaves
the actual balanced commutator unchanged. -/
theorem balanced (M : Model 4 A)
    (htx : M.groupLaws.Commutes (M.gen 0) (M.gen 1))
    (htz : M.groupLaws.Commutes (M.gen 0) (M.gen 2)) :
    W M (M.mul (M.gen 1) (M.gen 0)) (M.mul (M.gen 2) (M.gen 0)) =
      W M (M.gen 1) (M.gen 2) :=
  balanced_of_trace M htx htz (BalancedTrace.word_eq M htx htz)

end UniversalInvolutionGroup.BalancedRelative
