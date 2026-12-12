import Fifteen
open AJTFifteen
example : ordinary 9 nine > 0 := by rw [rankNine]; decide
example : ordinary 10 ten > 648 * 10^32 := by rw [rankTen]; decide
example : split > 0 := by rw [splitBound]; decide
