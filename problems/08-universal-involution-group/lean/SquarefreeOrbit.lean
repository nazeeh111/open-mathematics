import Std

/-!
The squarefree binary module on three letters. Bit 0 is the empty word.
The fourth mark acts trivially. All checks in this file use the Lean kernel.
-/

namespace SquarefreeOrbit

set_option maxRecDepth 8192

inductive Mark where
  | a | b | c | d
  deriving DecidableEq, BEq

open Mark

def basis : List (List Mark) :=
  [[], [b], [c], [d], [b,c], [b,d], [c,b], [c,d], [d,b], [d,c],
    [b,c,d], [b,d,c], [c,b,d], [c,d,b], [d,b,c], [d,c,b]]

/-- The nonzero entries of the operator that appends a letter. -/
def moves : Mark → List (Nat × Nat)
  | a => []
  | b => [(0,1), (2,6), (3,8), (7,13), (9,15)]
  | c => [(0,2), (1,4), (3,9), (5,11), (8,14)]
  | d => [(0,3), (1,5), (2,7), (4,10), (6,12)]

def basisMoves (s : Mark) : List (Nat × Nat) :=
  (List.range 16).filterMap fun i =>
    let word := basis[i]!
    if word.contains s then none else some (i, basis.idxOf (word ++ [s]))

theorem moves_follow_basis :
    moves b = basisMoves b ∧ moves c = basisMoves c ∧ moves d = basisMoves d := by
  decide

/-- Add the appended basis terms to the vector itself over the binary field. -/
def act (x : Nat) (s : Mark) : Nat :=
  (moves s).foldl (fun v (i, j) => if x.testBit i then v ^^^ (1 <<< j) else v) x

theorem act_a (x : Nat) : act x a = x := rfl

/-- The entries are sorted by vector. Each packed row gives the vector,
BFS distance, parent index and mark, and the three nontrivial successors. -/
private def table : Nat := 0xfaba76be9fed3fcedb5db67f5cff8bb5cbe1bcdf7d2fb31be6f1fdf9a559be5fbc7ffe5d24496ebe7fb964a659baedff6cd04415e7f5f6b1426c5f9e97dea14af78e72df1b2c86c9b96b7f2a7cafc7e575feaaf1bfa3959fc29fd2f06e537f5a6f3bd5f9497ca5709955e19fe8d24f13df78ff2e15f9855dbf3ec847c1f1f6e8fb61de6ed8db8bcaea7ab29f6b4f27ade2c96dac7e7cc7d1f5b6aafbf9deeef8da97e9e877ba5f6a0f1e3d918f6d7f1e48c5fb9275ea796398c638d7a1c5e25eb1575b571b8d86c66d6d1dfd762189f5a277b7d82de9d685e1e05db8635a078341304c8d60dc38adcb0d755cf122f76c46d571d98dd2635f54a7622766d89d523db88dab6e354876a1b41868d50bcfe1fe786352370b5346c27d455c1d3d4b05f514f035b56c06d451c8d5cfb223511f3bbf6def8d42bccced6b323505f377b61de9d409d7cdd3b5e750174b4736d29d403d0cfceb42b500747a7f1e97d0bfee835abb9b3f6faf216c5b6cefbeac148121729bf4f2bd5ca7c4efe68150b99f0fe78b0944515c2d9e3c04010130977720b05825c179dd80c06013056f5b1bc1c66c0ddd5c9c4725b01ef53170dc55c059a0b58c6d5ef3becff0b42d5bbf9afb92eabdeeb66c2dcf6b06ba5da9fdb87f5ee5e6abfeddff8b95ba3bd876f62e3768ad2edb46b87ba1bcba6f1ee1665ff8ac2b6b7db94bf2ca51adbee4ee0e6935b26fbef823af9abfc6c7d4781e5afa9b2f722ac9abe86f2bc741d5aed5bdb0206c1abb46b29086ac7ae89abac1f6b1eba16bab4701c6ae81ad9d33ab62b836ebcea5f39ad73bbf4aa7d22b5c69bda7ea69ad29a5f2a67c9eb48ea3c69df18ad21a7fb9da9e2b42e72ba0dae8ac8db9a19eae66b156e28286b87ac53b7a3a2ade2b146fe8a72bf8ac479b98a86622b0ae666e8e998ac179aaba56ae6b026926a82a49ac059f9e9aa7e6b00e76726e9daac019e9281649ea2fe467cca917a63fb6fa19ad9e8fce57e45e955a3a396f01405128e2ed64c55935a2d3b4941304d28b1e426462906a2ab989016641a8a5e4a4448125a28382e63ea0967fd63790fe8d79fa58edb2f0bda7cb62396fe8889dad81dc89771e75d60f7621dd69d6787da8b22e274de3366288a79d2589ecb9a266667e1360a82a7971f80ee3aa0124f9e1bb4ee86893b78acba4a29e373e3f106c1b48b7d8bc799a2e227f6170c44113834f695f4e139df2fd6cefba5b67bf17c38e94e15eea5f4ebb67d67ba1597ae85ea5eb5569efaceb87ad1776fec9de5ea25d9dfa8ea77a857978e75e21ea05e1a3fe7887a0d5736744d95e5cd60ddd5376797171396a9c5de4a5c0d5c535779237334724d19e485c8f5a2728790b67794d1361e23559b1a65677855556b6c9565e14d51b9b65487851536d6794e1e11d9971cc738782b7f666e9fe1e05d95d9c070978096f656b9be5e015a9a5966a978036867669a29e00544ff9a51577f3623ee4989dde8d8cf3853c6778b5060e2389ddb4d49878161876c75d7fe59761daad71778ce3676975f5edf579dda0d79abf65e7723f7e31ca4c55bfe5e95b2d5676ed97b54fb5521b975d0c9567476d797533549d59b56db9692c4b66cdd6d52581621b1edb1655c5776c596b504711dda3bd8157d9559666f6430c64c118f6d854f1d53862fb4a29ef4a597df518b1fe4665dfd452e6f915d673d08a379287574f4421569115367d3c67e64f74bf54817fa92152e95243b250e44b2d43185390d926b5383d1044549754d104310d9259d2c35190d44937470c4543152495308fde4c847e74022f890111edd042f150b3431f33648e5918ff9cf58e3c8f63fb73e70bc8f9cec7cd5889c275359f327e845f9ccfd4e5f21485533a53a73b48e98ccb4d1f49024431ad3174358c54c5d4c1d4d230431673c72378f18c4dce1c4da38531253f57ab8fdcbd3ced62623b8277d375b1a069097f4d944280a321cf1f268d499479bc8d36f54d81bdb2024be49106bec653ad54e717f91527b649d45b64589619256165d0f4f26099455e4413094256155b092b3c8250537420bca6084147b072a2881d4516418b4e206310ef2e42b32cdc3fcc8506c54150fa3224bae88983e2cb47ebe2d50ed32f20ad8bd83b1c706ac91a40eab1b1cb086d03a5c7876b21e50e831d0582414c28fc1078c604304bf2c4a9725e00fc45d1e4a17703a918499652580e84a856462a702d52b16948ad80b44482a550a30289111293844c0a14504e42144028113038040c80834a1143e28701732946108a5805c431201405301290b440c82cc048c390c360e401210d400300c8042c0850c2022008d270704010c015498181d0630053250908425001449020080220047011b0e804800ac680425012001700110b8004002428001900100050504000004000c0c08040000001

private def field (i offset width : Nat) : Nat :=
  (table >>> (54 * i + offset)) % (1 <<< width)

def vector (i : Nat) : Nat := field i 0 16
def distance (i : Nat) : Nat := field i 16 4
private def parent (i : Nat) : Nat := field i 20 8

private def parentMark (i : Nat) : Mark :=
  match field i 28 2 with
  | 0 => b
  | 1 => c
  | _ => d

def successor (i : Nat) : Mark → Nat
  | a => i
  | b => field i 30 8
  | c => field i 38 8
  | d => field i 46 8

private def checkSuccessor (i : Nat) (s : Mark) : Bool :=
  let j := successor i s
  decide (j < 256) && (vector j == act (vector i) s) &&
    decide (distance j ≤ distance i + 1)

private def checkParent (i : Nat) : Bool :=
  if i = 0 then (vector i == 1) && (distance i == 0)
  else
    let j := parent i
    decide (j < 256) && (distance i == distance j + 1) &&
      (vector i == act (vector j) (parentMark i))

private def checkRow (i : Nat) : Bool :=
  checkParent i &&
    (decide (distance i ≤ 10) && (decide (vector i < 65536) &&
      ((if i + 1 < 256 then decide (vector i < vector (i+1)) else true) &&
        (checkSuccessor i b && (checkSuccessor i c && checkSuccessor i d)))))

private def checkedBlock (i : Nat) : Bool :=
  (List.range 16).all (fun offset => checkRow (16*i + offset))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem blocks (i : Nat) (hi : i < 16) : checkedBlock i = true := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem checked {i : Nat} (hi : i < 256) : checkRow i = true := by
  have hblock := blocks (i / 16) (by omega)
  have hoff : i % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp hblock (i % 16) hoff
  have he : 16 * (i / 16) + i % 16 = i := by omega
  rwa [he] at h

private theorem root_values : vector 0 = 1 ∧ distance 0 = 0 := by decide

theorem successor_spec {i : Nat} (hi : i < 256) (s : Mark) :
    successor i s < 256 ∧ vector (successor i s) = act (vector i) s ∧
      distance (successor i s) ≤ distance i + 1 := by
  have hr := checked hi
  simp only [checkRow, Bool.and_eq_true] at hr
  cases s with
  | a => exact ⟨hi, rfl, Nat.le_succ _⟩
  | b => simpa [checkSuccessor, and_assoc] using hr.2.2.2.2.1
  | c => simpa [checkSuccessor, and_assoc] using hr.2.2.2.2.2.1
  | d => simpa [checkSuccessor, and_assoc] using hr.2.2.2.2.2.2

theorem entry_bounds {i : Nat} (hi : i < 256) :
    distance i ≤ 10 ∧ vector i < 65536 := by
  have hr := checked hi
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hr
  exact ⟨hr.2.1, hr.2.2.1⟩

private theorem value_succ_lt {i : Nat} (hi : i + 1 < 256) :
    vector i < vector (i+1) := by
  have hr := checked (show i < 256 by omega)
  simp only [checkRow, Bool.and_eq_true, if_pos hi, decide_eq_true_eq] at hr
  exact hr.2.2.2.1

theorem vector_injective {i j : Nat} (hi : i < 256) (hj : j < 256)
    (he : vector i = vector j) : i = j := by
  have ordered : ∀ j, j < 256 → ∀ i, i < j → vector i < vector j := by
    intro j
    induction j with
    | zero => intro hj i hi; omega
    | succ j ih =>
      intro hj i hi
      by_cases h : i = j
      · subst i
        exact value_succ_lt hj
      · exact Nat.lt_trans (ih (by omega) i (by omega)) (value_succ_lt hj)
  by_cases hn : i = j
  · exact hn
  · have h : i < j ∨ j < i := by omega
    rcases h with h | h
    · exact False.elim ((Nat.ne_of_lt (ordered j hj i h)) he)
    · exact False.elim ((Nat.ne_of_lt (ordered i hi j h)) he.symm)

set_option maxHeartbeats 0 in
theorem shell_counts :
    (List.range 11).map (fun d =>
      ((List.range 256).filter (fun i => distance i == d)).length) =
      [1,3,6,12,21,36,51,57,46,20,3] := by
  decide +kernel

/-- A word acts in its written order. -/
def walk (x : Nat) (word : List Mark) : Nat := word.foldl act x

private theorem walk_snoc (x : Nat) (word : List Mark) (s : Mark) :
    walk x (word ++ [s]) = act (walk x word) s := by
  simp [walk, List.foldl_append]

/-- Checked BFS parents give a word of the recorded length for every row. -/
theorem word_of_index {i : Nat} (hi : i < 256) :
    ∃ word : List Mark, word.length = distance i ∧ walk 1 word = vector i := by
  have all : ∀ d i, i < 256 → distance i = d →
      ∃ word : List Mark, word.length = distance i ∧ walk 1 word = vector i := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i hi hd
      by_cases hz : i = 0
      · subst i
        exact ⟨[], root_values.2.symm, root_values.1.symm⟩
      · have h := checked hi
        simp only [checkRow, checkParent, if_neg hz, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq] at h
        have hdepth := h.1.1.2
        obtain ⟨word, hl, hv⟩ := ih (distance (parent i)) (by omega)
          (parent i) h.1.1.1 rfl
        refine ⟨word ++ [parentMark i], ?_, ?_⟩
        · simp [hl, h.1.1.2]
        · rw [walk_snoc, hv, h.1.2]
  exact all _ i hi rfl

private theorem walk_from_index (word : List Mark) (i : Nat) (hi : i < 256) :
    ∃ j, j < 256 ∧ walk (vector i) word = vector j ∧
      distance j ≤ distance i + word.length := by
  induction word generalizing i with
  | nil => exact ⟨i, hi, rfl, Nat.le_refl _⟩
  | cons s tail ih =>
    have hs := successor_spec hi s
    obtain ⟨j, hj, hw, hd⟩ := ih (successor i s) hs.1
    refine ⟨j, hj, ?_, ?_⟩
    · change walk (act (vector i) s) tail = vector j
      rwa [← hs.2.1]
    · have hstep := hs.2.2
      simp only [List.length_cons]
      omega

/-- Every word stays in the checked rows and the recorded distance of
its endpoint is at most its length. -/
theorem index_of_word (word : List Mark) :
    ∃ i, i < 256 ∧ walk 1 word = vector i ∧ distance i ≤ word.length := by
  simpa only [root_values.1, root_values.2, Nat.zero_add] using
    (walk_from_index word 0 (by decide))

theorem orbit_exact (x : Nat) :
    (∃ word : List Mark, walk 1 word = x) ↔ ∃ i : Fin 256, vector i = x := by
  constructor
  · rintro ⟨word, rfl⟩
    obtain ⟨i, hi, he, _⟩ := index_of_word word
    exact ⟨⟨i, hi⟩, he.symm⟩
  · rintro ⟨i, hi⟩
    obtain ⟨word, _, he⟩ := word_of_index i.isLt
    exact ⟨word, he.trans hi⟩

/-- The recorded BFS level equals the least word length reaching its vector. -/
theorem distance_le_word_length {i : Nat} (hi : i < 256) {word : List Mark}
    (hword : walk 1 word = vector i) : distance i ≤ word.length := by
  obtain ⟨j, hj, he, hd⟩ := index_of_word word
  have hij := vector_injective hi hj (hword.symm.trans he)
  rwa [hij]

end SquarefreeOrbit
