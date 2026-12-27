import Direct.RelayAttest
import Direct.RelayBook
import Direct.RelayCeiling
import Direct.RelayCompose
import Direct.RelayDrop
import Direct.RelayExpose
import Direct.RelayFour
import Direct.RelayLatest
import Direct.RelayMatching
import Direct.RelayOverflow
import Direct.RelayPinBound

/-! Independent consumers of the price, transcript and restart estimates. -/
open Finset Direct.Pilot Direct.Relay
open scoped Classical
noncomputable section
namespace CheckRelay

section
variable {I : Type} [DecidableEq I] {A D J S G : Finset I}
    {V P r q N : ℕ} {w : I → ℕ} {x : I → Bool} {t : Test I}

theorem alive {i j : I} {K C z : I → Bool}
    (order : j ∈ t.front K x → i ∈ t.front K x)
    (ok : ∀ k, K k = true → k ≠ j → x k = z k)
    (p : t.pivot z i) (u : t.pivot z j) :
    t.earns C K x {i,j} :=
  first_touched order ok p u

theorem forced_set (h : 1 ≤ N) (small : S.card ≤ r)
    (a : (2^((r+1)*q))^N < V)
    (b : V ≤ 2^q * ∏ j ∈ S, w j) :
    let Y := upper w S (2^q)
    Y.Nonempty ∧ V ≤ 2^((r+1)*q) * (∏ j ∈ Y, w j) ∧
       substantial N V (∏ j ∈ Y, w j) :=
  passes h small a b

theorem length_limit (pos : ∀ i, 0 < w i) (h : S.card ≤ r)
    (price : V ≤ 2^q * ∏ j ∈ S, w j) (cap : (∏ j ∈ D, w j) ≤ V)
    (hit : upper w S (2^q) ⊆ D) :
    (upper w D (2^q)).card ≤ r :=
  enough pos h price cap hit

theorem scripts (C y : I → Bool) (same : ∀ i, w i ≤ 2^q → x i = y i)
    (fresh : ((transcript t x).filter fun i => decide (2^q < w i)).Nodup)
    (pos : ∀ i, 0 < w i) (few : S.card ≤ r)
    (large : V ≤ 2^q * ∏ i ∈ S, w i) (cap : (∏ i ∈ t.seen x, w i) ≤ V)
    (used : upper w S (2^q) ⊆ t.seen x) :
    ∃ a : List Bool, a.length = r ∧
      play (fun i => decide (2^q < w i)) C t y a =
        (transcript t x,t.run x,t.toll C x) :=
  hit_script C y same fresh pos few large cap used

theorem coefficient {f : (I → Bool) → ℤ}
    (s : depends f S) (h : ∃ y, face S.toList f y ≠ 0) :
    Response (face J.toList f) J S :=
  full_response s h

theorem locate {f : (I → Bool) → ℤ} {X : Finset (I → Bool)}
    (s : depends f S) (h : ∃ y, face S.toList f y ≠ 0)
    (n : 1 ≤ N) (early : (2^((r+1)*q))^N < V)
    (bill : V ≤ 2^((r+1)*q) * (∏ i ∈ J, w i))
    (words : ∀ K ⊆ S, substantial N V (∏ i ∈ K, w i) → covers X (S \ K)) :
    (∃ z ∈ X, face J.toList f z ≠ 0 ∧
      ∀ y ∈ X, face J.toList f y = face J.toList f z) ↔ J = S :=
  exact_support s h n early bill words

theorem constant_words (few : S.card ≤ r)
    (low : ∀ T ⊆ S, T.card ≤ r-2 → ¬ substantial N V (∏ i ∈ T, w i))
    (sub : J ⊆ S) (high : substantial N V (∏ i ∈ J, w i)) :
    (S \ J).card ≤ 1 :=
  exterior_small few low sub high

theorem giants (few : S.card ≤ 3) (early : 2^(8*q) < V)
    (large : V ≤ 2^q * ∏ j ∈ S, w j) (thin : (upper w S (2^q)).card ≤ 1) :
    ∃ i ∈ S, V ≤ 2^(3*q)*w i :=
  has_giant few early large thin

theorem after_reset (pos : ∀ j, 0 < w j) (early : 2^(8*q) < V)
    (cap : (∏ j ∈ S, w j) ≤ V) (huge : ∀ j ∈ G, V ≤ 2^(3*q)*w j)
    (hit : V ≤ 2^q * ∏ j ∈ S, w j → ∃ j ∈ S, j ∈ G)
    (sub : D ⊆ S \ G) : 2^q * (∏ j ∈ D, w j) < V :=
  deleted pos early cap huge hit sub

theorem fail_early {y K C : I → Bool} {j : I}
    (cost : ∀ z, 2^(t.toll C z)*(∏ i ∈ t.seen z, w i) ≤ 2*V)
    (pos : ∀ i, 1 ≤ w i) (big : V ≤ 2^(3*q)*w j)
    (spent : 3*q+2 ≤ t.paid C K x)
    (prefix_eq : ∀ i ∈ t.front K x, x i = y i) (pay : t.pivot y j) : False :=
  overflow cost pos big spent prefix_eq pay

theorem against (C : I → Bool) (free : ∀ i ∈ G, C i = true)
    (h : contrary G t x) : ((t.seen x) ∩ G).card ≤ t.toll C x :=
  opposite_count free h

theorem matching {M E : Finset (Finset I)} (sub : M ⊆ E)
    (two : ∀ e ∈ E, e.card = 2)
    (sep : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b)
    (maximal : ∀ a ∈ E, ∃ b ∈ M, ∃ i ∈ b, i ∈ a)
    (hit : ∀ e ∈ E, ∃ i ∈ e, i ∈ D) :
    (∀ a ∈ E, ∃ i ∈ a, i ∈ M.biUnion id) ∧
      (M.biUnion id).card ≤ 2*D.card :=
  endpoints sub two sep maximal hit

theorem through_last {g : I → I} (pos : ∀ k, 1 ≤ w k)
    (heavy : ∀ k ∈ A, V ≤ 2^(3*q)*w (g k))
    (out : ∀ k ∈ A, g k ∉ A)
    (cap : ∀ z, (∏ i ∈ t.seen z, w i) ≤ V)
    (pivot : ∀ k ∈ A, ∃ y z, t.run x ≠ t.run y ∧ (∀ j, j ≠ k → x j = y j) ∧
      (∀ j, j ≠ g k → y j = z j) ∧ t.run y ≠ t.run z) :
    (∏ k ∈ A, w k) ≤ 2^(3*q) :=
  single_run pos heavy out cap pivot

theorem two_runs (pos : ∀ i, 1 ≤ w i)
    (a : (∏ i ∈ A, w i) ≤ 2^(3*q)) (b : (∏ i ∈ D, w i) ≤ 2^(3*q)) :
    (∏ i ∈ A ∪ D, w i) ≤ 2^(6*q) :=
  both_arms pos a b

theorem distinct (old : J ⊆ D) (new_bits : S ⊆ D)
    (sep : Disjoint J S) (before : r ≤ J.card) (done : q-r ≤ S.card) :
    q ≤ D.card :=
  retained_horizon old new_bits sep before done
end

section
variable {I : Type} {V H P d t L extra : ℕ} {S : Finset I} {K v B : I → ℕ}

theorem pilot (bound : t ≤ 4*d) (price : 2^d*P ≤ 2*V) :
    2^t * P^4 ≤ (2*V)^4 :=
  four_power bound price

theorem after (parent : V^9 ≤ H)
    (products : P = ∏ i ∈ S, v i) (pos : 0 < P)
    (fees : ∀ i ∈ S, 2^(K i+6*L) ≤ B i^L)
    (vol : ∀ i ∈ S, B i ≤ 4*v i^9)
    (limit : P ≤ V) (choice : 2*P ≤ V ∨ 2 ≤ S.card)
    (loss : 2^t * P^L ≤ (2*V)^L) (first : extra ≤ L) :
    2^((∑ i ∈ S, K i)+t+extra+6*L) ≤ H^L :=
  compose parent products pos fees vol limit choice loss first

theorem reset (old : t+H ≤ d) (kept : L ≤ H) (left : P = d-L) :
    L+P = d ∧ t ≤ P :=
  restart_bound old kept left

theorem extra_pay (cap : (∏ i ∈ S, v i) ≤ 2^(6*d))
    (fee : ∀ i ∈ S, 2^(K i) ≤ (v i)^H) :
    (∑ i ∈ S, K i) ≤ 6*H*d :=
  extras cap fee

theorem total (fee : 2^(t+6*L) ≤ H^L)
    (vol : H ≤ 4*V^9) (cap : V ≤ 2^d) : t ≤ 9*L*d :=
  Direct.Relay.root fee vol cap
end
end CheckRelay

#print axioms CheckRelay.alive
#print axioms CheckRelay.scripts
#print axioms CheckRelay.coefficient
#print axioms CheckRelay.locate
#print axioms CheckRelay.after_reset
#print axioms CheckRelay.through_last
#print axioms CheckRelay.matching
#print axioms CheckRelay.pilot
#print axioms CheckRelay.after
#print axioms CheckRelay.total
