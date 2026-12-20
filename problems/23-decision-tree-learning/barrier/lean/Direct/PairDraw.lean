import Direct.Paired
import Direct.Dialogue

/-! Joint success of the two independent families. All sampling is
before the adaptive strategy and its random bits. -/

open Finset Direct.Coding Direct.Parity
open scoped BigOperators Classical
noncomputable section
namespace Direct.Constraints

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 1200000

structure Plan where
  N : ℕ
  g : ℕ
  h : ℕ
  len : ℕ
  u : ℕ
  T : ℕ
  J : ℕ
  t : ℕ
  l : ℕ
  a : ℕ
  z : ℕ
  p : ℕ
  D : ℕ
  b : ℕ
  W : ℕ
  n : ℕ

namespace Plan

variable (s : Plan)

abbrev H := 8*s.h
abbrev G := 2*s.g+2*s.g
abbrev k := s.G*s.len
abbrev R := Key s.g s.len s.h
abbrev Ω := Primary s.N s.g s.h s.len
abbrev ParityDraw := Family s.N s.J s.h s.g
abbrev Sample := s.Ω × s.ParityDraw
abbrev TestSize := s.G*(s.len*s.H)
abbrev names (c : ℕ) := (s.G*2^(s.len*s.H)+1)^s.z * (c+1)^s.z

structure Bounds (c : ℕ) : Prop where
  size : 5 ≤ s.N
  blocks : 4 ≤ s.g
  rate : 8 ≤ s.h
  rank : s.J ≤ s.h
  supply : 8*s.N ≤ s.h*s.g
  locality : 0 < s.l
  heavy : s.N ≤ s.g*(s.u*s.len)
  sampler : Count.Samples s.N (2*s.g) s.H s.len s.H 256 (32*s.N) s.u s.T s.J
      (2^s.T) (s.len/2)
  paths : Count.Paths s.N s.H s.len 256 (32*s.N) s.u s.T s.J (2^s.T) (s.N/128) s.N
      s.t (s.H^2) s.l
  room : amount s.J s.h s.l s.t s.a s.T + rounds s.J ≤ s.z
  fits : 2^(4*s.T) ≤ s.z
  capacity : s.TestSize ≤ s.p*s.D
  rare : 2*s.names c ≤ 2^s.b
  space : s.TestSize*s.b + s.TestSize*s.TestSize + 1 ≤ s.n
  width : s.z*(s.len*s.H)*(s.b+s.D) ≤ s.W
  precision : 4*2^s.W < s.n
  trees : 2*(2^s.k*(2^s.b*(1+s.W))^s.p) ≤ s.n

variable {s} {m c : ℕ} (E : Hom m s.N)

def first (d : s.Ω) := Count.Good 256 (32*s.N) s.u s.T s.J (2^s.T) d
def valid (d : s.Sample) := first (s := s) d.1 ∧ ¬failure E d.2

theorem primary_count (b : s.Bounds c) :
    12 * (univ.filter fun d : s.Ω => ¬first (s := s) d).card ≤ Fintype.card s.Ω := by
  have n := b.size
  have h := b.rate
  letI : NeZero s.N := ⟨by omega⟩
  letI : NeZero (8*s.h) := ⟨by omega⟩
  apply Count.good_probability (p := s.len/2) b.sampler.pos b.sampler.colors
  · simpa only [Fintype.card_fin] using b.sampler.half
  · simpa only [Fintype.card_fin] using b.sampler.size
  · simpa only [Fintype.card_fin] using b.sampler.freq
  · simpa only [Fintype.card_fin] using b.sampler.color
  simpa only [Fintype.card_fin] using b.sampler.table

theorem join_counts {X Y : Type} [Fintype X] [Fintype Y]
    (f : Finset X) (g : Finset Y) (S : Finset (X × Y))
    (a : 12*f.card ≤ Fintype.card X) (b : 24*g.card ≤ Fintype.card Y)
    (sub : ∀ z ∈ S, z.1 ∈ f ∨ z.2 ∈ g) :
    8*S.card ≤ Fintype.card (X × Y) := by
  have cover : S ⊆ f ×ˢ univ ∪ univ ×ˢ g := by
    intro z hz
    rcases sub z hz with left | right
    · exact mem_union_left _ (mem_product.mpr ⟨left,mem_univ _⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,right⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_product,card_product,card_univ,card_univ] at bound
  rw [Fintype.card_prod]
  linarith only [bound,Nat.mul_le_mul_right (Fintype.card Y) a,
    Nat.mul_le_mul_left (Fintype.card X) b]

theorem bad (b : s.Bounds c) (code : Shape E s.l) :
    8*(univ.filter fun d : s.Sample => ¬valid (s := s) E d).card ≤ Fintype.card s.Sample := by
  have n := b.size
  letI : NeZero s.N := ⟨by omega⟩
  have cap : 24 ≤ 2^s.N := (by decide : 24 ≤ 2^5).trans (Numeric.absorb n)
  have pay : 24*(univ.filter fun p : s.ParityDraw => failure E p).card ≤ Fintype.card s.ParityDraw :=
    (Nat.mul_le_mul_right _ cap).trans
      (uniform_rank code.distance code.room b.supply b.rate b.blocks b.rank)
  refine join_counts _ _ _ (primary_count b) pay ?_
  intro d hd
  by_cases ok : first (s := s) d.1
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _,by
      by_contra neg
      exact (mem_filter.mp hd).2 ⟨ok,neg⟩⟩)
  exact Or.inl (mem_filter.mpr ⟨mem_univ _,ok⟩)

theorem primary_links (b : s.Bounds c) (d : s.Ω) (hd : first (s := s) d) :
    (Count.sampled E d).Links s.N (s.N/128) s.t s.J := by
  have n := b.size
  letI : NeZero s.N := ⟨by omega⟩
  apply Count.links E d hd b.sampler.colors
  simpa only [Fintype.card_fin] using b.paths

end Plan
end Direct.Constraints
