import Pieces

namespace Seven
open Tint
set_option maxHeartbeats 1600000

/-! An ordered comparison of two different side codes.

An entry records whether all contacts can be excluded and whether the
right code preserves the parity of the left whenever that parity is
unambiguous. Concatenation takes the disjunction of exclusions and
the conjunction of the second tests. -/

def Preserves (a b : Tint) : Prop := a = star ∨ a = b

theorem preserve_join {a b s t} (h : Preserves a b) (k : Preserves s t) :
    Preserves (join a s) (join b t) := by
  rcases h with rfl|rfl
  · exact Or.inl (by cases s <;> rfl)
  rcases k with rfl|rfl
  · exact Or.inl (by cases a <;> rfl)
  · exact Or.inr rfl

def PureSeed (p : Palette) : Prop :=
    p.nh &&& p.ad = 0 ∧ p.n &&& p.adh = 0

theorem same_tint {p} (hp : Palette.ok p) (hs : PureSeed p)
    {y} (hy : y < P) (h : (p.n ||| p.ad).testBit y = true) :
    p.side y = p.base y ∧ p.base y ≠ star := by
  unfold Palette.base Palette.side
  rw [ite_eq_left hy, ite_eq_left hy]
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  by_cases hn : p.n.testBit y = true
  · have hn' : p.nh.testBit y = true := by
      rw [hp.1,halo,Nat.testBit_or,hn]; rfl
    have ha' : ¬ p.adh.testBit y = true := disjoint hs.2 hn
    simp [hn,hn',ha']
  · have ha := h.resolve_left hn
    have hn' : ¬ p.nh.testBit y = true := fun t => disjoint hs.1 t ha
    simp [hn,hn',ha]

def follows (p : Palette) (f g : Factor) : Bool :=
  let t := f.zone &&& g.body
  Nat.beq (t &&& (f.body ||| (p.n ||| p.ad))) t

theorem follows_ok {p f g} (hp : Palette.ok p) (hs : PureSeed p)
    (hf : Factor.ok p f = true) (hg : Factor.ok p g = true)
    (h : follows p f g = true) {x y}
    (hx : x ∈ f.words) (hy : y ∈ g.words) (near : Close x y) :
    Preserves (shade p.side x) (shade p.side y) := by
  obtain ⟨u,rfl,hu,mu⟩ := Factor.contains hf hx
  obtain ⟨v,rfl,hv,mv⟩ := Factor.contains hg hy
  rw [shade_single,shade_single]
  by_cases eq : v=u
  · exact Or.inr (by rw [eq])
  have hit := contact hu hv mu near.1
  simp only [Factor.ok,Bool.and_eq_true,Nat.beq_eq] at hf
  have miss := disjoint (i:=v) hf.1.1.2
  have nb : ¬ f.body.testBit v = true :=
    fun hb => miss hb (reached hu hv mu near.1 eq)
  simp only [follows,Nat.beq_eq,hf.1.1.1] at h
  have bits := congrArg (fun i : Nat => i.testBit v) h
  have seed : (p.n ||| p.ad).testBit v = true := by
    simpa [Nat.testBit_and,Nat.testBit_or,hit,mv,nb] using bits
  obtain ⟨he,hn⟩ := same_tint hp hs hv seed
  have k := Palette.compatible hp u v near.1
  rw [he]
  exact k.imp_right (fun t => t.resolve_left hn)

structure Link where
  apart : Bool
  keep : Bool

def Link.combine (u v : Link) : Link :=
  ⟨u.apart || v.apart, u.keep && v.keep⟩

def Link.test (z : Link) : Bool := z.apart || z.keep

def Linked (c : Paint) (d : Nat) (F G : Book) (z : Link) :=
  Valid d F ∧ Valid d G ∧ (z.apart = true → Cross F G) ∧
    (z.keep = true → ∀ x ∈ F, ∀ y ∈ G, Close x y →
      Preserves (shade c x) (shade c y))

theorem linked_product {c d e f g u v s t}
    (a : Linked c d f g s) (b : Linked c e u v t) :
    Linked c (d+e) (times f u) (times g v) (s.combine t) := by
  refine ⟨times_valid a.1 b.1, times_valid a.2.1 b.2.1, ?_, ?_⟩
  · intro h
    simp only [Link.combine,Bool.or_eq_true] at h
    exact times_cross a.1 a.2.1 (h.imp a.2.2.1 b.2.2.1)
  · intro h x hx y hy he
    obtain ⟨r,hr,w,hw,rfl⟩ := mem_times.mp hx
    obtain ⟨l,hl,z,hz,rfl⟩ := mem_times.mp hy
    have ne := (close_append ((a.1.1 _ hr).trans (a.2.1.1 _ hl).symm)).mp he
    simp only [Link.combine,Bool.and_eq_true] at h
    rw [shade_append,shade_append]
    exact preserve_join (a.2.2.2 h.1 _ hr _ hl ne.1) (b.2.2.2 h.2 _ hw _ hz ne.2)

def link (p : Palette) (f g : Factor) : Link := ⟨f.sep g, follows p f g⟩

theorem linked_factors {p f g} (hp : Palette.ok p) (hs : PureSeed p)
    (hf : Factor.ok p f = true) (hg : Factor.ok p g = true) :
    Linked p.side 1 f.words g.words (link p f g) :=
  ⟨Factor.valid hf,Factor.valid hg,Factor.cross hf hg,
   fun h _ hx _ hy => follows_ok hp hs hf hg h hx hy⟩

theorem direction {c n m d F G} {z : Nat → Nat → Link}
    (h : ∀ i<n, ∀ j<m, Linked c d (F i) (G j) (z i j))
    (test : ∀ i<n, (List.range' 0 m).all (fun j => (z i j).test) = true) :
    Cross (out c (many n F)) (inn c (many m G)) := by
  intro x hx y hy he
  obtain ⟨hx,tx⟩ := List.mem_filter.mp hx
  obtain ⟨hy,ty⟩ := List.mem_filter.mp hy
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,hj,hy⟩ := List.mem_flatMap.mp hy
  have im := List.mem_range.mp hi
  have jm := List.mem_range.mp hj
  have k := h i im j jm
  have same := from_zero (holds_of_all (test i im)) j jm
  simp only [Link.test,Bool.or_eq_true] at same
  rcases same with no|yes
  · exact k.2.2.1 no _ hx _ hy he
  · have t : shade c x = o := of_decide_eq_true tx
    have r := k.2.2.2 yes _ hx _ hy he
    rw [t] at r
    exact of_decide_eq_true ty (r.resolve_left (by decide)).symm

end Seven
