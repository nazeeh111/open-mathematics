import BandMotion
import PhaseWords

/-! A sweep is a sequence of elementary front advances in order of
their left edges. It records unit vacancies as explicit steps. -/

namespace PalletLoading.Waste.Sweep
open Fronts

inductive Kind (a b : ℕ) : ℕ → ℕ → ℕ → Prop where
  | wid : Kind a b b a 0
  | tal : Kind a b a b 0
  | hole : Kind a b 1 1 1

inductive Walk (a b : ℕ) : ℕ → ℕ → Front → Front → ℕ → Prop where
  | stop (L W : ℕ) (u : Front) : Walk a b L W u u 0
  | move {L W x w h e k : ℕ} {pre post v : Front}
      (lo : L≤x) (hi : x<W) (shape : Kind a b w h e)
      (tail : Walk a b x W (pre++(col (x+w) h++post)) v k) :
      Walk a b L W (pre++(col x h++post)) v (e+k)

variable {a b L W H x y w h k r e : ℕ} {u v t pre post : Front}

theorem Walk.lengths (p : Walk a b L W u v k) : u.length=v.length := by
  induction p with
  | stop => rfl
  | move _ _ _ _ ih => simp only [List.length_append,col,List.length_replicate] at ih ⊢; exact ih

theorem Walk.split (p : Walk a b L W u v k) (x : ℕ) (low : L≤x) (high : x≤W) :
    ∃ t e f, k=e+f ∧ Walk a b L x u t e ∧ Walk a b x W t v f := by
  induction p with
  | stop => exact ⟨_,0,0,rfl,.stop _ _ _,.stop _ _ _⟩
  | @move L W z w h e k pre post v lo hi shape tail ih =>
    rcases le_or_gt x z with later|early
    · exact ⟨_,0,e+k,by omega,.stop _ _ _,.move later hi shape tail⟩
    · obtain ⟨t,g,f,eq,start,last⟩ := ih early.le high
      exact ⟨t,e+g,f,by omega,.move lo early shape start,last⟩

theorem Walk.lower (p : Walk a b L W u v k) (le : L≤W) (endpts : ∀ i∈v, W≤i) :
    ∀ i∈u, L≤i := by
  induction p with
  | stop => exact fun i hi => le.trans (endpts i hi)
  | @move L W x w h e k pre post v lo hi shape tail ih =>
    have f := ih hi.le endpts
    intro i mem
    rcases List.mem_append.mp mem with left|middle
    · exact lo.trans (f i (List.mem_append.mpr (Or.inl left)))
    rcases List.mem_append.mp middle with center|right
    · exact (List.mem_replicate.mp center).2.symm ▸ lo
    · exact lo.trans (f i (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr right)))))

theorem Walk.upper (p : Walk a b L W u v k) (ha : 0<a) (ab : a≤b) (le : L≤W)
    (start : ∀ i∈u, i≤L+b) : ∀ i∈v, i≤W+b := by
  induction p with
  | stop => exact fun i hi => (start i hi).trans (Nat.add_le_add_right le _)
  | @move L W x w h e k pre post v lo hi shape tail ih =>
    apply ih hi.le
    have old (i) (mem : i∈pre++(col x h++post)) : i≤x+b :=
      (start i mem).trans (Nat.add_le_add_right lo _)
    intro i mem
    rcases List.mem_append.mp mem with left|middle
    · exact old i (List.mem_append.mpr (Or.inl left))
    rcases List.mem_append.mp middle with center|right
    · have eq := (List.mem_replicate.mp center).2
      cases shape <;> omega
    · exact old i (List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr right))))

theorem Kind.span (shape : Kind a b w h e) (x : ℕ) :
    Span a b (col x h) (col (x+w) h) e := by
  cases shape with
  | wid => exact Span.rect (Or.inr ⟨dvd_rfl,dvd_rfl⟩) rfl
  | tal => exact Span.rect (Or.inl ⟨dvd_rfl,dvd_rfl⟩) rfl
  | hole => simpa using Span.hole (a:=a) (b:=b) 1 (Nat.le_succ x)

def back (r : ℕ) (u : Front) := u.map (fun i => i-r)

theorem Walk.shift (p : Walk a b L W u v k) (small : r≤L) :
    Span a b (back r u) (back r v) k := by
  induction p with
  | stop => exact Span.same _
  | @move L W x w h e k pre post v lo hi shape tail ih =>
    have cut := small.trans lo
    have step := ((Span.same (back r pre)).above
      ((shape.span (x-r)).above (Span.same (back r post))))
    have s : Span a b (back r (pre++(col x h++post)))
        (back r (pre++(col (x+w) h++post))) e := by
      simpa only [back,List.map_append,col,List.map_replicate,add_zero,zero_add,
        show x+w-r=x-r+w by omega] using step
    exact s.next (ih cut)

theorem Walk.span (p : Walk a b L W u v k) : Span a b u v k := by
  simpa [back] using p.shift (Nat.zero_le _)

#print axioms Walk.split
#print axioms Walk.lower
#print axioms Walk.upper
#print axioms Walk.shift
#print axioms Walk.span
end PalletLoading.Waste.Sweep
