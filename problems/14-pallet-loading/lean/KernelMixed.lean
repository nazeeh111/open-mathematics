import KernelWalk
import KernelSort

/-! Once a vacancy-free sweep passes every old front entry, the
front at a cut is a stack of whole bands. During the sweep only the
entries reaching this cut have to be remembered as bands. -/

namespace PalletLoading.Waste.Sweep
open Fronts Relay

inductive Grouped (a b : ℕ) : Front → Relay.Bands → Prop where
  | nil : Grouped a b [] []
  | wid (x) : Grouped a b u w → Grouped a b (col x a++u) (.wid (x%b)::w)
  | tal (x) : Grouped a b u w → Grouped a b (col x b++u) (.tal (x%a)::w)

private inductive Mixed (a b X : ℕ) : Front → Prop where
  | nil : Mixed a b X []
  | low {x} : x<X → Mixed a b X u → Mixed a b X (x::u)
  | wid {x} : X≤x → Mixed a b X u → Mixed a b X (col x a++u)
  | tal {x} : X≤x → Mixed a b X u → Mixed a b X (col x b++u)

variable {a b X x L y w h k : ℕ} {u v pre post : Front}

private theorem Mixed.lo (f : ∀ i∈u, i<X) : Mixed a b X u := by
  induction u with
  | nil => exact .nil
  | cons i u ih =>
    exact .low (f _ (by simp)) (ih (fun j hj => f _ (List.mem_cons_of_mem _ hj)))

private theorem Mixed.append (p : Mixed a b X u) (q : Mixed a b X v) :
    Mixed a b X (u++v) := by
  induction p with
  | nil => exact q
  | low h _ ih => exact .low h ih
  | wid h _ ih => rw [List.append_assoc]; exact .wid h ih
  | tal h _ ih => rw [List.append_assoc]; exact .tal h ih

private theorem split_col {r : ℕ} (high : X≤y) (low : x<X)
    (e : col y r++u=pre++x::post) :
    ∃ z, pre=col y r++z ∧ u=z++x::post := by
  induction r generalizing pre with
  | zero => exact ⟨pre,rfl,e⟩
  | succ r ih =>
    rw [col,List.replicate_succ,List.cons_append] at e
    cases pre with
    | nil =>
      have eq := (List.cons.inj e).1
      omega
    | cons i pre =>
      obtain ⟨eq,tail⟩ := List.cons.inj e
      obtain ⟨z,fit,rest⟩ := ih tail
      exact ⟨z,by rw [fit,col,col,List.replicate_succ,List.cons_append,eq],rest⟩

private theorem Mixed.split (p : Mixed a b X u) (low : x<X) (eq : u=pre++x::post) :
    Mixed a b X pre ∧ Mixed a b X post := by
  induction p generalizing pre with
  | nil => simp at eq
  | low less tail ih =>
    cases pre with
    | nil =>
      have e := (List.cons.inj eq).2
      exact ⟨.nil,e ▸ tail⟩
    | cons i pre =>
      obtain ⟨rfl,h⟩ := List.cons.inj eq
      obtain ⟨p,q⟩ := ih h
      exact ⟨.low less p,q⟩
  | wid high _ ih =>
    obtain ⟨z,e,t⟩ := split_col high low eq
    obtain ⟨p,q⟩ := ih t
    rw [e]
    exact ⟨.wid high p,q⟩
  | tal high _ ih =>
    obtain ⟨z,e,t⟩ := split_col high low eq
    obtain ⟨p,q⟩ := ih t
    rw [e]
    exact ⟨.tal high p,q⟩

private theorem Mixed.remove (f : Mixed a b X (pre++(col x h++post)))
    (pos : 0<h) (lo : x<X) : Mixed a b X pre ∧ Mixed a b X post := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have first := f.split (pre:=pre) (post:=col x r++post) lo
    (by rw [col,col,List.replicate_succ,List.cons_append])
  have last := f.split (pre:=pre++col x r) (post:=post) lo (by
    rw [List.append_assoc,show col x (r+1)=col x r++[x] from (join_col x r 1).symm,
      List.append_assoc]; rfl)
  exact ⟨first.1,last.2⟩

private theorem Mixed.insert (f : Mixed a b X (pre++(col x h++post)))
    (ha : 0<a) (hb : 0<b) (lo : x<X) (shape : Kind a b w h 0) :
    Mixed a b X (pre++(col (x+w) h++post)) := by
  have pos : 0<h := by cases shape <;> assumption
  obtain ⟨p,q⟩ := f.remove pos lo
  apply p.append
  rcases lt_or_ge (x+w) X with low|high
  · exact (Mixed.lo (u:=col (x+w) h) (fun i hi => (List.mem_replicate.mp hi).2.symm ▸ low)).append q
  cases shape
  · exact .wid high q
  · exact .tal high q

private theorem Mixed.finish (f : Mixed a b X u) (high : ∀ i∈u, X≤i) :
    ∃ w, Grouped a b u w := by
  induction f with
  | nil => exact ⟨[],.nil⟩
  | low lo _ _ => exact (not_le.mpr lo (high _ (by simp))).elim
  | wid _ _ ih =>
    obtain ⟨w,h⟩ := ih (fun i hi => high _ (List.mem_append.mpr (Or.inr hi)))
    exact ⟨_,.wid _ h⟩
  | tal _ _ ih =>
    obtain ⟨w,h⟩ := ih (fun i hi => high _ (List.mem_append.mpr (Or.inr hi)))
    exact ⟨_,.tal _ h⟩

private theorem Walk.finish (p : Walk a b L X u v k) (ha : 0<a) (hb : 0<b)
    (clear : k=0) (start : Mixed a b X u) : Mixed a b X v := by
  induction p with
  | stop => exact start
  | @move L W x w h e k pre post v lo hi shape tail ih =>
    have loss : e=0 := by omega
    subst e
    exact ih (by omega) (start.insert ha hb hi shape)

theorem Walk.grouped (p : Walk a b L X u v 0) (ha : 0<a) (hb : 0<b)
    (low : ∀ i∈u, i<X) (high : ∀ i∈v, X≤i) : ∃ w, Grouped a b v w :=
  (p.finish ha hb rfl (.lo low)).finish high

variable {s : Relay.Bands}

theorem Grouped.length (g : Grouped a b u s) : u.length=Relay.height a b s := by
  induction g with
  | nil => simp [Relay.height,wides,talls]
  | wid _ _ ih =>
    simp only [List.length_append,col,List.length_replicate,Relay.height,wides,talls,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega
  | tal _ _ ih =>
    simp only [List.length_append,col,List.length_replicate,Relay.height,wides,talls,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem Grouped.arrive (g : Grouped a b u s) (ha : 0<a) (hb : 0<b)
    (cut : a*b∣x) (left : ∀ i∈u, i≤x) : Span a b u (front a b x s) 0 := by
  induction g with
  | nil => exact Span.same _
  | wid i _ ih =>
    have hi := left i (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨ha.ne',rfl⟩)))
    have h := Span.wide (dvd_refl a) (hi.trans (Nat.le_add_right x (i%b)))
      (phase_mod (dvd_trans (dvd_mul_left b a) cut) i).symm
    simpa only [front,List.flatMap_cons,Nat.mod_mod] using h.stack (ih (fun j hj => left _ (List.mem_append.mpr (Or.inr hj))))
  | tal i _ ih =>
    have hi := left i (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨hb.ne',rfl⟩)))
    have h := Span.tall (dvd_refl b) (hi.trans (Nat.le_add_right x (i%a)))
      (phase_mod (dvd_trans (dvd_mul_right a b) cut) i).symm
    simpa only [front,List.flatMap_cons,Nat.mod_mod] using h.stack (ih (fun j hj => left _ (List.mem_append.mpr (Or.inr hj))))

private theorem phase_before {m : ℕ} (div : m∣a*b) (hi : a*b≤y)
    (cut : a*b∣x) : x+y%m ≡ y-a*b [MOD m] := by
  have add : y-a*b+a*b=y := Nat.sub_add_cancel hi
  have eq : (y-a*b)%m=y%m := by
    have h := congrArg (fun i => i%m) add
    dsimp only at h
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd div,add_zero,Nat.mod_mod] at h
    exact h
  exact (phase_mod (dvd_trans div cut) y).trans eq.symm

theorem Grouped.depart (g : Grouped a b u s) (ha : 0<a) (hb : 0<b)
    (cut : a*b∣x) (right : ∀ i∈u, x+2*(a*b)≤i) :
    Span a b (front a b x s) (back (a*b) u) 0 := by
  induction g with
  | nil => exact Span.same _
  | wid i _ ih =>
    have hi := right i (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨ha.ne',rfl⟩)))
    have e := (Nat.mod_lt i hb).trans_le (Nat.le_mul_of_pos_left _ ha)
    have h := Span.wide (dvd_refl a) (show x+i%b≤i-a*b by omega)
      (phase_before (dvd_mul_left b a) (by omega) cut)
    have tail := ih (fun j hj => right _ (List.mem_append.mpr (Or.inr hj)))
    simpa only [front,List.flatMap_cons,back,List.map_append,col,List.map_replicate,Nat.mod_mod] using h.stack tail
  | tal i _ ih =>
    have hi := right i (List.mem_append.mpr (Or.inl (List.mem_replicate.mpr ⟨hb.ne',rfl⟩)))
    have e := (Nat.mod_lt i ha).trans_le (Nat.le_mul_of_pos_right _ hb)
    have h := Span.tall (dvd_refl b) (show x+i%a≤i-a*b by omega)
      (phase_before (dvd_mul_right a b) (by omega) cut)
    have tail := ih (fun j hj => right _ (List.mem_append.mpr (Or.inr hj)))
    simpa only [front,List.flatMap_cons,back,List.map_append,col,List.map_replicate,Nat.mod_mod] using h.stack tail

#print axioms Walk.grouped
#print axioms Grouped.length
#print axioms Grouped.arrive
#print axioms Grouped.depart
end PalletLoading.Waste.Sweep
