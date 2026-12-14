import MarkerSheet

/-!
All vertex covers of a graph as conditioned readouts of a single fixed
map. The marks may be in the common row or in opposite outside rows.
The label assignment depends only on the width, not on the graph.
-/
namespace ThreeRows.Marks
open MapFolding.UniversalOrder

variable {k n : Nat}

def code (v : Fin k → Bool) (p : Nat) : Fin 3 :=
  if h : p/2 < k then
    if v ⟨p/2,h⟩ then (if p%2 = 0 then 2 else 0) else 1
  else 1

def s (width : 32*k ≤ n) (r : Fin 3) (i : Fin k) : MapFolding.Cell n :=
  (r,⟨16*(2*i.val),by omega⟩)

def t (width : 32*k ≤ n) (r : Fin 3) (i : Fin k) : MapFolding.Cell n :=
  (r,⟨16*(2*i.val+1),by omega⟩)

abbrev Graph (k : Nat) := Fin k → Fin k → Prop

def Cover (E : Graph k) (v : Fin k → Bool) : Prop :=
  ∀ i j, E i j → v i = true ∨ v j = true

def Observed (E : Graph k) (w : 32*k ≤ n) (a b : Fin 3) (v : Fin k → Bool) :=
  ∃ o, MapFolding.ValidStack (pattern n) o ∧
    (∀ i, o (t w b i) (s w a i) ↔ v i = true) ∧
    ∀ i j, E i j → o (t w b i) (s w a j) ∧ o (t w b j) (s w a i)

variable (E : Graph k) (w : 32*k ≤ n) (a b : Fin 3) (v : Fin k → Bool)
include w

private theorem lanes (i : Fin k) :
    lane (walk (code v)) (s w a i).2.val = (if v i then 6 else 4) ∧
    lane (walk (code v)) (t w b i).2.val = (if v i then 2 else 4) := by
  have p : (2*i.val)/2 = i.val := by omega
  have q : (2*i.val+1)/2 = i.val := by omega
  simp only [s,t,marked,code,p,q,dif_pos i.isLt,Fin.eta,
    show 2*i.val%2 = 0 by omega,show (2*i.val+1)%2 = 1 by omega]
  cases v i <;> decide

theorem realize (h : Cover E v) : Observed E w a b v := by
  have ok := real_stack n (code v)
  have crosses (i j : Fin k) (d : v i = true ∨ v j = true) :
      reads (code v) (t w b i) (s w a j) := by
    apply above _ _ _ (t w b i).2.isLt (s w a j).2.isLt
    left
    rw [(lanes w a b v i).2,(lanes w a b v j).1]
    split <;> split <;> simp_all
  refine ⟨_,ok,?_,?_⟩
  · intro i
    refine ⟨fun p => ?_,fun d => crosses i i (.inl d)⟩
    by_cases eq : v i = true
    · exact eq
    have back : reads (code v) (s w a i) (t w b i) := by
      apply above _ _ _ (s w a i).2.isLt (t w b i).2.isLt
      right
      rw [(lanes w a b v i).1,(lanes w a b v i).2,if_neg eq,if_neg eq]
      exact ⟨rfl,.inl ⟨by decide,by simp [s,t]⟩⟩
    exact False.elim (Nat.lt_asymm p back)
  · intro i j edge
    exact ⟨crosses i j (h i j edge),crosses j i (Or.symm (h i j edge))⟩

theorem necessary (h : Observed E w a b v) : Cover E v := by
  obtain ⟨o,ok,bits,pairs⟩ := h
  have rev (i : Fin k) (zero : v i ≠ true) : o (s w a i) (t w b i) := by
    have ne : s w a i ≠ t w b i := by
      intro eq
      have e := congrArg (fun z : MapFolding.Cell n => z.2.val) eq
      simp only [s,t] at e
      omega
    exact (ok.2.2.1 _ _ ne).resolve_right (fun x => zero ((bits i).mp x))
  intro i j edge
  by_cases hi : v i = true
  · exact .inl hi
  by_cases hj : v j = true
  · exact .inr hj
  obtain ⟨p,q⟩ := pairs i j edge
  exact False.elim (ok.1 _ (ok.2.1 (rev i hi) (ok.2.1 p (ok.2.1 (rev j hj) q))))

/-- Conditioning the cross comparisons and reading the pair bits is
exactly the graph CNF. No restriction is imposed on other folds. -/
theorem cover_image : Cover E v ↔ Observed E w a b v :=
  ⟨realize E w a b v,necessary E w a b v⟩

end ThreeRows.Marks
