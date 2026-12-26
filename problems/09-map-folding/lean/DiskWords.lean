import EndRules

/-! A linear grammar for a bounded region, and the two free
exteriors. Its nonterminals are words, with no coordinates. -/
namespace Morgan.DiskWords
open Sweep

abbrev Word := List Nat

inductive Cap : Word → Int → Prop where
  | leaf : Cap [2] 0
  | skip {w s b} (h : Cap w s) (m : b < 2) : Cap (w++[b]) (s + sign b)
  | pass {w b} (h : Cap w 0) (m : b < 2) : Cap (b::(w++[b])) 0
  | split {x y s} (a : Cap x s) (b : Cap y 0) : Cap (x++3::y) s
  | raise {x y s} (a : Cap x s) (b : Cap y (-s)) : Cap (3::(x.reverse++y)) 0
  | lower {x y s} (a : Cap x s) (b : Cap y 0) : Cap ((x++y.reverse)++[3]) s

inductive Upper : Word → Prop where
  | nil : Upper []
  | mark {w b} (u : Upper w) (h : b < 2) : Upper (w++[b])
  | after {w x s} (u : Upper w) (v : Cap x s) : Upper ((w++x)++[3])
  | before {w x s} (u : Upper w) (v : Cap x s) : Upper (w++3::x.reverse)

inductive Floor : Word → Prop where
  | nil : Floor []
  | mark {w b} (u : Floor w) (h : b < 2) : Floor (w++[b])
  | after {w x} (u : Floor w) (v : Cap x 0) : Floor ((w++x.reverse)++[3])
  | before {w x} (u : Floor w) (v : Cap x 0) : Floor (w++3::x)

def Opened (T : Word) : Prop := ∃ A B, Upper A ∧ Floor B ∧ T = 2::2::(A++3::B)

variable {w x y : Word} {t s : Int}

theorem Cap.bounds (h : Cap w s) : 0 < w.length ∧ - (w.length:Int) < s ∧ s < w.length := by
  induction h with
  | leaf => simp
  | @skip x s b h m ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,sign]
    split <;> omega
  | _ => simp only [List.length_append,List.length_reverse,List.length_cons,
      List.length_nil] <;> omega

theorem Upper.join (a : Upper x) (b : Upper y) : Upper (x++y) := by
  induction b with
  | nil => simpa using a
  | mark _ m ih => rw [← List.append_assoc]; exact .mark ih m
  | after _ h ih => rw [← List.append_assoc,← List.append_assoc]; exact .after ih h
  | before _ h ih => rw [← List.append_assoc]; exact .before ih h

theorem Floor.join (a : Floor x) (b : Floor y) : Floor (x++y) := by
  induction b with
  | nil => simpa using a
  | mark _ m ih => rw [← List.append_assoc]; exact .mark ih m
  | after _ h ih => rw [← List.append_assoc,← List.append_assoc]; exact .after ih h
  | before _ h ih => rw [← List.append_assoc]; exact .before ih h

inductive Loose : Word → Int → Prop where
  | nil : Loose [] 0
  | mark {w b s} (u : Loose w s) (h : b < 2) : Loose (w++[b]) (s + sign b)
  | after {w x s} (u : Loose w s) (v : Cap x 0) : Loose ((w++x.reverse)++[3]) s
  | before {w x s} (u : Loose w s) (v : Cap x 0) : Loose (w++3::x) s

theorem Loose.fill (a : Cap x s) (b : Loose y t) : Cap (x++y) (s+t) := by
  induction b with
  | nil => simpa using a
  | mark _ m ih =>
    rw [← List.append_assoc,← Int.add_assoc]; exact .skip ih m
  | after _ h ih => rw [← List.append_assoc,← List.append_assoc]; exact .lower ih h
  | before _ h ih => rw [← List.append_assoc]; exact .split ih h

theorem Loose.join (a : Loose x s) (b : Loose y t) : Loose (x++y) (s+t) := by
  induction b with
  | nil => simpa using a
  | mark _ m ih =>
    rw [← List.append_assoc,← Int.add_assoc]; exact .mark ih m
  | after _ h ih => rw [← List.append_assoc,← List.append_assoc]; exact .after ih h
  | before _ h ih => rw [← List.append_assoc]; exact .before ih h

theorem Loose.floor (u : Loose w s) : Floor w := by
  induction u with
  | nil => exact .nil
  | mark _ h ih => exact .mark ih h
  | after _ v ih => exact .after ih v
  | before _ v ih => exact .before ih v

end Morgan.DiskWords
