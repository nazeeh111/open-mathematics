import RAMSlice

/-!
# Initial check, prefix update and last two cuts

The prefix pass needs a sign and one biased sum. The outer loop in
the final pass fixes the first cut in register i. Its scan over k
checks every choice for the other cut.
-/
namespace Morgan.Chart.RAM.Passes
open Expr Packed
local infixl:35 " ⋏ " => Expr.andB
local infixl:30 " ⋎ " => Expr.orB

def localOK : B true :=
  ltN 0 Input.n ⋏ eqN (.reg .size) (3*Input.n-2) ⋏
    notB (.any (Input.n-1) (notB (eqN (Input.localBit (.reg .k)) 1)))

theorem local_eq (s : Frame) : localOK.run s = localTest s.w := by
  have h : (Input.n-1 : N false).run s ≤ span s.w + 1 := by
    simp only [run_sub,Input.width,run1,span]
    omega
  have e := (Work.check_value s.w).symm
  rw [e,Work.checkLocal,Work.loop_value]
  simp only [localOK,run_andB,run_ltN,run_eqN,run_notB,run_any _ _ s h,
    Input.parity,run_reg,run_add,run_sub,run_mul,Input.width,run0,run1,run2,run3]
  rfl

def lastWord : Addr false := ⟨.reg .i + 1,Input.m-1,false⟩

def second : B false :=
  eqN (lastWord.letter (.reg .k)) 3 ⋏
    (lastWord.take (.reg .k)).side false ⋏
    (lastWord.drop (.reg .k+1)).side true

def first : B true :=
  eqN (Input.token (.reg .i)) 3 ⋏ eqN (Input.right (.reg .i)) 1 ⋏
    .any (Input.m-1) second

theorem first_eq (s : Frame) :
    first.run s = Flat.first s.w (span s.w) s.cells s.i := by
  have h : (Input.m-1 : N false).run s ≤ span s.w+1 := by
    simp only [run_sub,Input.perimeter,run1,span]
    omega
  simp only [first,run_andB,run_eqN,Input.mark,Input.direction,run_any _ _ s h,
    second,Addr.side_eq,Addr.letter_eq,Addr.take_eq,Addr.drop_eq,run_add,run1,run3]
  rfl

def atPos : N false := Input.letter (.reg .i)
def advance : B false := .mux (ltN atPos 2) .pos (notB .pos)
def update : N false :=
  let plus : B false := .mux .pos (eqN atPos 0) (notB (eqN atPos 0))
  let v : N false := .reg .value
  .mux (ltN atPos 2) (.mux plus (v+1) (v-1)) v

theorem sign (s : Frame) :
    advance.run s = DiskWords.step s.pos (letters s.w s.i) := by
  simp only [advance,atPos,run_mux,run_ltN,Input.tape,run2,run_pos,run_notB,
    decide_eq_true_eq,DiskWords.step]
  rfl

/-- Below length L the biased sum is strictly between 0 and 2L, so
    both unit changes are legitimate. -/
private theorem bump {L : Nat} (a : State) (k : Nat)
    (lo : -(L:Int)<a.sum) (hi : a.sum<L) :
    let v := (Flat.encode L a).val
    (if k<2 then
      if (if a.pos then k == 0 else !(k == 0)) then v+1 else v-1
     else v) = (Flat.encode L (a.advance k)).val := by
  have e : (Flat.encode L a).val = ((L:Int)+a.sum).toNat :=
    Nat.mod_eq_of_lt (by omega)
  have u : -1≤DiskWords.unit a.pos k ∧ DiskWords.unit a.pos k≤1 := by
    unfold DiskWords.unit Sweep.sign
    (repeat' split) <;> omega
  have t : (Flat.encode L (a.advance k)).val =
      ((L:Int)+(a.sum+DiskWords.unit a.pos k)).toNat :=
    Nat.mod_eq_of_lt (by simp only [State.advance];omega)
  dsimp only
  rw [t,e]
  by_cases h : k < 2
  · rw [if_pos h]
    rcases a with ⟨p,z⟩
    cases p <;> rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
      simp [DiskWords.unit,Sweep.sign] at * <;> omega
  simp [h,DiskWords.unit]

theorem sum (s : Frame) (a : State)
    (p : s.pos=a.pos) (v : s.value=Flat.encode (span s.w) a)
    (lo : -(span s.w:Int)<a.sum) (hi : a.sum<span s.w) :
    update.run s = (Flat.encode (span s.w) (a.advance (letters s.w s.i))).val := by
  simp only [update,atPos,run_mux,run_ltN,Input.tape,run_pos,run_notB,run_eqN,run_reg,
    Reg.get,decide_eq_true_eq,run_add,run_sub,run0,run1,run2,p,v]
  exact bump a _ lo hi

end Morgan.Chart.RAM.Passes
