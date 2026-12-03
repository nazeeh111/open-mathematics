import StripPruning

namespace StripThirteen
set_option exponentiation.threshold 7000
open StripPruning

def digit (u y : Int) := (u+1).toNat*3+(y+1).toNat
def du (a : Nat) : Int := (a/3 : Nat)- (1:Int)
def dy (a : Nat) : Int := (a%3 : Nat)- (1:Int)
def pack (a b c d : Nat) := a+9*b+81*c+729*d

def label3 (g : Nat → Nat → Nat) (w : Nat) : Nat :=
  169*g (w%9) (w/9%9)+13*g (w/9%9) (w/81%9)+g (w/81%9) (w/729%9)

def L (c σ : Int) (a b : Nat) := ((du a-σ*dy a+c*du b)%13).toNat
def T (c σ root : Int) (a b : Nat) := ((-root*(σ*du b+dy b+c*dy a))%13).toNat

def eLabel (c σ : Int) := label3 (L c σ)
def fLabel (c σ root : Int) := label3 (T c σ root)

def proofTable (e f : Nat → Nat) : Nat → List Round → Bool
  | active, [] => active==2^3280
  | active, st::rest => checked e f active st && proofTable e f st.after rest

theorem strip_only_zero (e f : Nat → Nat) (rounds : List Round)
    (valid : proofTable e f (2^6561-1) rounds=true) (w : Int → Nat) (r v lo hi : Int)
    (hr : 0<r) (bound : ∀ t, w t<6561) (pad : ∀ t, t<lo ∨ hi<t → w t=3280)
    (over : ∀ t, head (w t)=tail (w (t+r))) (eq : ∀ t, e (w t)=f (w (t+v))) :
    ∀ t, w t=3280 := by
  have follow (rs : List Round) (a : Nat) (ch : proofTable e f a rs=true)
      (occ : ∀ t, a.testBit (w t)=true) : ∀ t, w t=3280 := by
    induction rs generalizing a with
    | nil =>
      have ha : a=2^3280 := eq_of_beq ch
      intro t; have ht:=occ t
      rw [ha,Nat.testBit_two_pow] at ht
      exact (of_decide_eq_true ht).symm
    | cons st rs ih =>
      obtain ⟨checked,rest⟩:=Bool.and_eq_true_iff.mp ch
      exact ih _ rest (preserves _ _ _ _ checked w r v lo hi hr bound pad over eq occ)
  exact follow _ _ valid (fun t => by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true (bound t))

private theorem unpacks (a b c d : Nat) (ha : a<9) (hb : b<9) (hc : c<9) (hd : d<9) :
    pack a b c d%9=a ∧ pack a b c d/9%9=b ∧ pack a b c d/81%9=c ∧
    pack a b c d/729%9=d ∧ pack a b c d<6561 ∧ head (pack a b c d)=b+9*c+81*d ∧
    tail (pack a b c d)=a+9*b+81*c := by
  unfold pack head tail
  omega

def ternary (x : Int → Int) := ∀ t, -1≤x t ∧ x t≤1

private theorem decode_digit (u y : Int) (hu : -1≤u ∧ u≤1) (hy : -1≤y ∧ y≤1) :
    du (digit u y)=u ∧ dy (digit u y)=y ∧ digit u y<9 := by
  unfold du dy digit
  omega

theorem recurrence_excluded (c σ root : Int) (rounds : List Round)
    (valid : proofTable (eLabel c σ) (fLabel c σ root) (2^6561-1) rounds=true)
    (U Y : Int → Int) (hu : ternary U) (hy : ternary Y) (lo hi r v : Int) (hr : 0<r)
    (pad : ∀ t, t<lo ∨ hi<t → U t=0 ∧ Y t=0)
    (recurrence : ∀ t, (U t-σ*Y t+c*U (t+r))%13 =
      (-root*(σ*U (t+v+r)+Y (t+v+r)+c*Y (t+v)))%13) : ∀ t, U t=0 ∧ Y t=0 := by
  let a:=fun t => digit (U t) (Y t)
  let w:=fun t => pack (a t) (a (t+r)) (a (t+2*r)) (a (t+3*r))
  have dec (t : Int) := decode_digit _ _ (hu t) (hy t)
  have parts (t : Int) := unpacks _ _ _ _ (dec t).2.2 (dec (t+r)).2.2 (dec (t+2*r)).2.2 (dec (t+3*r)).2.2
  have bound (t : Int) : w t<6561 := (parts t).2.2.2.2.1
  have zeroDigit (t : Int) (o : t<lo ∨ hi<t) : a t=4 := by
    obtain ⟨h,g⟩:=pad t o
    simp [a,digit,h,g]
  have padded (t : Int) (o : t<lo-3*r ∨ hi<t) : w t=3280 := by
    unfold w
    rw [zeroDigit t (by omega),zeroDigit _ (by omega),zeroDigit _ (by omega),zeroDigit _ (by omega)]
    decide
  have overlap (t : Int) : head (w t)=tail (w (t+r)) := by
    change head (pack _ _ _ _) = tail (pack _ _ _ _)
    rw [(parts t).2.2.2.2.2.1,(parts (t+r)).2.2.2.2.2.2]
    rw [show t+r+r=t+2*r by omega,show t+r+2*r=t+3*r by omega]
  have keys (g : Nat → Nat → Nat) (t : Int) : label3 g (w t) =
      169*g (a t) (a (t+r))+13*g (a (t+r)) (a (t+2*r))+g (a (t+2*r)) (a (t+3*r)) := by
    unfold label3 w; rw [(parts t).1,(parts t).2.1,(parts t).2.2.1,(parts t).2.2.2.1]
  have one (t : Int) : L c σ (a t) (a (t+r))=T c σ root (a (t+v)) (a (t+v+r)) := by
    unfold L T a
    rw [(dec t).1,(dec t).2.1,(dec (t+r)).1,(dec (t+v+r)).1,(dec (t+v+r)).2.1,(dec (t+v)).2.1,recurrence]
  have matchLabel (t : Int) : eLabel c σ (w t)=fLabel c σ root (w (t+v)) := by
    unfold eLabel fLabel; rw [keys,keys,one t]
    have second:=one (t+r)
    have third:=one (t+2*r)
    rw [show t+r+r=t+2*r by omega,show t+r+v=t+v+r by omega,show t+v+r+r=t+v+2*r by omega] at second
    rw [show t+2*r+r=t+3*r by omega,show t+2*r+v=t+v+2*r by omega,show t+v+2*r+r=t+v+3*r by omega] at third
    rw [second,third]
  have emp:=strip_only_zero _ _ _ valid w r v _ _ hr bound padded overlap matchLabel
  intro t
  have h:digit (U t) (Y t)=4 := by
    have v₁: w t%9=a t := (parts t).1
    rw [emp] at v₁; exact v₁.symm
  have u:=(dec t).1; have y:=(dec t).2.1
  rw [h] at u y
  exact ⟨u.symm,y.symm⟩

#print axioms recurrence_excluded
end StripThirteen
