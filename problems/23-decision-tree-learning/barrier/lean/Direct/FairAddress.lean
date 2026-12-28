import Direct.FairRead
import Direct.FairStages

/-!
An address for one recursive cell. Each word consists of its output bit,
one of eight edge names and the suffixes of exactly four inner words.
Knowing a proposed word saves the fifth recursive search.
-/
open UniformBarrier Direct.UniformCost Direct.UniformCost.Gate
noncomputable section
namespace Direct.Read
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8000

def pins (d : D) : Fin 3 → A :=
  match d.val with
  | 0 | 1 => ![1,2,3]
  | 2 | 3 => ![0,1,3]
  | 4 | 5 => ![0,1,2]
  | _ => ![0,2,3]

def useAt (d : D) : Fin 4 → Index :=
  Fin.cons (α := fun _ => Index) (.inr d) (fun j => .inl (pins d j))

private theorem agrees : ∀ a b c d u v w z : Bool,
    index ![a,b,c,d] = index ![u,v,w,z] ↔
    ∀ j : Fin 3,
      (![a,b,c,d] : Input A) (pins (index ![a,b,c,d]) j) =
      (![u,v,w,z] : Input A) (pins (index ![a,b,c,d]) j) := by
  decide +kernel

theorem address (x y : Input A) :
    index x = index y ↔ ∀ j, x (pins (index x) j) = y (pins (index x) j) := by
  have h := agrees (x 0) (x 1) (x 2) (x 3) (y 0) (y 1) (y 2) (y 3)
  rw [vector4,vector4] at h
  exact h

variable {Z I : Type} {w d : ℕ}
abbrev Rest (Z : Type) := D × (Fin 4 → Z)
def place (x : Index → Bool × Z) : D := index fun i => (x (.inl i)).1
def record (x : Index → Bool × Z) : Bool × Rest Z :=
  ((x (.inr (place x))).1, place x, fun j => (x (useAt (place x) j)).2)

theorem record_eq (x y : Index → Bool × Z) :
    record x = record y ↔ ∀ j, x (useAt (place x) j) = y (useAt (place x) j) := by
  have eq : place x = place y ↔ ∀ j,
      (x (.inl (pins (place x) j))).1 = (y (.inl (pins (place x) j))).1 :=
    address _ _
  constructor
  · intro h j
    obtain ⟨e,p,t⟩ := (show (x (.inr (place x))).1 = (y (.inr (place y))).1 ∧
        place x = place y ∧ (fun i => (x (useAt (place x) i)).2) =
        (fun i => (y (useAt (place y) i)).2) by simpa only [record,Prod.mk.injEq] using h)
    rw [← p] at e t
    refine Prod.ext ?_ (congrFun t j)
    refine Fin.cases ?_ (fun r => ?_) j
    · simpa [useAt] using e
    · simpa [useAt] using (eq.mp p r)
  intro h
  have p := eq.mpr (fun j => by simpa [useAt] using congrArg Prod.fst (h j.succ))
  unfold record
  rw [← p]
  refine Prod.ext ?_ (Prod.ext rfl (funext fun j => congrArg Prod.snd (h j)))
  simpa [useAt] using congrArg Prod.fst (h 0)

def complete (a : A → Bool × Z) (v : Bool × Z) : Bool × Rest Z :=
  record (Sum.elim a (fun _ => v))

theorem enough (x : Index → Bool × Z) :
    complete (fun i => x (.inl i)) (x (.inr (place x))) = record x := by
  symm
  apply (record_eq _ _).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [useAt]

structure Code (f : Input I → Bool) (w d : ℕ) where
  Z : Type
  [finite : Fintype Z]
  count : Fintype.card (Bool × Z) = 2^w
  extra : Input I → Z
  search : Can I (fun x => (f x,extra x)) d
  test : ∀ a : Bool × Z, Can I (fun x => decide ((f x,extra x) = a)) w

attribute [instance] Code.finite

theorem locate (u : Input I → Index → Bool × Z)
    (h : ∀ i, Can I (fun x => u x i) d) :
    Can I (fun x => record (u x)) (5*d) := by
  let fetch (x : Input I) (i : A) := u x (.inl i)
  have a := Can.batch fetch (k := d) (fun i => h (.inl i))
  have b := Can.bind (v := fun addr x =>
      complete addr (u x (.inr (index fun i => (addr i).1)))) a
      (fun addr => (h (.inr (index fun i => (addr i).1))).map (complete addr))
  have e (x : Input I) : complete (fetch x)
      (u x (.inr (index fun i => (fetch x i).1))) = record (u x) := enough _
  rw [show 5*d = 4*d+d by omega]
  simpa only [e] using b

theorem verify (u : Input I → Index → Bool × Z)
    (h : ∀ i a, Can I (fun x => decide (u x i = a)) w) (a : Bool × Rest Z) :
    Can I (fun x => decide (record (u x) = a)) (4*w) := by
  by_cases hp : ∃ y, record (u y) = a
  · obtain ⟨y,rfl⟩ := hp
    let t := useAt (place (u y))
    have r := Can.batch (fun x j => decide (u x (t j) = u y (t j)))
      (k := w) (fun j => h (t j) (u y (t j)))
    have m := r.map (fun z => decide (∀ j, z j = true))
    convert m using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [eq_comm,record_eq]
    exact forall_congr' fun _ => eq_comm
  have never (x) : record (u x) ≠ a := fun e => hp ⟨x,e⟩
  simp only [never,decide_false]
  exact Can.const _ _

def combine [Fintype Z] (u : Input I → Index → Bool × Z)
    (card : Fintype.card (Bool × Z) = 2^w)
    (search : ∀ i, Can I (fun x => u x i) d)
    (test : ∀ i a, Can I (fun x => decide (u x i = a)) w) :
    Code (fun x => gate (fun i => (u x i).1)) (4*w) (5*d) where
  Z := Rest Z
  count := by
    rw [mul_comm 4, pow_mul, ← card]
    simp only [Rest, Fintype.card_prod, Fintype.card_bool, D,
      Fintype.card_fin, Fintype.card_fun]
    ring
  extra x := (record (u x)).2
  search := locate u search
  test a := by
    convert verify u test a using 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rfl

end Direct.Read
