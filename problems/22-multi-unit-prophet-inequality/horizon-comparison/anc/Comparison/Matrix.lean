import Comparison.Batch

/-! Soundness of the rectangular array of price comparisons. -/
namespace Prophet58.Support.Batch
open Channel Channel.Form

variable {n i j d a0 b0 p c : ℕ} {ps : Prices} {q : ℕ × ℕ} {a b : Form}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200

def address (n i r : ℕ) (ps : Prices) (q : ℕ × ℕ) : Prop :=
  ∀ a b c : ℕ, (∀ s ∈ ps, s.2*a+s.1*b+P*c < radix^n) →
   digit (a*pack n (ps.map Prod.snd)+b*pack n (ps.map Prod.fst)+c*pack n (ps.map (fun _ => P))) i =
   digit (q.2*a+q.1*b+P*c) r

theorem read_entry (e : q ∈ ps) (h : j < n) :
    ∃ i < n*ps.length, address n i j ps q := by
  induction ps with
  | nil => simp at e
  | cons t ps ih =>
    have eq (a b c : ℕ) :
        a*pack n ((t::ps).map Prod.snd)+b*pack n ((t::ps).map Prod.fst)+c*pack n ((t::ps).map (fun _ => P)) =
        t.2*a+t.1*b+P*c + radix^n*
        (a*pack n (ps.map Prod.snd)+b*pack n (ps.map Prod.fst)+c*pack n (ps.map (fun _ => P))) := by
      simp only [List.map_cons,pack]
      ring
    simp only [List.length_cons,Nat.mul_succ]
    rcases List.mem_cons.mp e with e|e
    · subst q
      refine ⟨j,by omega,fun a b c _ => ?_⟩
      rw [eq,low h]
    obtain ⟨l,hl,y⟩ := ih e
    refine ⟨n+l,by omega,fun a b c ab => ?_⟩
    rw [eq,high (ab t List.mem_cons_self)]
    exact y a b c (fun s hs => ab s (List.mem_cons_of_mem _ hs))

def column (n d : ℕ) (a b : Form) (ps : Prices) (pos : Bool) : ℕ :=
  let y := pack n (ps.map Prod.snd)
  let z := pack n (ps.map Prod.fst)
  let w := pack n (ps.map (fun _ => P))
  if pos then d*ones n*y+b.q*z+a.q*w else b.p*z+a.p*w

theorem mapped (s : ∀ q ∈ ps, Safe n (side n d a b q.1 q.2))
    (ad : address n i j ps q) :
    digit (column n d a b ps true) i = digit (side n d a b q.1 q.2).p j ∧
    digit (column n d a b ps false) i = digit (side n d a b q.1 q.2).q j := by
  have f (q : ℕ × ℕ) :
      q.2*(d*ones n)+q.1*b.q+P*a.q = (side n d a b q.1 q.2).p := by rw [side_p];ring
  have g (q : ℕ × ℕ) :
      q.2*0+q.1*b.p+P*a.p = (side n d a b q.1 q.2).q := by rw [side_q];ring
  constructor
  · rw [← f]
    exact ad (d*ones n) b.q a.q (fun y hy => (f y).trans_lt (s y hy).2.1)
  · have t := ad 0 b.p a.p (fun y hy => (g y).trans_lt (s y hy).2.2)
    rw [g,zero_mul,zero_add] at t
    exact t

noncomputable section
variable {A B : ℕ → ℝ}

theorem sound (ha : Realizes n a A) (hb : Realizes n b B) (h : checks n d a b ps = true)
    (e : (p,c) ∈ ps) (j0 : j < n) :
    (p:ℝ)*B j+P*A j ≤ (d:ℝ)*c := by
  simp only [checks,Bool.and_eq_true,decide_eq_true_eq] at h
  have s (q : ℕ × ℕ) (u : q ∈ ps) : Safe n (side n d a b q.1 q.2) :=
    safe_of_le h.1 (peak_le (f:=Prod.fst) u) (peak_le (f:=Prod.snd) u)
  have hd (q : ℕ × ℕ) (u : q ∈ ps) (r : ℕ) (v : r < n) :=
    ((lit_ok n (d*q.2)).sub ((hb.scale q.1).add (ha.scale P))) (s q u).1 r v
  have guard (i : ℕ) (il : i < n*ps.length) : digit (column n d a b ps true) i < flag ∧
      digit (column n d a b ps false) i < flag := by
    obtain ⟨q,u,r,v,ad⟩ := section_digit (u:=Prod.snd) (v:=Prod.fst) (l:=fun _ => P) il
    obtain ⟨l,t⟩ := mapped s ad
    rw [l,t]
    exact ⟨(hd q u r v).1.trans_lt (s q u).1,(hd q u r v).2.1.trans_lt (s q u).1⟩
  obtain ⟨i,il,ad⟩ := read_entry e j0
  have v := test_sound (x:=column n d a b ps false) (y:=column n d a b ps true)
    h.2 (fun i h => (guard i h).2) (fun i h => (guard i h).1) il
  obtain ⟨l,t⟩ := mapped s ad
  rw [l,t] at v
  have r := (hd (p,c) e j j0).2.2
  have f : 0 ≤ (digit (side n d a b p c).p j:ℝ)-digit (side n d a b p c).q j :=
    sub_nonneg.mpr (Nat.cast_le.mpr v)
  change (digit (side n d a b p c).p j:ℝ)-digit (side n d a b p c).q j =
    ↑(d*c) - (p*B j+P*A j) at r
  rw [r,Nat.cast_mul] at f
  exact sub_nonneg.mp f

end
end Prophet58.Support.Batch

