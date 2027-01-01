import Comparison.Blossom

/-! Coverage and price at a complete time node. The parent and child
meshes need not coincide. Every subdivision is compared to a child
cell and checked on its whole real interval. -/
namespace Prophet58.Encounter.Wait.Integer
open Set
set_option maxHeartbeats 6000000
set_option maxRecDepth 7400

def tall (h : ℤ) (a : Block) : Bool := side (h-a.v.l) (h-a.v.r) (h-a.v.m)

def stripe (g : Grid) (t b z scale : ℤ) (U V : List Block) (ts : List Ticket) :=
  chain g.Y 0 0 U && chain g.Y 0 0 (ts.map Ticket.parent) &&
  U.all (tall b) &&
  ts.all fun q => q.valid g t z scale U V && U.any (fun c => inside c q.parent)

variable {g : Grid} {t b z scale : ℤ} {c : Block} {Y S : ℝ} {a x : ℝ}
  {W H : ℝ → ℝ} {U V : List Block} {ts : List Ticket}

theorem tall_sound (p : 0 < Y) (q : 0 < S) (s : tall b c = true)
    (h : a ∈ Icc (0:ℝ) 1) :
    (c.piece Y S).data.atPoint a ≤ b/(2*Y*S) := by
  have w := (side_cast s).nonneg (sub_nonneg.mpr h.2) h.1
  push_cast at w
  have eq : (c.piece Y S).data.atPoint a =
      (c.v.real 1).atPoint a / (2*Y*S) := by
    simp only [Block.piece,Controls.atPoint,Three.real,div_one]
    ring
  rw [eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Three.real,Controls.atPoint,div_one]
  linarith only [w]

theorem height (p : Units g) (h : chain g.Y 0 0 U = true)
    (v : U.all (tall b) = true) (y : x ∈ Icc (0:ℝ) 1) :
    view g.Y g.S U x ≤ (b:ℝ)/(2*g.Y*g.S) := by
  obtain ⟨c,hc,r,hr,e⟩ := chain.locate h p.yp (x:=x)
    (by simpa only [Int.cast_zero,zero_div] using y.1) y.2
  rw [List.all_eq_true] at v
  have w := chain.image h p.yp g.S c hc r hr
  rw [e]
  exact w.le.trans (tall_sound p.yp p.sp (v c hc) hr)

theorem check_parent (p : Units g) (h : stripe g t b z scale U V ts = true)
    (f : Walls g scale U V (view g.Y g.S U) H) :
    Station (g.n+1) g.j g.K g.P 1 (g.μ/g.S) ((b:ℝ)/(2*g.Y*g.S)) (t/g.T)
      (view g.Y g.S U) H := by
  simp only [stripe,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨⟨⟨cu,ct⟩,ht⟩,hh⟩ := h
  apply Station.of_both
  · have w := chain.start cu p.yp g.S
    simp only [Int.cast_zero,zero_div] at w
    exact w.ge
  · intro x hx
    rw [one_mul]
    exact height p cu (List.all_eq_true.mpr ht) hx
  intro y hy
  obtain ⟨c,hc,u,hu,e⟩ := chain.locate ct p.yp (x:=y)
    (by simpa only [Int.cast_zero,zero_div] using hy.1) hy.2
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  obtain ⟨valid,d,hd,lower⟩ := hh a ha
  have link := chain.image cu p.yp (g.S:ℝ)
  have pass := Ticket.cross p f valid
    (fun _ v => inside_lower p.yp p.sp lower link hd v)
  exact pass.sound p.kp.le p.pp.le hu e hy

#print axioms check_parent
end Prophet58.Encounter.Wait.Integer
