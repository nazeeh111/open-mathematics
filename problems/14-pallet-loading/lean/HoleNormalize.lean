import HoleAll
import Normalize

/-! Return to the original five integers. The arithmetic check
requires one unit of spare area after gcd normalization. Scaling
up an eight-grid certificate keeps the number of grids unchanged. -/

namespace PalletLoading.Hole
open Lines Grids Finset

variable {A B a b n k : ℕ}

private def scale (d : ℕ) (p : Box) : Box :=
  ⟨p.x*d,p.y*d,p.w*d,p.h*d⟩

theorem scale_grids (d : ℕ) (h : Cert A B a b k (n*(a*b))) :
    Cert (A*d) (B*d) (a*d) (b*d) k (n*((a*d)*(b*d))) := by
  obtain ⟨I,t,P,count,dir,bounds,sep,area⟩ := h
  refine ⟨I,t,fun i => scale d (P i),count,?_,?_,?_,?_⟩
  · intro i
    rcases dir i with ⟨u,v⟩|⟨u,v⟩
    · exact Or.inl ⟨Nat.mul_dvd_mul u dvd_rfl,Nat.mul_dvd_mul v dvd_rfl⟩
    · exact Or.inr ⟨Nat.mul_dvd_mul u dvd_rfl,Nat.mul_dvd_mul v dvd_rfl⟩
  · intro i
    simp only [Within,scale,← add_mul]
    exact ⟨Nat.mul_le_mul_right _ (bounds i).1,Nat.mul_le_mul_right _ (bounds i).2⟩
  · intro i j ne
    simp only [Apart,scale,← add_mul]
    exact (sep i j ne).imp (Nat.mul_le_mul_right d)
      (Or.imp (Nat.mul_le_mul_right d) (Or.imp (Nat.mul_le_mul_right d) (Nat.mul_le_mul_right d)))
  · calc
      _ = n*(a*b)*(d*d) := by ring
      _ ≤ (∑ i, (P i).w*(P i).h)*(d*d) := Nat.mul_le_mul_right _ area
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        simp only [scale]
        ring

theorem restore (g : Cert (A/a.gcd b) (B/a.gcd b) (a/a.gcd b) (b/a.gcd b) k
    (n*((a/a.gcd b)*(b/a.gcd b)))) : Cert A B a b k (n*(a*b)) := by
  have c := (scale_grids (a.gcd b) g).enlarge (Nat.div_mul_le_self A _) (Nat.div_mul_le_self B _)
  rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left a b),Nat.div_mul_cancel (Nat.gcd_dvd_right a b)] at c

def spare (A B a b n : ℕ) : Prop :=
  let d := a.gcd b
  (A/d)*(B/d)=n*((a/d)*(b/d))+1

instance : Decidable (spare A B a b n) := by unfold spare; infer_instance

def single (A B a b n : ℕ) : Bool :=
  let d := a.gcd b
  decide (spare A B a b n) && (locate (A/d) (B/d) (a/d) (b/d)).isSome

private theorem positive (ha : 0<a) (hb : 0<b) :
    0<a/a.gcd b ∧ 0<b/a.gcd b :=
  ⟨Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left b ha),
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) (Nat.gcd_pos_of_pos_left b ha)⟩

theorem single_iff (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    single A B a b n=true ↔ spare A B a b n ∧ RealPacks A B a b n := by
  obtain ⟨x,y⟩ := positive ha hb
  rw [normalize_gcd ha]
  simp only [single,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right (fun h => (locate_iff x y hn h).symm)

theorem single_certificate (ha : 0<a) (hb : 0<b) (h : single A B a b n=true) :
    Cert A B a b 8 (n*(a*b)) := by
  obtain ⟨x,y⟩ := positive ha hb
  simp only [single,Bool.and_eq_true,decide_eq_true_eq] at h
  exact restore (locate_cert x y h.1 h.2)

theorem eight_grids (ha : 0<a) (hb : 0<b) (hn : 0<n) (h : spare A B a b n) :
    RealPacks A B a b n ↔ Cert A B a b 8 (n*(a*b)) :=
  ⟨fun fit => single_certificate ha hb ((single_iff ha hb hn).mpr ⟨h,fit⟩),
    fun g => g.sound ha hb⟩

example : single 51 50 6 8 52=true := by
  rw [single_iff (by decide : 0<6) (by decide : 0<8) (by decide : 0<52),normalize_gcd (by decide : 0<6)]
  exact ⟨by decide,square⟩

example : single 26 27 6 8 14≠true := by
  rw [Ne,single_iff (by decide : 0<6) (by decide : 0<8) (by decide : 0<14),normalize_gcd (by decide : 0<6)]
  exact fun h => smaller h.2

example : single 1 10 1 3 3=true := by decide

#print axioms scale_grids
#print axioms restore
#print axioms single_iff
#print axioms single_certificate
#print axioms eight_grids
end PalletLoading.Hole
