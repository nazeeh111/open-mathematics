import PagePairNoFold
import PageSupport

namespace MapFolding.PagePairSupport

open PagePairNoFold PageSupport

private def tables : Array (Array (Array Nat)) := #[#[#[2,1,3,0,4,15,7,8,5,14,11,12,6,9,17,16,10,13],#[1,0,3,2,5,14,7,8,4,15,11,12,6,9,17,16,10,13],#[2,1,3,0,4,9,13,14,10,11,6,7,12,15,17,16,5,8]],#[#[4,2,3,0,1,17,6,8,7,14,11,12,5,9,16,15,10,13],#[1,0,4,2,3,12,6,8,7,13,10,11,5,15,16,14,9,17],#[4,1,2,0,3,16,7,8,5,11,10,13,6,14,15,12,9,17],#[4,2,3,0,1,13,6,8,7,14,11,12,5,9,16,15,10,17],#[1,0,4,2,3,16,6,8,7,12,11,15,5,9,14,13,10,17],#[1,0,4,2,3,17,6,8,7,13,10,11,5,15,16,14,9,12],#[4,2,3,0,1,17,7,8,5,13,10,11,6,15,16,14,9,12],#[4,2,3,0,1,13,6,8,7,14,10,11,5,16,17,15,9,12],#[4,2,3,0,1,16,7,8,5,12,11,15,6,9,14,13,10,17],#[2,1,3,0,4,16,6,8,7,11,10,13,5,14,15,12,9,17],#[4,1,2,0,3,17,6,8,7,13,10,11,5,15,16,14,9,12],#[4,2,3,0,1,12,7,8,5,13,10,11,6,15,16,14,9,17],#[4,1,2,0,3,16,6,8,7,12,11,15,5,9,14,13,10,17],#[1,0,4,2,3,16,7,8,5,11,10,13,6,14,15,12,9,17],#[4,1,2,0,3,12,6,8,7,13,10,11,5,15,16,14,9,17]],#[#[3,2,5,1,8,13,4,7,6,15,11,12,0,9,17,16,10,14],#[8,1,3,2,5,14,10,11,4,7,6,12,9,15,17,16,0,13],#[4,3,6,0,1,14,5,8,7,12,11,13,2,9,16,15,10,17],#[5,1,2,0,8,14,6,7,3,12,11,13,4,9,16,15,10,17],#[11,1,7,2,3,6,13,14,8,10,4,5,12,15,17,16,0,9],#[2,1,5,0,8,14,4,7,6,12,11,13,3,9,16,15,10,17],#[3,2,5,1,8,15,4,7,6,12,11,13,0,9,17,16,10,14],#[1,0,4,3,6,13,10,11,5,8,7,12,9,14,16,15,2,17],#[12,2,9,3,4,8,13,14,10,11,5,6,0,15,17,16,1,7],#[3,2,8,5,6,13,4,11,9,10,7,12,0,14,16,15,1,17],#[9,2,4,3,5,13,10,11,7,8,6,12,0,14,16,15,1,17]],#[#[2,0,5,1,6,14,4,8,7,15,11,12,3,9,17,16,10,13],#[5,4,6,0,1,17,9,10,7,12,3,15,8,11,14,13,2,16],#[2,0,3,1,4,17,7,8,5,12,11,15,6,9,14,13,10,16],#[7,4,8,0,1,9,12,13,10,15,3,5,11,14,17,16,2,6],#[2,1,5,0,6,17,4,8,7,12,11,15,3,9,14,13,10,16]]]
private def families : Array (List (List Nat)) := #[[[0, 1], [0, 2], [1, 2]],[[0, 3, 4, 8, 12], [0, 5, 6, 7, 10], [1, 3, 7, 11, 14], [1, 4, 5, 9, 13], [2, 6, 8, 11, 13], [2, 9, 10, 12, 14]],[[0, 1, 3, 5, 6, 7, 10], [0, 2, 3, 5, 6], [0, 2, 5, 6, 7, 9], [0, 3, 5, 6, 7, 9], [0, 4, 8], [1, 2, 4, 7], [1, 3, 4, 7], [1, 4, 5, 7], [1, 6, 8], [2, 4, 8, 9, 10]],[[0, 2, 4], [0, 3], [1, 2, 3], [1, 3, 4]]]
def candidate : Array Nat := #[2,1,3,0,4,14,7,8,5,15,11,12,6,9,17,16,10,13]
private def chosen (p : Fin 4) (k : Nat) := tables[p.val]![k]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem good : (List.finRange 4).all (fun p =>
    (List.range tables[p.val]!.size).all fun k =>
      accepts assignment (fun q => q == p.val) (chosen p k)) = true := by decide

private theorem overlap : (List.finRange 4).all (fun p => families[p.val]!.all fun s =>
    families[p.val]!.all fun t => s.any fun k =>
      k < tables[p.val]!.size && t.contains k) = true := by decide

private def supported (p : Fin 4) (i j : Fin 18) : Bool :=
  families[p.val]!.any fun s => s.all fun k =>
    (chosen p k)[i.val]! < (chosen p k)[j.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem allocation : (List.finRange 4).all (fun p =>
    (List.finRange 18).all fun i => (List.finRange 18).all fun j =>
    !(candidate[i.val]! < candidate[j.val]!) || supported p i j) = true := by decide

private theorem find_class (p : Fin 4) (i j : Fin 18) (lt : candidate[i.val]! < candidate[j.val]!) :
    ∃ s ∈ families[p.val]!, ∀ k ∈ s, (chosen p k)[i.val]! < (chosen p k)[j.val]! := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp allocation p
    (List.mem_ofFn.mpr ⟨p,rfl⟩)) i (List.mem_ofFn.mpr ⟨i,rfl⟩)) j (List.mem_ofFn.mpr ⟨j,rfl⟩)
  simp [lt] at h
  obtain ⟨s,mem,hs⟩ := List.any_eq_true.mp h
  exact ⟨s,mem,fun k hk => of_decide_eq_true (List.all_eq_true.mp hs k hk)⟩

theorem pair_support_without_fold :
    (¬ ∃ below, ValidStack assignment below) ∧
    accepts assignment (fun _ => false) candidate = true ∧
    ∀ (p : Fin 4) (a b c d : Fin 18),
      candidate[a.val]! < candidate[b.val]! → candidate[c.val]! < candidate[d.val]! →
      ∃ r : Array Nat, accepts assignment (fun q => q == p.val) r = true ∧
        r[a.val]! < r[b.val]! ∧ r[c.val]! < r[d.val]! := by
  refine ⟨impossible,by decide,?_⟩
  intro p a b c d ab cd
  obtain ⟨s,ms,hs⟩ := find_class p a b ab
  obtain ⟨t,mt,ht⟩ := find_class p c d cd
  have shared := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp overlap p
    (List.mem_ofFn.mpr ⟨p,rfl⟩)) s ms) t mt
  obtain ⟨k,ks,hk⟩ := List.any_eq_true.mp shared
  have bounds : k < tables[p.val]!.size ∧ k ∈ t := by simpa using hk
  have valid := List.all_eq_true.mp (List.all_eq_true.mp good p
    (List.mem_ofFn.mpr ⟨p,rfl⟩)) k (List.mem_range.mpr bounds.1)
  exact ⟨chosen p k,valid,hs k ks,ht k bounds.2⟩

end MapFolding.PagePairSupport
