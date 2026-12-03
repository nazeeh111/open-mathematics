import Strip13.Case0
import Strip13.Case1
import Strip13.Case2
import Strip13.Case3
import Strip13.Case4
import Strip13.Case5
import Strip13.Case6
import Strip13.Case7
import Strip13.Case8
import Strip13.Case9
import Strip13.Case10
import Strip13.Case11
import Strip13.Case12
import Strip13.Case13
import Strip13.Case14
import Strip13.Case15

namespace StripThirteen
open StripPruning

/-- The 16 parameter choices are certified independently against their own
overlap closures, label supersets and surviving four-letter words. -/
theorem all_certificates (c σ root : Int) (hc : c= -2 ∨ c= -1 ∨ c=1 ∨ c=2)
    (hs : σ= -1 ∨ σ=1) (hl : root=5 ∨ root=8) :
    ∃ rs, proofTable (eLabel c σ) (fLabel c σ root) (2^6561-1) rs=true := by
  rcases hc with rfl|rfl|rfl|rfl <;> rcases hs with rfl|rfl <;> rcases hl with rfl|rfl
  · exact ⟨Strip13Case0.rounds,Strip13Case0.checked⟩
  · exact ⟨Strip13Case1.rounds,Strip13Case1.checked⟩
  · exact ⟨Strip13Case2.rounds,Strip13Case2.checked⟩
  · exact ⟨Strip13Case3.rounds,Strip13Case3.checked⟩
  · exact ⟨Strip13Case4.rounds,Strip13Case4.checked⟩
  · exact ⟨Strip13Case5.rounds,Strip13Case5.checked⟩
  · exact ⟨Strip13Case6.rounds,Strip13Case6.checked⟩
  · exact ⟨Strip13Case7.rounds,Strip13Case7.checked⟩
  · exact ⟨Strip13Case8.rounds,Strip13Case8.checked⟩
  · exact ⟨Strip13Case9.rounds,Strip13Case9.checked⟩
  · exact ⟨Strip13Case10.rounds,Strip13Case10.checked⟩
  · exact ⟨Strip13Case11.rounds,Strip13Case11.checked⟩
  · exact ⟨Strip13Case12.rounds,Strip13Case12.checked⟩
  · exact ⟨Strip13Case13.rounds,Strip13Case13.checked⟩
  · exact ⟨Strip13Case14.rounds,Strip13Case14.checked⟩
  · exact ⟨Strip13Case15.rounds,Strip13Case15.checked⟩

theorem finite_ternary_recurrence_zero (c σ root : Int) (hc : c= -2 ∨ c= -1 ∨ c=1 ∨ c=2)
    (hs : σ= -1 ∨ σ=1) (hl : root=5 ∨ root=8)
    (U Y : Int → Int) (hu : ternary U) (hy : ternary Y) (lo hi r v : Int) (hr : 0<r)
    (pad : ∀ t, t<lo ∨ hi<t → U t=0 ∧ Y t=0)
    (eq : ∀ t, (U t-σ*Y t+c*U (t+r))%13 =
      (-root*(σ*U (t+v+r)+Y (t+v+r)+c*Y (t+v)))%13) : ∀ t, U t=0 ∧ Y t=0 := by
  obtain ⟨rs,ch⟩:=all_certificates c σ root hc hs hl
  exact recurrence_excluded _ _ _ rs ch U Y hu hy lo hi r v hr pad eq

#print axioms all_certificates
#print axioms finite_ternary_recurrence_zero
end StripThirteen
