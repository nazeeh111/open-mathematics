import MorganRegions

namespace Morgan

-- Appendix A, all boundary differences zero.
example : Rays.scan [true] [true] 0 0 = true := by decide
example : Rays.scan [true,true] [true,false] 0 0 = false := by decide

-- An edge test alone cannot certify a missing leaf.
example : solve (n := 1) (fun _ => [⟨false,true,[]⟩]) [⟨true,[0]⟩] = false := by decide

private def region (x : Bool) : Region :=
  ⟨[0,1],[0,1],[⟨[true],[x],0,0⟩]⟩

private def sample (x : Bool) : Input 2 := fun i =>
  if i.val = 0 then [⟨region true,[1]⟩] else [⟨region x,[]⟩]

example : decideRegions (sample true) [⟨region true,[0]⟩] = true := by decide
example : decideRegions (sample false) [⟨region true,[0]⟩] = false := by decide
example : decideRegions (sample true) [⟨⟨[0,0],[0,1],[]⟩,[0]⟩] = false := by decide

end Morgan
