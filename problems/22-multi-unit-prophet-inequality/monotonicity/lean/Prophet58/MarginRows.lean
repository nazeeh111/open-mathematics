import Prophet58.MarginJoin
import Prophet58.MarginFirst
import Prophet58.MarginPart0
import Prophet58.MarginPart1
import Prophet58.MarginPart2
import Prophet58.MarginPart3
import Prophet58.MarginPart4
import Prophet58.MarginPart5
import Prophet58.MarginPart6
import Prophet58.MarginPart7

/-! Generated from the original domains and both rectangular outputs.
The stored price is the larger input to the two price computations.
Each of the two costs is the sum of its root and its fee. -/
namespace Prophet58.Margin

def boxes16 : List Strip :=
  boxes16p0 ++ (boxes16p1 ++ (boxes16p2 ++ (boxes16p3 ++ (boxes16p4 ++ (boxes16p5 ++ (boxes16p6 ++ (boxes16p7)))))))

theorem boxes16_ok : cover 16 (fun t => 44*t-1) 3000 13 boxes16 = true :=
  join boxes16p0_ok
    (join boxes16p1_ok
    (join boxes16p2_ok
    (join boxes16p3_ok
    (join boxes16p4_ok
    (join boxes16p5_ok
    (join boxes16p6_ok
    (boxes16p7_ok)))))))

end Prophet58.Margin
