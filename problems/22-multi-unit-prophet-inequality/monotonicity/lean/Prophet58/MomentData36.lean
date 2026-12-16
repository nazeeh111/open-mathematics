import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece179 : cover 4 8 10 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 8 10 32 (by decide +kernel)

theorem piece180 : cover 4 9 10 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 9 10 32 (by decide +kernel)

theorem piece181 : cover 4 8 11 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 8 11 32 (by decide +kernel)

theorem piece182 : cover 4 9 11 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 9 11 32 (by decide +kernel)

theorem piece183 : cover 5 5 5 16 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 5 5 5 16 (by decide +kernel)

theorem piece184 : cover 6 3 2 8 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) 6 3 2 8 (by decide +kernel)

end Prophet58.Moment.Jet
