import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece31 : cover 4 7 3 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 7 3 32 (by decide +kernel)

theorem piece32 : cover 4 0 4 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 4 32 (by decide +kernel)

theorem piece33 : cover 4 1 4 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) 4 1 4 32 (by decide +kernel)

theorem piece34 : cover 4 0 5 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 0 5 32 (by decide +kernel)

theorem piece35 : cover 4 1 5 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) 4 1 5 32 (by decide +kernel)

theorem piece36 : cover 4 2 4 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 2 4 32 (by decide +kernel)

end Prophet58.Moment.Jet
