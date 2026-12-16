import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece121 : cover 4 1 14 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 1 14 32 (by decide +kernel)

theorem piece122 : cover 4 0 15 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 0 15 32 (by decide +kernel)

theorem piece123 : cover 4 1 15 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) 4 1 15 32 (by decide +kernel)

theorem piece124 : cover 3 4 28 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 4 28 64 (by decide +kernel)

theorem piece125 : cover 3 5 28 64 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 3 5 28 64 (by decide +kernel)

theorem piece126 : cover 3 4 29 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 4 29 64 (by decide +kernel)

end Prophet58.Moment.Jet
