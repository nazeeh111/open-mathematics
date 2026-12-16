import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece117 : cover 3 7 26 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 7 26 64 (by decide +kernel)

theorem piece118 : cover 3 6 27 64 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 6 27 64 (by decide +kernel)

theorem piece119 : cover 3 7 27 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 7 27 64 (by decide +kernel)

theorem piece120 : cover 4 0 14 32 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf)) 4 0 14 32 (by decide +kernel)

end Prophet58.Moment.Jet
