import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece96 : cover 3 8 23 64 = true :=
  shape_ok (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) 3 8 23 64 (by decide +kernel)

theorem piece97 : cover 3 9 23 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 9 23 64 (by decide +kernel)

theorem piece98 : cover 3 10 22 64 = true :=
  shape_ok (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 10 22 64 (by decide +kernel)

theorem piece99 : cover 3 11 22 64 = true :=
  shape_ok (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 3 11 22 64 (by decide +kernel)

theorem piece100 : cover 3 10 23 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 10 23 64 (by decide +kernel)

end Prophet58.Moment.Jet
