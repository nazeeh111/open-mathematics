import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece49 : cover 4 6 4 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 6 4 32 (by decide +kernel)

theorem piece50 : cover 4 7 4 32 = true :=
  shape_ok (.node .leaf .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 7 4 32 (by decide +kernel)

theorem piece51 : cover 4 6 5 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 6 5 32 (by decide +kernel)

theorem piece52 : cover 4 7 5 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 7 5 32 (by decide +kernel)

end Prophet58.Moment.Jet
