import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece159 : cover 3 12 24 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 3 12 24 64 (by decide +kernel)

theorem piece160 : cover 3 13 24 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 13 24 64 (by decide +kernel)

theorem piece161 : cover 3 12 25 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 3 12 25 64 (by decide +kernel)

theorem piece162 : cover 3 13 25 64 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 3 13 25 64 (by decide +kernel)

theorem piece163 : cover 4 7 12 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 4 7 12 32 (by decide +kernel)

theorem piece164 : cover 4 6 13 32 = true :=
  shape_ok (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) (.node .leaf .leaf .leaf .leaf) .leaf .leaf) 4 6 13 32 (by decide +kernel)

theorem piece165 : cover 4 7 13 32 = true :=
  shape_ok .leaf 4 7 13 32 (by decide +kernel)

end Prophet58.Moment.Jet
