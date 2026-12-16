import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece127 : cover 3 5 29 64 = true :=
  shape_ok (.node .leaf (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf) 3 5 29 64 (by decide +kernel)

theorem piece128 : cover 3 6 28 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 6 28 64 (by decide +kernel)

theorem piece129 : cover 3 7 28 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf (.node .leaf .leaf .leaf .leaf)) (.node .leaf .leaf .leaf .leaf) .leaf) 3 7 28 64 (by decide +kernel)

theorem piece130 : cover 3 6 29 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) 3 6 29 64 (by decide +kernel)

theorem piece131 : cover 3 7 29 64 = true :=
  shape_ok .leaf 3 7 29 64 (by decide +kernel)

theorem piece132 : cover 4 2 15 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) 4 2 15 32 (by decide +kernel)

theorem piece133 : cover 4 3 15 32 = true :=
  shape_ok .leaf 4 3 15 32 (by decide +kernel)

end Prophet58.Moment.Jet
