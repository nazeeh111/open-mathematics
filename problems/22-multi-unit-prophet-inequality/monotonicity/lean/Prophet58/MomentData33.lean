import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece151 : cover 2 19 55 128 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) 2 19 55 128 (by decide +kernel)

theorem piece152 : cover 3 10 26 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 10 26 64 (by decide +kernel)

theorem piece153 : cover 3 11 26 64 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 3 11 26 64 (by decide +kernel)

theorem piece154 : cover 2 20 54 128 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 2 20 54 128 (by decide +kernel)

theorem piece155 : cover 2 21 54 128 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 2 21 54 128 (by decide +kernel)

theorem piece156 : cover 2 20 55 128 = true :=
  shape_ok .leaf 2 20 55 128 (by decide +kernel)

theorem piece157 : cover 2 21 55 128 = true :=
  shape_ok .leaf 2 21 55 128 (by decide +kernel)

theorem piece158 : cover 3 11 27 64 = true :=
  shape_ok .leaf 3 11 27 64 (by decide +kernel)

end Prophet58.Moment.Jet
