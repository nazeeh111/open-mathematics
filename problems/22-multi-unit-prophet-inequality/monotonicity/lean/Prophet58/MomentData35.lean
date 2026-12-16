import Prophet58.MomentShape

namespace Prophet58.Moment.Jet

set_option maxHeartbeats 100000000
set_option maxRecDepth 65536

theorem piece166 : cover 3 8 28 64 = true :=
  shape_ok (.node (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) .leaf .leaf) (.node (.node .leaf .leaf .leaf .leaf) .leaf .leaf .leaf) .leaf .leaf) 3 8 28 64 (by decide +kernel)

theorem piece167 : cover 3 9 28 64 = true :=
  shape_ok .leaf 3 9 28 64 (by decide +kernel)

theorem piece168 : cover 3 8 29 64 = true :=
  shape_ok .leaf 3 8 29 64 (by decide +kernel)

theorem piece169 : cover 3 9 29 64 = true :=
  shape_ok .leaf 3 9 29 64 (by decide +kernel)

theorem piece170 : cover 4 5 14 32 = true :=
  shape_ok .leaf 4 5 14 32 (by decide +kernel)

theorem piece171 : cover 4 4 15 32 = true :=
  shape_ok .leaf 4 4 15 32 (by decide +kernel)

theorem piece172 : cover 4 5 15 32 = true :=
  shape_ok .leaf 4 5 15 32 (by decide +kernel)

theorem piece173 : cover 5 3 7 16 = true :=
  shape_ok .leaf 5 3 7 16 (by decide +kernel)

theorem piece174 : cover 4 8 8 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 8 8 32 (by decide +kernel)

theorem piece175 : cover 4 9 8 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 9 8 32 (by decide +kernel)

theorem piece176 : cover 4 8 9 32 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) .leaf (.node .leaf .leaf .leaf .leaf) .leaf) 4 8 9 32 (by decide +kernel)

theorem piece177 : cover 4 9 9 32 = true :=
  shape_ok (.node .leaf .leaf .leaf .leaf) 4 9 9 32 (by decide +kernel)

theorem piece178 : cover 5 5 4 16 = true :=
  shape_ok (.node (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf) (.node .leaf .leaf .leaf .leaf)) 5 5 4 16 (by decide +kernel)

end Prophet58.Moment.Jet
