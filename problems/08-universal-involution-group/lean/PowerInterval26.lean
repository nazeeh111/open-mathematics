import PowerVerifiedSheets

namespace UniversalInvolutionGroup.PC.Power.Ideal.Concrete

set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 512

private def rows104 : List Cache.Line := powerLines% 104

theorem cert104 : Certified 104 :=
  Cache.sound Cache.verified 104 (by decide) rows104 (by decide +kernel)

private def rows105 : List Cache.Line := powerLines% 105

theorem cert105 : Certified 105 :=
  Cache.sound Cache.verified 105 (by decide) rows105 (by decide +kernel)

private def rows106 : List Cache.Line := powerLines% 106

theorem cert106 : Certified 106 :=
  Cache.sound Cache.verified 106 (by decide) rows106 (by decide +kernel)

private def rows107 : List Cache.Line := powerLines% 107

theorem cert107 : Certified 107 :=
  Cache.sound Cache.verified 107 (by decide) rows107 (by decide +kernel)

theorem range26 {j : Nat} (lo : 104 ≤ j) (hi : j < 108) : Certified j := by
  have cases : j = 104 ∨ j = 105 ∨ j = 106 ∨ j = 107 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert104
  · exact cert105
  · exact cert106
  · exact cert107

private def rows108 : List Cache.Line := powerLines% 108

theorem cert108 : Certified 108 :=
  Cache.sound Cache.verified 108 (by decide) rows108 (by decide +kernel)

private def rows109 : List Cache.Line := powerLines% 109

theorem cert109 : Certified 109 :=
  Cache.sound Cache.verified 109 (by decide) rows109 (by decide +kernel)

private def rows110 : List Cache.Line := powerLines% 110

theorem cert110 : Certified 110 :=
  Cache.sound Cache.verified 110 (by decide) rows110 (by decide +kernel)

private def rows111 : List Cache.Line := powerLines% 111

theorem cert111 : Certified 111 :=
  Cache.sound Cache.verified 111 (by decide) rows111 (by decide +kernel)

theorem range27 {j : Nat} (lo : 108 ≤ j) (hi : j < 112) : Certified j := by
  have cases : j = 108 ∨ j = 109 ∨ j = 110 ∨ j = 111 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert108
  · exact cert109
  · exact cert110
  · exact cert111

private def rows112 : List Cache.Line := powerLines% 112

theorem cert112 : Certified 112 :=
  Cache.sound Cache.verified 112 (by decide) rows112 (by decide +kernel)

private def rows113 : List Cache.Line := powerLines% 113

theorem cert113 : Certified 113 :=
  Cache.sound Cache.verified 113 (by decide) rows113 (by decide +kernel)

private def rows114 : List Cache.Line := powerLines% 114

theorem cert114 : Certified 114 :=
  Cache.sound Cache.verified 114 (by decide) rows114 (by decide +kernel)

private def rows115 : List Cache.Line := powerLines% 115

theorem cert115 : Certified 115 :=
  Cache.sound Cache.verified 115 (by decide) rows115 (by decide +kernel)

theorem range28 {j : Nat} (lo : 112 ≤ j) (hi : j < 116) : Certified j := by
  have cases : j = 112 ∨ j = 113 ∨ j = 114 ∨ j = 115 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert112
  · exact cert113
  · exact cert114
  · exact cert115

private def rows116 : List Cache.Line := powerLines% 116

theorem cert116 : Certified 116 :=
  Cache.sound Cache.verified 116 (by decide) rows116 (by decide +kernel)

private def rows117 : List Cache.Line := powerLines% 117

theorem cert117 : Certified 117 :=
  Cache.sound Cache.verified 117 (by decide) rows117 (by decide +kernel)

private def rows118 : List Cache.Line := powerLines% 118

theorem cert118 : Certified 118 :=
  Cache.sound Cache.verified 118 (by decide) rows118 (by decide +kernel)

private def rows119 : List Cache.Line := powerLines% 119

theorem cert119 : Certified 119 :=
  Cache.sound Cache.verified 119 (by decide) rows119 (by decide +kernel)

theorem range29 {j : Nat} (lo : 116 ≤ j) (hi : j < 120) : Certified j := by
  have cases : j = 116 ∨ j = 117 ∨ j = 118 ∨ j = 119 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert116
  · exact cert117
  · exact cert118
  · exact cert119

private def rows120 : List Cache.Line := powerLines% 120

theorem cert120 : Certified 120 :=
  Cache.sound Cache.verified 120 (by decide) rows120 (by decide +kernel)

private def rows121 : List Cache.Line := powerLines% 121

theorem cert121 : Certified 121 :=
  Cache.sound Cache.verified 121 (by decide) rows121 (by decide +kernel)

private def rows122 : List Cache.Line := powerLines% 122

theorem cert122 : Certified 122 :=
  Cache.sound Cache.verified 122 (by decide) rows122 (by decide +kernel)

private def rows123 : List Cache.Line := powerLines% 123

theorem cert123 : Certified 123 :=
  Cache.sound Cache.verified 123 (by decide) rows123 (by decide +kernel)

theorem range30 {j : Nat} (lo : 120 ≤ j) (hi : j < 124) : Certified j := by
  have cases : j = 120 ∨ j = 121 ∨ j = 122 ∨ j = 123 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert120
  · exact cert121
  · exact cert122
  · exact cert123

private def rows124 : List Cache.Line := powerLines% 124

theorem cert124 : Certified 124 :=
  Cache.sound Cache.verified 124 (by decide) rows124 (by decide +kernel)

private def rows125 : List Cache.Line := powerLines% 125

theorem cert125 : Certified 125 :=
  Cache.sound Cache.verified 125 (by decide) rows125 (by decide +kernel)

private def rows126 : List Cache.Line := powerLines% 126

theorem cert126 : Certified 126 :=
  Cache.sound Cache.verified 126 (by decide) rows126 (by decide +kernel)

private def rows127 : List Cache.Line := powerLines% 127

theorem cert127 : Certified 127 :=
  Cache.sound Cache.verified 127 (by decide) rows127 (by decide +kernel)

theorem range31 {j : Nat} (lo : 124 ≤ j) (hi : j < 128) : Certified j := by
  have cases : j = 124 ∨ j = 125 ∨ j = 126 ∨ j = 127 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert124
  · exact cert125
  · exact cert126
  · exact cert127

private def rows128 : List Cache.Line := powerLines% 128

theorem cert128 : Certified 128 :=
  Cache.sound Cache.verified 128 (by decide) rows128 (by decide +kernel)

private def rows129 : List Cache.Line := powerLines% 129

theorem cert129 : Certified 129 :=
  Cache.sound Cache.verified 129 (by decide) rows129 (by decide +kernel)

private def rows130 : List Cache.Line := powerLines% 130

theorem cert130 : Certified 130 :=
  Cache.sound Cache.verified 130 (by decide) rows130 (by decide +kernel)

private def rows131 : List Cache.Line := powerLines% 131

theorem cert131 : Certified 131 :=
  Cache.sound Cache.verified 131 (by decide) rows131 (by decide +kernel)

theorem range32 {j : Nat} (lo : 128 ≤ j) (hi : j < 132) : Certified j := by
  have cases : j = 128 ∨ j = 129 ∨ j = 130 ∨ j = 131 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert128
  · exact cert129
  · exact cert130
  · exact cert131

private def rows132 : List Cache.Line := powerLines% 132

theorem cert132 : Certified 132 :=
  Cache.sound Cache.verified 132 (by decide) rows132 (by decide +kernel)

private def rows133 : List Cache.Line := powerLines% 133

theorem cert133 : Certified 133 :=
  Cache.sound Cache.verified 133 (by decide) rows133 (by decide +kernel)

private def rows134 : List Cache.Line := powerLines% 134

theorem cert134 : Certified 134 :=
  Cache.sound Cache.verified 134 (by decide) rows134 (by decide +kernel)

private def rows135 : List Cache.Line := powerLines% 135

theorem cert135 : Certified 135 :=
  Cache.sound Cache.verified 135 (by decide) rows135 (by decide +kernel)

theorem range33 {j : Nat} (lo : 132 ≤ j) (hi : j < 136) : Certified j := by
  have cases : j = 132 ∨ j = 133 ∨ j = 134 ∨ j = 135 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert132
  · exact cert133
  · exact cert134
  · exact cert135

private def rows136 : List Cache.Line := powerLines% 136

theorem cert136 : Certified 136 :=
  Cache.sound Cache.verified 136 (by decide) rows136 (by decide +kernel)

private def rows137 : List Cache.Line := powerLines% 137

theorem cert137 : Certified 137 :=
  Cache.sound Cache.verified 137 (by decide) rows137 (by decide +kernel)

private def rows138 : List Cache.Line := powerLines% 138

theorem cert138 : Certified 138 :=
  Cache.sound Cache.verified 138 (by decide) rows138 (by decide +kernel)

private def rows139 : List Cache.Line := powerLines% 139

theorem cert139 : Certified 139 :=
  Cache.sound Cache.verified 139 (by decide) rows139 (by decide +kernel)

theorem range34 {j : Nat} (lo : 136 ≤ j) (hi : j < 140) : Certified j := by
  have cases : j = 136 ∨ j = 137 ∨ j = 138 ∨ j = 139 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert136
  · exact cert137
  · exact cert138
  · exact cert139

private def rows140 : List Cache.Line := powerLines% 140

theorem cert140 : Certified 140 :=
  Cache.sound Cache.verified 140 (by decide) rows140 (by decide +kernel)

private def rows141 : List Cache.Line := powerLines% 141

theorem cert141 : Certified 141 :=
  Cache.sound Cache.verified 141 (by decide) rows141 (by decide +kernel)

private def rows142 : List Cache.Line := powerLines% 142

theorem cert142 : Certified 142 :=
  Cache.sound Cache.verified 142 (by decide) rows142 (by decide +kernel)

private def rows143 : List Cache.Line := powerLines% 143

theorem cert143 : Certified 143 :=
  Cache.sound Cache.verified 143 (by decide) rows143 (by decide +kernel)

theorem range35 {j : Nat} (lo : 140 ≤ j) (hi : j < 144) : Certified j := by
  have cases : j = 140 ∨ j = 141 ∨ j = 142 ∨ j = 143 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert140
  · exact cert141
  · exact cert142
  · exact cert143

private def rows144 : List Cache.Line := powerLines% 144

theorem cert144 : Certified 144 :=
  Cache.sound Cache.verified 144 (by decide) rows144 (by decide +kernel)

private def rows145 : List Cache.Line := powerLines% 145

theorem cert145 : Certified 145 :=
  Cache.sound Cache.verified 145 (by decide) rows145 (by decide +kernel)

private def rows146 : List Cache.Line := powerLines% 146

theorem cert146 : Certified 146 :=
  Cache.sound Cache.verified 146 (by decide) rows146 (by decide +kernel)

private def rows147 : List Cache.Line := powerLines% 147

theorem cert147 : Certified 147 :=
  Cache.sound Cache.verified 147 (by decide) rows147 (by decide +kernel)

theorem range36 {j : Nat} (lo : 144 ≤ j) (hi : j < 148) : Certified j := by
  have cases : j = 144 ∨ j = 145 ∨ j = 146 ∨ j = 147 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert144
  · exact cert145
  · exact cert146
  · exact cert147

private def rows148 : List Cache.Line := powerLines% 148

theorem cert148 : Certified 148 :=
  Cache.sound Cache.verified 148 (by decide) rows148 (by decide +kernel)

private def rows149 : List Cache.Line := powerLines% 149

theorem cert149 : Certified 149 :=
  Cache.sound Cache.verified 149 (by decide) rows149 (by decide +kernel)

private def rows150 : List Cache.Line := powerLines% 150

theorem cert150 : Certified 150 :=
  Cache.sound Cache.verified 150 (by decide) rows150 (by decide +kernel)

private def rows151 : List Cache.Line := powerLines% 151

theorem cert151 : Certified 151 :=
  Cache.sound Cache.verified 151 (by decide) rows151 (by decide +kernel)

theorem range37 {j : Nat} (lo : 148 ≤ j) (hi : j < 152) : Certified j := by
  have cases : j = 148 ∨ j = 149 ∨ j = 150 ∨ j = 151 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert148
  · exact cert149
  · exact cert150
  · exact cert151

private def rows152 : List Cache.Line := powerLines% 152

theorem cert152 : Certified 152 :=
  Cache.sound Cache.verified 152 (by decide) rows152 (by decide +kernel)

private def rows153 : List Cache.Line := powerLines% 153

theorem cert153 : Certified 153 :=
  Cache.sound Cache.verified 153 (by decide) rows153 (by decide +kernel)

private def rows154 : List Cache.Line := powerLines% 154

theorem cert154 : Certified 154 :=
  Cache.sound Cache.verified 154 (by decide) rows154 (by decide +kernel)

private def rows155 : List Cache.Line := powerLines% 155

theorem cert155 : Certified 155 :=
  Cache.sound Cache.verified 155 (by decide) rows155 (by decide +kernel)

theorem range38 {j : Nat} (lo : 152 ≤ j) (hi : j < 156) : Certified j := by
  have cases : j = 152 ∨ j = 153 ∨ j = 154 ∨ j = 155 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert152
  · exact cert153
  · exact cert154
  · exact cert155

private def rows156 : List Cache.Line := powerLines% 156

theorem cert156 : Certified 156 :=
  Cache.sound Cache.verified 156 (by decide) rows156 (by decide +kernel)

private def rows157 : List Cache.Line := powerLines% 157

theorem cert157 : Certified 157 :=
  Cache.sound Cache.verified 157 (by decide) rows157 (by decide +kernel)

private def rows158 : List Cache.Line := powerLines% 158

theorem cert158 : Certified 158 :=
  Cache.sound Cache.verified 158 (by decide) rows158 (by decide +kernel)

private def rows159 : List Cache.Line := powerLines% 159

theorem cert159 : Certified 159 :=
  Cache.sound Cache.verified 159 (by decide) rows159 (by decide +kernel)

theorem range39 {j : Nat} (lo : 156 ≤ j) (hi : j < 160) : Certified j := by
  have cases : j = 156 ∨ j = 157 ∨ j = 158 ∨ j = 159 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert156
  · exact cert157
  · exact cert158
  · exact cert159

private def rows160 : List Cache.Line := powerLines% 160

theorem cert160 : Certified 160 :=
  Cache.sound Cache.verified 160 (by decide) rows160 (by decide +kernel)

private def rows161 : List Cache.Line := powerLines% 161

theorem cert161 : Certified 161 :=
  Cache.sound Cache.verified 161 (by decide) rows161 (by decide +kernel)

private def rows162 : List Cache.Line := powerLines% 162

theorem cert162 : Certified 162 :=
  Cache.sound Cache.verified 162 (by decide) rows162 (by decide +kernel)

private def rows163 : List Cache.Line := powerLines% 163

theorem cert163 : Certified 163 :=
  Cache.sound Cache.verified 163 (by decide) rows163 (by decide +kernel)

theorem range40 {j : Nat} (lo : 160 ≤ j) (hi : j < 164) : Certified j := by
  have cases : j = 160 ∨ j = 161 ∨ j = 162 ∨ j = 163 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact cert160
  · exact cert161
  · exact cert162
  · exact cert163

theorem block26 {j : Nat} (lo : 104 ≤ j) (hi : j < 164) : Certified j := by
  by_cases h108 : j < 108
  · exact range26 lo h108
  by_cases h112 : j < 112
  · exact range27 (Nat.le_of_not_lt h108) h112
  by_cases h116 : j < 116
  · exact range28 (Nat.le_of_not_lt h112) h116
  by_cases h120 : j < 120
  · exact range29 (Nat.le_of_not_lt h116) h120
  by_cases h124 : j < 124
  · exact range30 (Nat.le_of_not_lt h120) h124
  by_cases h128 : j < 128
  · exact range31 (Nat.le_of_not_lt h124) h128
  by_cases h132 : j < 132
  · exact range32 (Nat.le_of_not_lt h128) h132
  by_cases h136 : j < 136
  · exact range33 (Nat.le_of_not_lt h132) h136
  by_cases h140 : j < 140
  · exact range34 (Nat.le_of_not_lt h136) h140
  by_cases h144 : j < 144
  · exact range35 (Nat.le_of_not_lt h140) h144
  by_cases h148 : j < 148
  · exact range36 (Nat.le_of_not_lt h144) h148
  by_cases h152 : j < 152
  · exact range37 (Nat.le_of_not_lt h148) h152
  by_cases h156 : j < 156
  · exact range38 (Nat.le_of_not_lt h152) h156
  by_cases h160 : j < 160
  · exact range39 (Nat.le_of_not_lt h156) h160
  exact range40 (Nat.le_of_not_lt h160) hi

#print axioms block26

end UniversalInvolutionGroup.PC.Power.Ideal.Concrete
