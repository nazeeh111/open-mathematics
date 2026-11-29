import Window17Data

namespace Tangrams.ConcreteRange

private def mask0 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  16
              else
                if i < 11 then
                  17
                else
                  19
            else
              if i < 14 then
                if i < 13 then
                  23
                else
                  22
              else
                if i < 15 then
                  6
                else
                  4
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  5
                else
                  1
              else
                if i < 19 then
                  3
                else
                  11
            else
              if i < 22 then
                if i < 21 then
                  9
                else
                  8
              else
                if i < 23 then
                  24
                else
                  16
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  17
                else
                  21
              else
                if i < 27 then
                  29
                else
                  13
            else
              if i < 30 then
                if i < 29 then
                  12
                else
                  28
              else
                if i < 31 then
                  20
                else
                  22
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  30
                else
                  26
              else
                if i < 35 then
                  10
                else
                  14
            else
              if i < 38 then
                if i < 37 then
                  15
                else
                  31
              else
                if i < 39 then
                  23
                else
                  19
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  27
                else
                  25
              else
                if i < 43 then
                  24
                else
                  8
            else
              if i < 46 then
                if i < 45 then
                  0
                else
                  4
              else
                if i < 47 then
                  5
                else
                  1
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  3
                else
                  7
              else
                if i < 51 then
                  6
                else
                  22
            else
              if i < 54 then
                if i < 53 then
                  18
                else
                  2
              else
                if i < 55 then
                  10
                else
                  11
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  15
                else
                  14
              else
                if i < 59 then
                  12
                else
                  13
            else
              if i < 62 then
                if i < 61 then
                  29
                else
                  28
              else
                if i < 63 then
                  20
                else
                  21
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  5
                else
                  1
              else
                if i < 67 then
                  3
                else
                  19
            else
              if i < 70 then
                if i < 69 then
                  18
                else
                  2
              else
                if i < 71 then
                  0
                else
                  4
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  12
                else
                  14
              else
                if i < 75 then
                  10
                else
                  26
            else
              if i < 78 then
                if i < 77 then
                  30
                else
                  31
              else
                if i < 79 then
                  27
                else
                  25
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  24
                else
                  16
              else
                if i < 83 then
                  20
                else
                  21
            else
              if i < 86 then
                if i < 85 then
                  5
                else
                  4
              else
                if i < 87 then
                  6
                else
                  14
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  10
                else
                  2
              else
                if i < 91 then
                  0
                else
                  8
            else
              if i < 94 then
                if i < 93 then
                  9
                else
                  1
              else
                if i < 95 then
                  3
                else
                  7
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  23
                else
                  19
              else
                if i < 99 then
                  18
                else
                  26
            else
              if i < 102 then
                if i < 101 then
                  30
                else
                  28
              else
                if i < 103 then
                  24
                else
                  16
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  20
                else
                  4
              else
                if i < 107 then
                  6
                else
                  2
            else
              if i < 110 then
                if i < 109 then
                  0
                else
                  8
              else
                if i < 111 then
                  12
                else
                  14
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  10
                else
                  11
              else
                if i < 115 then
                  9
                else
                  13
            else
              if i < 118 then
                if i < 117 then
                  29
                else
                  28
              else
                if i < 119 then
                  24
                else
                  26
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  18
                else
                  16
              else
                if i < 123 then
                  17
                else
                  21
            else
              if i < 126 then
                if i < 125 then
                  20
                else
                  22
              else
                if i < 127 then
                  23
                else
                  19
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  27
                else
                  11
              else
                if i < 131 then
                  9
                else
                  25
            else
              if i < 134 then
                if i < 133 then
                  29
                else
                  28
              else
                if i < 135 then
                  30
                else
                  31
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  15
                else
                  7
              else
                if i < 139 then
                  5
                else
                  13
            else
              if i < 142 then
                if i < 141 then
                  12
                else
                  4
              else
                if i < 143 then
                  0
                else
                  16
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  24
                else
                  25
              else
                if i < 147 then
                  17
                else
                  1
            else
              if i < 150 then
                if i < 149 then
                  3
                else
                  2
              else
                if i < 151 then
                  6
                else
                  22
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  20
                else
                  28
              else
                if i < 155 then
                  30
                else
                  14
            else
              if i < 158 then
                if i < 157 then
                  12
                else
                  8
              else
                if i < 159 then
                  10
                else
                  26
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  18
                else
                  16
              else
                if i < 163 then
                  0
                else
                  1
            else
              if i < 166 then
                if i < 165 then
                  5
                else
                  21
              else
                if i < 167 then
                  23
                else
                  22
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  20
                else
                  4
              else
                if i < 171 then
                  6
                else
                  7
            else
              if i < 174 then
                if i < 173 then
                  3
                else
                  19
              else
                if i < 175 then
                  27
                else
                  11
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  9
                else
                  13
              else
                if i < 179 then
                  15
                else
                  14
            else
              if i < 182 then
                if i < 181 then
                  12
                else
                  28
              else
                if i < 183 then
                  24
                else
                  25
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  17
                else
                  21
              else
                if i < 187 then
                  5
                else
                  1
            else
              if i < 190 then
                if i < 189 then
                  0
                else
                  2
              else
                if i < 191 then
                  18
                else
                  19
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  3
                else
                  11
              else
                if i < 195 then
                  9
                else
                  8
            else
              if i < 198 then
                if i < 197 then
                  10
                else
                  14
              else
                if i < 199 then
                  12
                else
                  4
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  20
                else
                  22
              else
                if i < 203 then
                  23
                else
                  21
            else
              if i < 206 then
                if i < 205 then
                  5
                else
                  1
              else
                if i < 207 then
                  17
                else
                  19
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  18
                else
                  16
              else
                if i < 211 then
                  24
                else
                  25
            else
              if i < 214 then
                if i < 213 then
                  29
                else
                  31
              else
                if i < 215 then
                  15
                else
                  13
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  9
                else
                  11
              else
                if i < 219 then
                  10
                else
                  14
            else
              if i < 222 then
                if i < 221 then
                  12
                else
                  4
              else
                if i < 223 then
                  6
                else
                  7
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  23
                else
                  21
              else
                if i < 227 then
                  20
                else
                  16
            else
              if i < 230 then
                if i < 229 then
                  0
                else
                  1
              else
                if i < 231 then
                  3
                else
                  19
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  18
                else
                  22
              else
                if i < 235 then
                  30
                else
                  31
            else
              if i < 238 then
                if i < 237 then
                  29
                else
                  13
              else
                if i < 239 then
                  15
                else
                  11
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  10
                else
                  14
              else
                if i < 243 then
                  12
                else
                  28
            else
              if i < 246 then
                if i < 245 then
                  24
                else
                  26
              else
                if i < 247 then
                  18
                else
                  2
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  0
                else
                  1
              else
                if i < 251 then
                  5
                else
                  4
            else
              if i < 254 then
                if i < 253 then
                  20
                else
                  21
              else
                if i < 255 then
                  29
                else
                  if i < 256 then
                    25
                  else
                    9

private def bin0 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 44, 70, 90, 108, 142, 162, 188, 228, 248]
          else
            [1, 17, 47, 65, 93, 147, 163, 187, 205, 229, 249]
        else
          if i < 3 then
            [53, 69, 89, 107, 149, 189, 247]
          else
            [2, 18, 48, 66, 94, 148, 172, 192, 230]
      else
        if i < 6 then
          if i < 5 then
            [15, 45, 71, 85, 105, 141, 169, 199, 221, 251]
          else
            [16, 46, 64, 84, 138, 164, 186, 204, 250]
        else
          if i < 7 then
            [14, 50, 86, 106, 150, 170, 222]
          else
            [3, 49, 95, 137, 171, 223]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [21, 43, 91, 109, 157, 195]
          else
            [20, 92, 114, 130, 176, 194, 216, 256]
        else
          if i < 11 then
            [34, 54, 74, 88, 112, 158, 196, 218, 240]
          else
            [19, 55, 113, 129, 175, 193, 217, 239]
      else
        if i < 14 then
          if i < 13 then
            [28, 58, 72, 110, 140, 156, 180, 198, 220, 242]
          else
            [27, 59, 115, 139, 177, 215, 237]
        else
          if i < 15 then
            [35, 57, 73, 87, 111, 155, 179, 197, 219, 241]
          else
            [4, 36, 56, 136, 178, 214, 238]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [9, 23, 81, 103, 121, 143, 161, 209, 227]
          else
            [10, 24, 122, 146, 184, 206]
        else
          if i < 19 then
            [52, 68, 98, 120, 160, 190, 208, 232, 246]
          else
            [11, 39, 67, 97, 127, 173, 191, 207, 231]
      else
        if i < 22 then
          if i < 21 then
            [30, 62, 82, 104, 124, 152, 168, 200, 226, 252]
          else
            [25, 63, 83, 123, 165, 185, 203, 225, 253]
        else
          if i < 23 then
            [13, 31, 51, 125, 151, 167, 201, 233]
          else
            [12, 38, 96, 126, 166, 202, 224]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 22, 42, 80, 102, 118, 144, 182, 210, 244]
          else
            [41, 79, 131, 145, 183, 211, 255]
        else
          if i < 27 then
            [7, 33, 75, 99, 119, 159, 245]
          else
            [40, 78, 128, 174]
      else
        if i < 30 then
          if i < 29 then
            [29, 61, 101, 117, 133, 153, 181, 243]
          else
            [26, 60, 116, 132, 212, 236, 254]
        else
          if i < 31 then
            [6, 32, 76, 100, 134, 154, 234]
          else
            [5, 37, 77, 135, 213, 235]

private def mask1 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  12
                else
                  28
            else
              if i < 14 then
                if i < 13 then
                  29
                else
                  13
              else
                if i < 15 then
                  9
                else
                  25
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  17
                else
                  16
              else
                if i < 19 then
                  20
                else
                  4
            else
              if i < 22 then
                if i < 21 then
                  6
                else
                  2
              else
                if i < 23 then
                  18
                else
                  22
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  30
                else
                  28
              else
                if i < 27 then
                  24
                else
                  8
            else
              if i < 30 then
                if i < 29 then
                  0
                else
                  1
              else
                if i < 31 then
                  3
                else
                  7
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  23
                else
                  19
              else
                if i < 35 then
                  27
                else
                  26
            else
              if i < 38 then
                if i < 37 then
                  10
                else
                  11
              else
                if i < 39 then
                  9
                else
                  13
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  15
                else
                  14
              else
                if i < 43 then
                  12
                else
                  28
            else
              if i < 46 then
                if i < 45 then
                  29
                else
                  31
              else
                if i < 47 then
                  30
                else
                  22
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  20
                else
                  16
              else
                if i < 51 then
                  0
                else
                  4
            else
              if i < 54 then
                if i < 53 then
                  6
                else
                  14
              else
                if i < 55 then
                  15
                else
                  13
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  5
                else
                  21
              else
                if i < 59 then
                  23
                else
                  19
            else
              if i < 62 then
                if i < 61 then
                  27
                else
                  25
              else
                if i < 63 then
                  24
                else
                  16
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0
                else
                  8
              else
                if i < 67 then
                  12
                else
                  4
            else
              if i < 70 then
                if i < 69 then
                  20
                else
                  22
              else
                if i < 71 then
                  18
                else
                  2
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  10
                else
                  26
              else
                if i < 75 then
                  30
                else
                  14
            else
              if i < 78 then
                if i < 77 then
                  15
                else
                  31
              else
                if i < 79 then
                  27
                else
                  11
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  9
                else
                  25
              else
                if i < 83 then
                  29
                else
                  21
            else
              if i < 86 then
                if i < 85 then
                  17
                else
                  1
              else
                if i < 87 then
                  0
                else
                  16
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  24
                else
                  8
              else
                if i < 91 then
                  12
                else
                  4
            else
              if i < 94 then
                if i < 93 then
                  6
                else
                  7
              else
                if i < 95 then
                  23
                else
                  22
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  20
                else
                  28
              else
                if i < 99 then
                  29
                else
                  21
            else
              if i < 102 then
                if i < 101 then
                  17
                else
                  25
              else
                if i < 103 then
                  24
                else
                  26
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  18
                else
                  2
              else
                if i < 107 then
                  10
                else
                  14
            else
              if i < 110 then
                if i < 109 then
                  12
                else
                  4
              else
                if i < 111 then
                  0
                else
                  1
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  5
                else
                  21
              else
                if i < 115 then
                  29
                else
                  28
            else
              if i < 118 then
                if i < 117 then
                  20
                else
                  16
              else
                if i < 119 then
                  24
                else
                  25
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  17
                else
                  19
              else
                if i < 123 then
                  23
                else
                  31
            else
              if i < 126 then
                if i < 125 then
                  27
                else
                  11
              else
                if i < 127 then
                  3
                else
                  7
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  15
                else
                  14
              else
                if i < 131 then
                  12
                else
                  4
            else
              if i < 134 then
                if i < 133 then
                  6
                else
                  22
              else
                if i < 135 then
                  30
                else
                  26
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  18
                else
                  16
              else
                if i < 139 then
                  0
                else
                  1
            else
              if i < 142 then
                if i < 141 then
                  17
                else
                  25
              else
                if i < 143 then
                  9
                else
                  8
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  24
                else
                  28
              else
                if i < 147 then
                  29
                else
                  13
            else
              if i < 150 then
                if i < 149 then
                  12
                else
                  14
              else
                if i < 151 then
                  30
                else
                  31
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  27
                else
                  11
              else
                if i < 155 then
                  15
                else
                  7
            else
              if i < 158 then
                if i < 157 then
                  6
                else
                  2
              else
                if i < 159 then
                  0
                else
                  16
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  20
                else
                  21
              else
                if i < 163 then
                  23
                else
                  22
            else
              if i < 166 then
                if i < 165 then
                  18
                else
                  19
              else
                if i < 167 then
                  3
                else
                  1
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  9
                else
                  13
              else
                if i < 171 then
                  5
                else
                  4
            else
              if i < 174 then
                if i < 173 then
                  12
                else
                  8
              else
                if i < 175 then
                  24
                else
                  28
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  29
                else
                  21
              else
                if i < 179 then
                  23
                else
                  7
            else
              if i < 182 then
                if i < 181 then
                  6
                else
                  14
              else
                if i < 183 then
                  30
                else
                  26
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  27
                else
                  25
              else
                if i < 187 then
                  17
                else
                  1
            else
              if i < 190 then
                if i < 189 then
                  0
                else
                  2
              else
                if i < 191 then
                  3
                else
                  19
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  18
                else
                  22
              else
                if i < 195 then
                  20
                else
                  28
            else
              if i < 198 then
                if i < 197 then
                  12
                else
                  8
              else
                if i < 199 then
                  9
                else
                  11
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  15
                else
                  7
              else
                if i < 203 then
                  23
                else
                  21
            else
              if i < 206 then
                if i < 205 then
                  29
                else
                  13
              else
                if i < 207 then
                  5
                else
                  4
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  6
                else
                  14
              else
                if i < 211 then
                  30
                else
                  31
            else
              if i < 214 then
                if i < 213 then
                  27
                else
                  25
              else
                if i < 215 then
                  17
                else
                  19
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  3
                else
                  7
              else
                if i < 219 then
                  15
                else
                  13
            else
              if i < 222 then
                if i < 221 then
                  12
                else
                  28
              else
                if i < 223 then
                  20
                else
                  16
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  0
                else
                  8
              else
                if i < 227 then
                  10
                else
                  26
            else
              if i < 230 then
                if i < 229 then
                  18
                else
                  22
              else
                if i < 231 then
                  6
                else
                  14
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  30
                else
                  31
              else
                if i < 235 then
                  23
                else
                  21
            else
              if i < 238 then
                if i < 237 then
                  17
                else
                  25
              else
                if i < 239 then
                  24
                else
                  28
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  29
                else
                  13
              else
                if i < 243 then
                  12
                else
                  8
            else
              if i < 246 then
                if i < 245 then
                  9
                else
                  1
              else
                if i < 247 then
                  3
                else
                  2
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  0
                else
                  4
              else
                if i < 251 then
                  20
                else
                  28
            else
              if i < 254 then
                if i < 253 then
                  30
                else
                  22
              else
                if i < 255 then
                  18
                else
                  if i < 256 then
                    26
                  else
                    24

private def bin1 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 28, 50, 64, 86, 110, 138, 158, 188, 224, 248]
          else
            [1, 29, 85, 111, 139, 167, 187, 245]
        else
          if i < 3 then
            [21, 71, 105, 157, 189, 247]
          else
            [2, 30, 126, 166, 190, 216, 246]
      else
        if i < 6 then
          if i < 5 then
            [19, 51, 67, 91, 109, 131, 171, 207, 249]
          else
            [56, 112, 170, 206]
        else
          if i < 7 then
            [20, 52, 92, 132, 156, 180, 208, 230]
          else
            [3, 31, 93, 127, 155, 179, 201, 217]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 27, 65, 89, 143, 173, 197, 225, 243]
          else
            [14, 38, 80, 142, 168, 198, 244]
        else
          if i < 11 then
            [36, 72, 106, 226]
          else
            [37, 79, 125, 153, 199]
      else
        if i < 14 then
          if i < 13 then
            [10, 42, 66, 90, 108, 130, 148, 172, 196, 220, 242]
          else
            [13, 39, 55, 147, 169, 205, 219, 241]
        else
          if i < 15 then
            [41, 53, 75, 107, 129, 149, 181, 209, 231]
          else
            [4, 40, 54, 76, 128, 154, 200, 218]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [17, 49, 63, 87, 117, 137, 159, 223]
          else
            [16, 84, 100, 120, 140, 186, 214, 236]
        else
          if i < 19 then
            [22, 70, 104, 136, 164, 192, 228, 254]
          else
            [33, 59, 121, 165, 191, 215]
      else
        if i < 22 then
          if i < 21 then
            [18, 48, 68, 96, 116, 160, 194, 222, 250]
          else
            [57, 83, 99, 113, 161, 177, 203, 235]
        else
          if i < 23 then
            [23, 47, 69, 95, 133, 163, 193, 229, 253]
          else
            [32, 58, 94, 122, 162, 178, 202, 234]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 26, 62, 88, 102, 118, 144, 174, 238, 256]
          else
            [15, 61, 81, 101, 119, 141, 185, 213, 237]
        else
          if i < 27 then
            [7, 35, 73, 103, 135, 183, 227, 255]
          else
            [34, 60, 78, 124, 152, 184, 212]
      else
        if i < 30 then
          if i < 29 then
            [11, 25, 43, 97, 115, 145, 175, 195, 221, 239, 251]
          else
            [12, 44, 82, 98, 114, 146, 176, 204, 240]
        else
          if i < 31 then
            [6, 24, 46, 74, 134, 150, 182, 210, 232, 252]
          else
            [5, 45, 77, 123, 151, 211, 233]

private def mask2 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  9
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  27
                else
                  19
              else
                if i < 15 then
                  17
                else
                  25
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  29
                else
                  21
              else
                if i < 19 then
                  23
                else
                  22
            else
              if i < 22 then
                if i < 21 then
                  20
                else
                  16
              else
                if i < 23 then
                  18
                else
                  2
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0
                else
                  1
              else
                if i < 27 then
                  3
                else
                  7
            else
              if i < 30 then
                if i < 29 then
                  15
                else
                  13
              else
                if i < 31 then
                  5
                else
                  4
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  6
                else
                  14
              else
                if i < 35 then
                  10
                else
                  11
            else
              if i < 38 then
                if i < 37 then
                  27
                else
                  25
              else
                if i < 39 then
                  9
                else
                  8
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  0
                else
                  1
              else
                if i < 43 then
                  17
                else
                  21
            else
              if i < 46 then
                if i < 45 then
                  29
                else
                  31
              else
                if i < 47 then
                  30
                else
                  26
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  27
                else
                  19
              else
                if i < 51 then
                  23
                else
                  22
            else
              if i < 54 then
                if i < 53 then
                  20
                else
                  16
              else
                if i < 55 then
                  0
                else
                  2
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  3
                else
                  1
              else
                if i < 59 then
                  17
                else
                  25
            else
              if i < 62 then
                if i < 61 then
                  9
                else
                  11
              else
                if i < 63 then
                  15
                else
                  14
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  30
                else
                  26
              else
                if i < 67 then
                  27
                else
                  31
            else
              if i < 70 then
                if i < 69 then
                  29
                else
                  28
              else
                if i < 71 then
                  24
                else
                  8
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  10
                else
                  2
              else
                if i < 75 then
                  18
                else
                  16
            else
              if i < 78 then
                if i < 77 then
                  0
                else
                  1
              else
                if i < 79 then
                  3
                else
                  19
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  17
                else
                  25
              else
                if i < 83 then
                  27
                else
                  31
            else
              if i < 86 then
                if i < 85 then
                  15
                else
                  7
              else
                if i < 87 then
                  5
                else
                  13
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  12
                else
                  14
              else
                if i < 91 then
                  6
                else
                  2
            else
              if i < 94 then
                if i < 93 then
                  18
                else
                  16
              else
                if i < 95 then
                  24
                else
                  28
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  29
                else
                  21
              else
                if i < 99 then
                  17
                else
                  19
            else
              if i < 102 then
                if i < 101 then
                  3
                else
                  11
              else
                if i < 103 then
                  15
                else
                  31
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  30
                else
                  22
              else
                if i < 107 then
                  20
                else
                  4
            else
              if i < 110 then
                if i < 109 then
                  0
                else
                  1
              else
                if i < 111 then
                  5
                else
                  7
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  23
                else
                  21
              else
                if i < 115 then
                  29
                else
                  25
            else
              if i < 118 then
                if i < 117 then
                  9
                else
                  11
              else
                if i < 119 then
                  27
                else
                  19
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  17
                else
                  16
              else
                if i < 123 then
                  0
                else
                  1
            else
              if i < 126 then
                if i < 125 then
                  3
                else
                  2
              else
                if i < 127 then
                  18
                else
                  26
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  24
                else
                  8
              else
                if i < 131 then
                  10
                else
                  14
            else
              if i < 134 then
                if i < 133 then
                  30
                else
                  28
              else
                if i < 135 then
                  29
                else
                  13
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  12
                else
                  4
              else
                if i < 139 then
                  0
                else
                  16
            else
              if i < 142 then
                if i < 141 then
                  17
                else
                  21
              else
                if i < 143 then
                  5
                else
                  1
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  3
                else
                  19
              else
                if i < 147 then
                  18
                else
                  2
            else
              if i < 150 then
                if i < 149 then
                  6
                else
                  22
              else
                if i < 151 then
                  20
                else
                  28
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  30
                else
                  31
              else
                if i < 155 then
                  15
                else
                  7
            else
              if i < 158 then
                if i < 157 then
                  23
                else
                  21
              else
                if i < 159 then
                  29
                else
                  25
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  17
                else
                  16
              else
                if i < 163 then
                  24
                else
                  26
            else
              if i < 166 then
                if i < 165 then
                  27
                else
                  31
              else
                if i < 167 then
                  15
                else
                  13
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  9
                else
                  1
              else
                if i < 171 then
                  3
                else
                  19
            else
              if i < 174 then
                if i < 173 then
                  23
                else
                  7
              else
                if i < 175 then
                  6
                else
                  4
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  5
                else
                  21
              else
                if i < 179 then
                  20
                else
                  28
            else
              if i < 182 then
                if i < 181 then
                  29
                else
                  25
              else
                if i < 183 then
                  27
                else
                  31
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  30
                else
                  22
              else
                if i < 187 then
                  18
                else
                  26
            else
              if i < 190 then
                if i < 189 then
                  10
                else
                  8
              else
                if i < 191 then
                  24
                else
                  28
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  20
                else
                  21
              else
                if i < 195 then
                  23
                else
                  19
            else
              if i < 198 then
                if i < 197 then
                  27
                else
                  31
              else
                if i < 199 then
                  29
                else
                  13
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  15
                else
                  11
              else
                if i < 203 then
                  3
                else
                  7
            else
              if i < 206 then
                if i < 205 then
                  6
                else
                  4
              else
                if i < 207 then
                  12
                else
                  14
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  30
                else
                  26
              else
                if i < 211 then
                  10
                else
                  2
            else
              if i < 214 then
                if i < 213 then
                  0
                else
                  16
              else
                if i < 215 then
                  18
                else
                  22
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  20
                else
                  21
              else
                if i < 219 then
                  29
                else
                  28
            else
              if i < 222 then
                if i < 221 then
                  12
                else
                  8
              else
                if i < 223 then
                  9
                else
                  11
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  10
                else
                  14
              else
                if i < 227 then
                  30
                else
                  31
            else
              if i < 230 then
                if i < 229 then
                  23
                else
                  21
              else
                if i < 231 then
                  17
                else
                  25
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  29
                else
                  28
              else
                if i < 235 then
                  20
                else
                  16
            else
              if i < 238 then
                if i < 237 then
                  18
                else
                  26
              else
                if i < 239 then
                  10
                else
                  2
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  0
                else
                  8
              else
                if i < 243 then
                  12
                else
                  14
            else
              if i < 246 then
                if i < 245 then
                  6
                else
                  7
              else
                if i < 247 then
                  15
                else
                  13
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  9
                else
                  11
              else
                if i < 251 then
                  27
                else
                  19
            else
              if i < 254 then
                if i < 253 then
                  23
                else
                  31
              else
                if i < 255 then
                  29
                else
                  if i < 256 then
                    21
                  else
                    17

private def bin2 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 24, 40, 54, 76, 108, 122, 138, 212, 240]
          else
            [1, 25, 41, 57, 77, 109, 123, 143, 169]
        else
          if i < 3 then
            [23, 55, 73, 91, 125, 147, 211, 239]
          else
            [2, 26, 56, 78, 100, 124, 144, 170, 202]
      else
        if i < 6 then
          if i < 5 then
            [31, 107, 137, 175, 205]
          else
            [30, 86, 110, 142, 176]
        else
          if i < 7 then
            [32, 90, 148, 174, 204, 244]
          else
            [3, 27, 85, 111, 155, 173, 203, 245]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 39, 71, 129, 189, 221, 241]
          else
            [10, 38, 60, 116, 168, 222, 248]
        else
          if i < 11 then
            [34, 72, 130, 188, 210, 224, 238]
          else
            [11, 35, 61, 101, 117, 201, 223, 249]
      else
        if i < 14 then
          if i < 13 then
            [88, 136, 206, 220, 242]
          else
            [29, 87, 135, 167, 199, 247]
        else
          if i < 15 then
            [33, 63, 89, 131, 207, 225, 243]
          else
            [4, 28, 62, 84, 102, 154, 166, 200, 246]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [21, 53, 75, 93, 121, 139, 161, 213, 235]
          else
            [14, 42, 58, 80, 98, 120, 140, 160, 230, 256]
        else
          if i < 19 then
            [22, 74, 92, 126, 146, 186, 214, 236]
          else
            [13, 49, 79, 99, 119, 145, 171, 195, 251]
      else
        if i < 22 then
          if i < 21 then
            [20, 52, 106, 150, 178, 192, 216, 234]
          else
            [17, 43, 97, 113, 141, 157, 177, 193, 217, 229, 255]
        else
          if i < 23 then
            [19, 51, 105, 149, 185, 215]
          else
            [18, 50, 112, 156, 172, 194, 228, 252]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 70, 94, 128, 162, 190]
          else
            [15, 37, 59, 81, 115, 159, 181, 231]
        else
          if i < 27 then
            [7, 47, 65, 127, 163, 187, 209, 237]
          else
            [12, 36, 48, 66, 82, 118, 164, 182, 196, 250]
      else
        if i < 30 then
          if i < 29 then
            [69, 95, 133, 151, 179, 191, 219, 233]
          else
            [16, 44, 68, 96, 114, 134, 158, 180, 198, 218, 232, 254]
        else
          if i < 31 then
            [6, 46, 64, 104, 132, 152, 184, 208, 226]
          else
            [5, 45, 67, 83, 103, 153, 165, 183, 197, 227, 253]

private def mask3 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  29
                else
                  13
            else
              if i < 14 then
                if i < 13 then
                  5
                else
                  4
              else
                if i < 15 then
                  12
                else
                  8
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  9
                else
                  1
              else
                if i < 19 then
                  17
                else
                  21
            else
              if i < 22 then
                if i < 21 then
                  23
                else
                  19
              else
                if i < 23 then
                  3
                else
                  11
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  15
                else
                  14
              else
                if i < 27 then
                  10
                else
                  26
            else
              if i < 30 then
                if i < 29 then
                  24
                else
                  16
              else
                if i < 31 then
                  20
                else
                  22
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  6
                else
                  7
              else
                if i < 35 then
                  5
                else
                  1
            else
              if i < 38 then
                if i < 37 then
                  0
                else
                  4
              else
                if i < 39 then
                  12
                else
                  13
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  29
                else
                  28
              else
                if i < 43 then
                  24
                else
                  8
            else
              if i < 46 then
                if i < 45 then
                  10
                else
                  26
              else
                if i < 47 then
                  30
                else
                  31
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  27
                else
                  11
              else
                if i < 51 then
                  9
                else
                  25
            else
              if i < 54 then
                if i < 53 then
                  17
                else
                  16
              else
                if i < 55 then
                  18
                else
                  19
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  3
                else
                  7
              else
                if i < 59 then
                  23
                else
                  22
            else
              if i < 62 then
                if i < 61 then
                  6
                else
                  4
              else
                if i < 63 then
                  0
                else
                  1
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  9
                else
                  25
              else
                if i < 67 then
                  29
                else
                  21
            else
              if i < 70 then
                if i < 69 then
                  17
                else
                  16
              else
                if i < 71 then
                  20
                else
                  28
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  12
                else
                  14
              else
                if i < 75 then
                  15
                else
                  11
            else
              if i < 78 then
                if i < 77 then
                  3
                else
                  19
              else
                if i < 79 then
                  23
                else
                  7
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  6
                else
                  22
              else
                if i < 83 then
                  30
                else
                  28
            else
              if i < 86 then
                if i < 85 then
                  12
                else
                  13
              else
                if i < 87 then
                  9
                else
                  1
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  5
                else
                  4
              else
                if i < 91 then
                  20
                else
                  21
            else
              if i < 94 then
                if i < 93 then
                  23
                else
                  31
              else
                if i < 95 then
                  15
                else
                  14
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  10
                else
                  26
              else
                if i < 99 then
                  24
                else
                  8
            else
              if i < 102 then
                if i < 101 then
                  12
                else
                  13
              else
                if i < 103 then
                  5
                else
                  4
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0
                else
                  1
              else
                if i < 107 then
                  9
                else
                  25
            else
              if i < 110 then
                if i < 109 then
                  17
                else
                  21
              else
                if i < 111 then
                  20
                else
                  22
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  6
                else
                  14
              else
                if i < 115 then
                  15
                else
                  7
            else
              if i < 118 then
                if i < 117 then
                  3
                else
                  19
              else
                if i < 119 then
                  18
                else
                  16
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  24
                else
                  26
              else
                if i < 123 then
                  27
                else
                  31
            else
              if i < 126 then
                if i < 125 then
                  30
                else
                  28
              else
                if i < 127 then
                  12
                else
                  13
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  9
                else
                  1
              else
                if i < 131 then
                  0
                else
                  8
            else
              if i < 134 then
                if i < 133 then
                  10
                else
                  11
              else
                if i < 135 then
                  3
                else
                  2
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  18
                else
                  26
              else
                if i < 139 then
                  30
                else
                  31
            else
              if i < 142 then
                if i < 141 then
                  27
                else
                  25
              else
                if i < 143 then
                  9
                else
                  13
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  15
                else
                  7
              else
                if i < 147 then
                  5
                else
                  1
            else
              if i < 150 then
                if i < 149 then
                  17
                else
                  16
              else
                if i < 151 then
                  18
                else
                  2
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  10
                else
                  26
              else
                if i < 155 then
                  30
                else
                  14
            else
              if i < 158 then
                if i < 157 then
                  12
                else
                  13
              else
                if i < 159 then
                  29
                else
                  28
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  20
                else
                  4
              else
                if i < 163 then
                  0
                else
                  8
            else
              if i < 166 then
                if i < 165 then
                  9
                else
                  25
              else
                if i < 167 then
                  17
                else
                  21
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  23
                else
                  22
              else
                if i < 171 then
                  6
                else
                  14
            else
              if i < 174 then
                if i < 173 then
                  12
                else
                  13
              else
                if i < 175 then
                  15
                else
                  7
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  3
                else
                  1
              else
                if i < 179 then
                  5
                else
                  4
            else
              if i < 182 then
                if i < 181 then
                  20
                else
                  22
              else
                if i < 183 then
                  6
                else
                  2
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  0
                else
                  16
              else
                if i < 187 then
                  17
                else
                  25
            else
              if i < 190 then
                if i < 189 then
                  29
                else
                  28
              else
                if i < 191 then
                  12
                else
                  13
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  15
                else
                  14
              else
                if i < 195 then
                  30
                else
                  22
            else
              if i < 198 then
                if i < 197 then
                  20
                else
                  4
              else
                if i < 199 then
                  5
                else
                  1
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  3
                else
                  11
              else
                if i < 203 then
                  27
                else
                  25
            else
              if i < 206 then
                if i < 205 then
                  29
                else
                  21
              else
                if i < 207 then
                  17
                else
                  19
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  18
                else
                  2
              else
                if i < 211 then
                  6
                else
                  14
            else
              if i < 214 then
                if i < 213 then
                  12
                else
                  13
              else
                if i < 215 then
                  15
                else
                  7
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  3
                else
                  1
              else
                if i < 219 then
                  9
                else
                  11
            else
              if i < 222 then
                if i < 221 then
                  27
                else
                  25
              else
                if i < 223 then
                  17
                else
                  16
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  0
                else
                  4
              else
                if i < 227 then
                  5
                else
                  21
            else
              if i < 230 then
                if i < 229 then
                  20
                else
                  28
              else
                if i < 231 then
                  24
                else
                  26
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  10
                else
                  2
              else
                if i < 235 then
                  6
                else
                  22
            else
              if i < 238 then
                if i < 237 then
                  23
                else
                  31
              else
                if i < 239 then
                  30
                else
                  14
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  15
                else
                  13
              else
                if i < 243 then
                  9
                else
                  11
            else
              if i < 246 then
                if i < 245 then
                  3
                else
                  1
              else
                if i < 247 then
                  0
                else
                  16
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  18
                else
                  19
              else
                if i < 251 then
                  23
                else
                  22
            else
              if i < 254 then
                if i < 253 then
                  6
                else
                  14
              else
                if i < 255 then
                  10
                else
                  if i < 256 then
                    26
                  else
                    30

private def bin3 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 36, 62, 104, 130, 162, 184, 224, 246]
          else
            [1, 17, 35, 63, 87, 105, 129, 147, 177, 199, 217, 245]
        else
          if i < 3 then
            [135, 151, 183, 209, 233]
          else
            [2, 22, 56, 76, 116, 134, 176, 200, 216, 244]
      else
        if i < 6 then
          if i < 5 then
            [13, 37, 61, 89, 103, 161, 179, 197, 225]
          else
            [12, 34, 88, 102, 146, 178, 198, 226]
        else
          if i < 7 then
            [32, 60, 80, 112, 170, 182, 210, 234, 252]
          else
            [3, 33, 57, 79, 115, 145, 175, 215]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [15, 43, 99, 131, 163]
          else
            [16, 50, 64, 86, 106, 128, 142, 164, 218, 242]
        else
          if i < 11 then
            [26, 44, 96, 132, 152, 232, 254]
          else
            [23, 49, 75, 133, 201, 219, 243]
      else
        if i < 14 then
          if i < 13 then
            [14, 38, 72, 84, 100, 126, 156, 172, 190, 212]
          else
            [11, 39, 85, 101, 127, 143, 157, 173, 191, 213, 241]
        else
          if i < 15 then
            [25, 73, 95, 113, 155, 171, 193, 211, 239, 253]
          else
            [4, 24, 74, 94, 114, 144, 174, 192, 214, 240]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [29, 53, 69, 119, 149, 185, 223, 247]
          else
            [18, 52, 68, 108, 148, 166, 186, 206, 222]
        else
          if i < 19 then
            [54, 118, 136, 150, 208, 248]
          else
            [21, 55, 77, 117, 207, 249]
      else
        if i < 22 then
          if i < 21 then
            [30, 70, 90, 110, 160, 180, 196, 228]
          else
            [19, 67, 91, 109, 167, 205, 227]
        else
          if i < 23 then
            [31, 59, 81, 111, 169, 181, 195, 235, 251]
          else
            [20, 58, 78, 92, 168, 236, 250]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 28, 42, 98, 120, 230]
          else
            [9, 51, 65, 107, 141, 165, 187, 203, 221]
        else
          if i < 27 then
            [7, 27, 45, 97, 121, 137, 153, 231, 255]
          else
            [48, 122, 140, 202, 220]
      else
        if i < 30 then
          if i < 29 then
            [41, 71, 83, 125, 159, 189, 229]
          else
            [10, 40, 66, 158, 188, 204]
        else
          if i < 31 then
            [6, 46, 82, 124, 138, 154, 194, 238, 256]
          else
            [5, 47, 93, 123, 139, 237]

private def mask4 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  29
                else
                  13
            else
              if i < 14 then
                if i < 13 then
                  9
                else
                  8
              else
                if i < 15 then
                  12
                else
                  28
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  20
                else
                  16
              else
                if i < 19 then
                  17
                else
                  21
            else
              if i < 22 then
                if i < 21 then
                  23
                else
                  22
              else
                if i < 23 then
                  18
                else
                  2
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  10
                else
                  14
              else
                if i < 27 then
                  6
                else
                  4
            else
              if i < 30 then
                if i < 29 then
                  5
                else
                  1
              else
                if i < 31 then
                  3
                else
                  19
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  27
                else
                  11
              else
                if i < 35 then
                  15
                else
                  13
            else
              if i < 38 then
                if i < 37 then
                  9
                else
                  25
              else
                if i < 39 then
                  17
                else
                  16
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  24
                else
                  8
              else
                if i < 43 then
                  10
                else
                  14
            else
              if i < 46 then
                if i < 45 then
                  30
                else
                  31
              else
                if i < 47 then
                  29
                else
                  28
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  20
                else
                  22
              else
                if i < 51 then
                  23
                else
                  19
            else
              if i < 54 then
                if i < 53 then
                  3
                else
                  2
              else
                if i < 55 then
                  0
                else
                  4
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  6
                else
                  7
              else
                if i < 59 then
                  5
                else
                  21
            else
              if i < 62 then
                if i < 61 then
                  17
                else
                  25
              else
                if i < 63 then
                  9
                else
                  13
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  29
                else
                  28
              else
                if i < 67 then
                  24
                else
                  8
            else
              if i < 70 then
                if i < 69 then
                  12
                else
                  14
              else
                if i < 71 then
                  30
                else
                  26
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  27
                else
                  19
              else
                if i < 75 then
                  17
                else
                  21
            else
              if i < 78 then
                if i < 77 then
                  20
                else
                  16
              else
                if i < 79 then
                  0
                else
                  1
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  3
                else
                  11
              else
                if i < 83 then
                  15
                else
                  13
            else
              if i < 86 then
                if i < 85 then
                  5
                else
                  4
              else
                if i < 87 then
                  12
                else
                  14
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  6
                else
                  7
              else
                if i < 91 then
                  23
                else
                  19
            else
              if i < 94 then
                if i < 93 then
                  18
                else
                  2
              else
                if i < 95 then
                  10
                else
                  8
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  24
                else
                  25
              else
                if i < 99 then
                  27
                else
                  26
            else
              if i < 102 then
                if i < 101 then
                  30
                else
                  22
              else
                if i < 103 then
                  23
                else
                  31
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  29
                else
                  28
              else
                if i < 107 then
                  20
                else
                  4
            else
              if i < 110 then
                if i < 109 then
                  5
                else
                  13
              else
                if i < 111 then
                  9
                else
                  1
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  17
                else
                  19
              else
                if i < 115 then
                  18
                else
                  2
            else
              if i < 118 then
                if i < 117 then
                  3
                else
                  7
              else
                if i < 119 then
                  23
                else
                  21
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  29
                else
                  28
              else
                if i < 123 then
                  30
                else
                  22
            else
              if i < 126 then
                if i < 125 then
                  6
                else
                  4
              else
                if i < 127 then
                  5
                else
                  13
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  9
                else
                  11
              else
                if i < 131 then
                  27
                else
                  26
            else
              if i < 134 then
                if i < 133 then
                  18
                else
                  2
              else
                if i < 135 then
                  3
                else
                  1
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  0
                else
                  8
              else
                if i < 139 then
                  24
                else
                  25
            else
              if i < 142 then
                if i < 141 then
                  29
                else
                  31
              else
                if i < 143 then
                  23
                else
                  7
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  15
                else
                  14
              else
                if i < 147 then
                  10
                else
                  11
            else
              if i < 150 then
                if i < 149 then
                  27
                else
                  26
              else
                if i < 151 then
                  30
                else
                  28
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  12
                else
                  4
              else
                if i < 155 then
                  5
                else
                  21
            else
              if i < 158 then
                if i < 157 then
                  17
                else
                  16
              else
                if i < 159 then
                  20
                else
                  22
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  18
                else
                  2
              else
                if i < 163 then
                  3
                else
                  1
            else
              if i < 166 then
                if i < 165 then
                  0
                else
                  8
              else
                if i < 167 then
                  24
                else
                  28
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  12
                else
                  13
              else
                if i < 171 then
                  9
                else
                  11
            else
              if i < 174 then
                if i < 173 then
                  15
                else
                  7
              else
                if i < 175 then
                  3
                else
                  2
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  10
                else
                  8
              else
                if i < 179 then
                  24
                else
                  25
            else
              if i < 182 then
                if i < 181 then
                  17
                else
                  1
              else
                if i < 183 then
                  0
                else
                  16
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  18
                else
                  19
              else
                if i < 187 then
                  27
                else
                  11
            else
              if i < 190 then
                if i < 189 then
                  15
                else
                  13
              else
                if i < 191 then
                  29
                else
                  21
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  23
                else
                  22
              else
                if i < 195 then
                  20
                else
                  4
            else
              if i < 198 then
                if i < 197 then
                  5
                else
                  1
              else
                if i < 199 then
                  17
                else
                  16
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  24
                else
                  25
              else
                if i < 203 then
                  27
                else
                  19
            else
              if i < 206 then
                if i < 205 then
                  18
                else
                  26
              else
                if i < 207 then
                  30
                else
                  28
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  29
                else
                  13
              else
                if i < 211 then
                  15
                else
                  14
            else
              if i < 214 then
                if i < 213 then
                  6
                else
                  4
              else
                if i < 215 then
                  20
                else
                  16
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  17
                else
                  21
              else
                if i < 219 then
                  5
                else
                  1
            else
              if i < 222 then
                if i < 221 then
                  3
                else
                  2
              else
                if i < 223 then
                  0
                else
                  8
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  24
                else
                  28
              else
                if i < 227 then
                  30
                else
                  26
            else
              if i < 230 then
                if i < 229 then
                  18
                else
                  22
              else
                if i < 231 then
                  6
                else
                  7
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  3
                else
                  2
              else
                if i < 235 then
                  0
                else
                  4
            else
              if i < 238 then
                if i < 237 then
                  20
                else
                  16
              else
                if i < 239 then
                  17
                else
                  19
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  27
                else
                  25
              else
                if i < 243 then
                  9
                else
                  13
            else
              if i < 246 then
                if i < 245 then
                  5
                else
                  21
              else
                if i < 247 then
                  29
                else
                  28
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  20
                else
                  16
              else
                if i < 251 then
                  18
                else
                  2
            else
              if i < 254 then
                if i < 253 then
                  6
                else
                  22
              else
                if i < 255 then
                  30
                else
                  if i < 256 then
                    14
                  else
                    10

private def bin4 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 54, 78, 136, 164, 182, 222, 234]
          else
            [1, 29, 79, 111, 135, 163, 181, 197, 219]
        else
          if i < 3 then
            [23, 53, 93, 115, 133, 161, 175, 221, 233, 251]
          else
            [2, 30, 52, 80, 116, 134, 162, 174, 220, 232]
      else
        if i < 6 then
          if i < 5 then
            [27, 55, 85, 107, 125, 153, 195, 213, 235]
          else
            [28, 58, 84, 108, 126, 154, 196, 218, 244]
        else
          if i < 7 then
            [26, 56, 88, 124, 212, 230, 252]
          else
            [3, 57, 89, 117, 143, 173, 231]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [13, 41, 67, 95, 137, 165, 177, 223]
          else
            [12, 36, 62, 110, 128, 170, 242]
        else
          if i < 11 then
            [24, 42, 94, 146, 176, 256]
          else
            [33, 81, 129, 147, 171, 187]
      else
        if i < 14 then
          if i < 13 then
            [14, 68, 86, 152, 168]
          else
            [11, 35, 63, 83, 109, 127, 169, 189, 209, 243]
        else
          if i < 15 then
            [25, 43, 69, 87, 145, 211, 255]
          else
            [4, 34, 82, 144, 172, 188, 210]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [17, 39, 77, 157, 183, 199, 215, 237, 249]
          else
            [18, 38, 60, 74, 112, 156, 180, 198, 216, 238]
        else
          if i < 19 then
            [22, 92, 114, 132, 160, 184, 204, 228, 250]
          else
            [31, 51, 73, 91, 113, 185, 203, 239]
      else
        if i < 22 then
          if i < 21 then
            [16, 48, 76, 106, 158, 194, 214, 236, 248]
          else
            [19, 59, 75, 119, 155, 191, 217, 245]
        else
          if i < 23 then
            [21, 49, 101, 123, 159, 193, 229, 253]
          else
            [20, 50, 90, 102, 118, 142, 192]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 40, 66, 96, 138, 166, 178, 200, 224]
          else
            [9, 37, 61, 97, 139, 179, 201, 241]
        else
          if i < 27 then
            [7, 71, 99, 131, 149, 205, 227]
          else
            [32, 72, 98, 130, 148, 186, 202, 240]
      else
        if i < 30 then
          if i < 29 then
            [15, 47, 65, 105, 121, 151, 167, 207, 225, 247]
          else
            [10, 46, 64, 104, 120, 140, 190, 208, 246]
        else
          if i < 31 then
            [6, 44, 70, 100, 122, 150, 206, 226, 254]
          else
            [5, 45, 103, 141]

private def mask5 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  10
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  27
                else
                  19
              else
                if i < 15 then
                  18
                else
                  16
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  17
                else
                  21
              else
                if i < 19 then
                  5
                else
                  4
            else
              if i < 22 then
                if i < 21 then
                  20
                else
                  28
              else
                if i < 23 then
                  12
                else
                  14
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  6
                else
                  7
              else
                if i < 27 then
                  3
                else
                  1
            else
              if i < 30 then
                if i < 29 then
                  0
                else
                  2
              else
                if i < 31 then
                  10
                else
                  8
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  9
                else
                  13
              else
                if i < 35 then
                  29
                else
                  25
            else
              if i < 38 then
                if i < 37 then
                  17
                else
                  21
              else
                if i < 39 then
                  23
                else
                  19
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  18
                else
                  2
              else
                if i < 43 then
                  10
                else
                  26
            else
              if i < 46 then
                if i < 45 then
                  24
                else
                  16
              else
                if i < 47 then
                  20
                else
                  22
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  6
                else
                  7
              else
                if i < 51 then
                  15
                else
                  31
            else
              if i < 54 then
                if i < 53 then
                  23
                else
                  21
              else
                if i < 55 then
                  5
                else
                  4
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  12
                else
                  8
              else
                if i < 59 then
                  0
                else
                  1
            else
              if i < 62 then
                if i < 61 then
                  3
                else
                  19
              else
                if i < 63 then
                  17
                else
                  25
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  24
                else
                  28
              else
                if i < 67 then
                  29
                else
                  31
            else
              if i < 70 then
                if i < 69 then
                  15
                else
                  7
              else
                if i < 71 then
                  6
                else
                  22
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  18
                else
                  16
              else
                if i < 75 then
                  20
                else
                  4
            else
              if i < 78 then
                if i < 77 then
                  5
                else
                  21
              else
                if i < 79 then
                  17
                else
                  25
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  9
                else
                  8
              else
                if i < 83 then
                  10
                else
                  2
            else
              if i < 86 then
                if i < 85 then
                  0
                else
                  1
              else
                if i < 87 then
                  3
                else
                  19
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  18
                else
                  16
              else
                if i < 91 then
                  20
                else
                  22
            else
              if i < 94 then
                if i < 93 then
                  6
                else
                  7
              else
                if i < 95 then
                  23
                else
                  21
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  17
                else
                  25
              else
                if i < 99 then
                  29
                else
                  31
            else
              if i < 102 then
                if i < 101 then
                  30
                else
                  28
              else
                if i < 103 then
                  24
                else
                  8
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0
                else
                  4
              else
                if i < 107 then
                  5
                else
                  1
            else
              if i < 110 then
                if i < 109 then
                  9
                else
                  11
              else
                if i < 111 then
                  15
                else
                  14
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  6
                else
                  22
              else
                if i < 115 then
                  23
                else
                  19
            else
              if i < 118 then
                if i < 117 then
                  18
                else
                  2
              else
                if i < 119 then
                  10
                else
                  26
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  30
                else
                  31
              else
                if i < 123 then
                  29
                else
                  13
            else
              if i < 126 then
                if i < 125 then
                  5
                else
                  1
              else
                if i < 127 then
                  0
                else
                  16
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  20
                else
                  4
              else
                if i < 131 then
                  12
                else
                  28
            else
              if i < 134 then
                if i < 133 then
                  24
                else
                  8
              else
                if i < 135 then
                  9
                else
                  25
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  27
                else
                  31
              else
                if i < 139 then
                  30
                else
                  26
            else
              if i < 142 then
                if i < 141 then
                  10
                else
                  2
              else
                if i < 143 then
                  6
                else
                  4
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  5
                else
                  13
              else
                if i < 147 then
                  12
                else
                  8
            else
              if i < 150 then
                if i < 149 then
                  9
                else
                  1
              else
                if i < 151 then
                  3
                else
                  19
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  23
                else
                  7
              else
                if i < 155 then
                  15
                else
                  11
            else
              if i < 158 then
                if i < 157 then
                  27
                else
                  26
              else
                if i < 159 then
                  10
                else
                  2
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  0
                else
                  16
              else
                if i < 163 then
                  24
                else
                  25
            else
              if i < 166 then
                if i < 165 then
                  17
                else
                  1
              else
                if i < 167 then
                  5
                else
                  7
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  23
                else
                  21
              else
                if i < 171 then
                  29
                else
                  31
            else
              if i < 174 then
                if i < 173 then
                  15
                else
                  13
              else
                if i < 175 then
                  12
                else
                  28
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  30
                else
                  14
              else
                if i < 179 then
                  6
                else
                  22
            else
              if i < 182 then
                if i < 181 then
                  18
                else
                  16
              else
                if i < 183 then
                  0
                else
                  1
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  3
                else
                  7
              else
                if i < 187 then
                  23
                else
                  21
            else
              if i < 190 then
                if i < 189 then
                  29
                else
                  13
              else
                if i < 191 then
                  15
                else
                  14
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  12
                else
                  28
              else
                if i < 195 then
                  30
                else
                  31
            else
              if i < 198 then
                if i < 197 then
                  27
                else
                  11
              else
                if i < 199 then
                  9
                else
                  25
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  17
                else
                  16
              else
                if i < 203 then
                  24
                else
                  26
            else
              if i < 206 then
                if i < 205 then
                  18
                else
                  19
              else
                if i < 207 then
                  23
                else
                  7
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  6
                else
                  2
              else
                if i < 211 then
                  0
                else
                  8
            else
              if i < 214 then
                if i < 213 then
                  12
                else
                  13
              else
                if i < 215 then
                  9
                else
                  11
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  3
                else
                  1
              else
                if i < 219 then
                  5
                else
                  21
            else
              if i < 222 then
                if i < 221 then
                  29
                else
                  31
              else
                if i < 223 then
                  27
                else
                  25
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  17
                else
                  16
              else
                if i < 227 then
                  20
                else
                  28
            else
              if i < 230 then
                if i < 229 then
                  30
                else
                  26
              else
                if i < 231 then
                  18
                else
                  19
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  23
                else
                  22
              else
                if i < 235 then
                  6
                else
                  7
            else
              if i < 238 then
                if i < 237 then
                  15
                else
                  14
              else
                if i < 239 then
                  10
                else
                  2
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  0
                else
                  8
              else
                if i < 243 then
                  24
                else
                  28
            else
              if i < 246 then
                if i < 245 then
                  29
                else
                  31
              else
                if i < 247 then
                  30
                else
                  26
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  27
                else
                  25
              else
                if i < 251 then
                  9
                else
                  1
            else
              if i < 254 then
                if i < 253 then
                  5
                else
                  4
              else
                if i < 255 then
                  20
                else
                  if i < 256 then
                    22
                  else
                    18

private def bin5 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 28, 58, 84, 104, 126, 160, 182, 210, 240]
          else
            [1, 27, 59, 85, 107, 125, 149, 165, 183, 217, 251]
        else
          if i < 3 then
            [29, 41, 83, 117, 141, 159, 209, 239]
          else
            [2, 26, 60, 86, 150, 184, 216]
      else
        if i < 6 then
          if i < 5 then
            [19, 55, 75, 105, 129, 143, 253]
          else
            [18, 54, 76, 106, 124, 144, 166, 218, 252]
        else
          if i < 7 then
            [24, 48, 70, 92, 112, 142, 178, 208, 234]
          else
            [3, 25, 49, 69, 93, 153, 167, 185, 207, 235]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 31, 57, 81, 103, 133, 147, 211, 241]
          else
            [32, 80, 108, 134, 148, 198, 214, 250]
        else
          if i < 11 then
            [10, 30, 42, 82, 118, 140, 158, 238]
          else
            [11, 109, 155, 197, 215]
      else
        if i < 14 then
          if i < 13 then
            [22, 56, 130, 146, 174, 192, 212]
          else
            [33, 123, 145, 173, 189, 213]
        else
          if i < 15 then
            [23, 111, 177, 191, 237]
          else
            [4, 50, 68, 110, 154, 172, 190, 236]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [15, 45, 73, 89, 127, 161, 181, 201, 225]
          else
            [16, 36, 62, 78, 96, 164, 200, 224]
        else
          if i < 19 then
            [14, 40, 72, 88, 116, 180, 204, 230, 256]
          else
            [13, 39, 61, 87, 115, 151, 205, 231]
      else
        if i < 22 then
          if i < 21 then
            [20, 46, 74, 90, 128, 226, 254]
          else
            [17, 37, 53, 77, 95, 169, 187, 219]
        else
          if i < 23 then
            [47, 71, 91, 113, 179, 233, 255]
          else
            [38, 52, 94, 114, 152, 168, 186, 206, 232]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 44, 64, 102, 132, 162, 202, 242]
          else
            [35, 63, 79, 97, 135, 163, 199, 223, 249]
        else
          if i < 27 then
            [7, 43, 119, 139, 157, 203, 229, 247]
          else
            [12, 136, 156, 196, 222, 248]
      else
        if i < 30 then
          if i < 29 then
            [21, 65, 101, 131, 175, 193, 227, 243]
          else
            [34, 66, 98, 122, 170, 188, 220, 244]
        else
          if i < 31 then
            [6, 100, 120, 138, 176, 194, 228, 246]
          else
            [5, 51, 67, 99, 121, 137, 171, 195, 221, 245]

private def mask6 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  27
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  9
                else
                  8
              else
                if i < 15 then
                  12
                else
                  4
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  6
                else
                  2
              else
                if i < 19 then
                  3
                else
                  19
            else
              if i < 22 then
                if i < 21 then
                  17
                else
                  16
              else
                if i < 23 then
                  18
                else
                  26
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  10
                else
                  14
              else
                if i < 27 then
                  12
                else
                  8
            else
              if i < 30 then
                if i < 29 then
                  24
                else
                  28
              else
                if i < 31 then
                  20
                else
                  22
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  6
                else
                  4
              else
                if i < 35 then
                  5
                else
                  7
            else
              if i < 38 then
                if i < 37 then
                  23
                else
                  31
              else
                if i < 39 then
                  30
                else
                  26
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  27
                else
                  25
              else
                if i < 43 then
                  17
                else
                  19
            else
              if i < 46 then
                if i < 45 then
                  18
                else
                  16
              else
                if i < 47 then
                  24
                else
                  8
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  0
                else
                  2
              else
                if i < 51 then
                  6
                else
                  4
            else
              if i < 54 then
                if i < 53 then
                  20
                else
                  21
              else
                if i < 55 then
                  5
                else
                  13
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  29
                else
                  28
              else
                if i < 59 then
                  30
                else
                  14
            else
              if i < 62 then
                if i < 61 then
                  10
                else
                  11
              else
                if i < 63 then
                  9
                else
                  1
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0
                else
                  8
              else
                if i < 67 then
                  24
                else
                  26
            else
              if i < 70 then
                if i < 69 then
                  18
                else
                  16
              else
                if i < 71 then
                  20
                else
                  22
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  30
                else
                  28
              else
                if i < 75 then
                  29
                else
                  31
            else
              if i < 78 then
                if i < 77 then
                  27
                else
                  11
              else
                if i < 79 then
                  9
                else
                  13
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  12
                else
                  4
              else
                if i < 83 then
                  6
                else
                  2
            else
              if i < 86 then
                if i < 85 then
                  0
                else
                  1
              else
                if i < 87 then
                  17
                else
                  21
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  5
                else
                  7
              else
                if i < 91 then
                  15
                else
                  11
            else
              if i < 94 then
                if i < 93 then
                  9
                else
                  13
              else
                if i < 95 then
                  29
                else
                  25
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  24
                else
                  26
              else
                if i < 99 then
                  18
                else
                  2
            else
              if i < 102 then
                if i < 101 then
                  6
                else
                  14
              else
                if i < 103 then
                  10
                else
                  8
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0
                else
                  4
              else
                if i < 107 then
                  20
                else
                  16
            else
              if i < 110 then
                if i < 109 then
                  17
                else
                  1
              else
                if i < 111 then
                  3
                else
                  7
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  15
                else
                  14
              else
                if i < 115 then
                  6
                else
                  2
            else
              if i < 118 then
                if i < 117 then
                  18
                else
                  19
              else
                if i < 119 then
                  23
                else
                  21
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  29
                else
                  13
              else
                if i < 123 then
                  12
                else
                  28
            else
              if i < 126 then
                if i < 125 then
                  30
                else
                  22
              else
                if i < 127 then
                  20
                else
                  16
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  17
                else
                  1
              else
                if i < 131 then
                  3
                else
                  7
            else
              if i < 134 then
                if i < 133 then
                  5
                else
                  4
              else
                if i < 135 then
                  6
                else
                  14
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  15
                else
                  11
              else
                if i < 139 then
                  27
                else
                  26
            else
              if i < 142 then
                if i < 141 then
                  10
                else
                  2
              else
                if i < 143 then
                  18
                else
                  16
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  24
                else
                  8
              else
                if i < 147 then
                  9
                else
                  1
            else
              if i < 150 then
                if i < 149 then
                  17
                else
                  19
              else
                if i < 151 then
                  3
                else
                  7
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  5
                else
                  21
              else
                if i < 155 then
                  20
                else
                  22
            else
              if i < 158 then
                if i < 157 then
                  6
                else
                  4
              else
                if i < 159 then
                  0
                else
                  8
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  10
                else
                  14
              else
                if i < 163 then
                  12
                else
                  13
            else
              if i < 166 then
                if i < 165 then
                  9
                else
                  11
              else
                if i < 167 then
                  3
                else
                  1
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  5
                else
                  21
              else
                if i < 171 then
                  17
                else
                  16
            else
              if i < 174 then
                if i < 173 then
                  18
                else
                  2
              else
                if i < 175 then
                  0
                else
                  8
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  12
                else
                  28
              else
                if i < 179 then
                  29
                else
                  25
            else
              if i < 182 then
                if i < 181 then
                  24
                else
                  26
              else
                if i < 183 then
                  27
                else
                  31
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  23
                else
                  22
              else
                if i < 187 then
                  18
                else
                  16
            else
              if i < 190 then
                if i < 189 then
                  17
                else
                  21
              else
                if i < 191 then
                  20
                else
                  4
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  0
                else
                  1
              else
                if i < 195 then
                  3
                else
                  19
            else
              if i < 198 then
                if i < 197 then
                  27
                else
                  11
              else
                if i < 199 then
                  15
                else
                  13
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  12
                else
                  14
              else
                if i < 203 then
                  30
                else
                  28
            else
              if i < 206 then
                if i < 205 then
                  24
                else
                  8
              else
                if i < 207 then
                  10
                else
                  26
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  18
                else
                  19
              else
                if i < 211 then
                  3
                else
                  2
            else
              if i < 214 then
                if i < 213 then
                  0
                else
                  16
              else
                if i < 215 then
                  17
                else
                  1
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  9
                else
                  25
              else
                if i < 219 then
                  29
                else
                  13
            else
              if i < 222 then
                if i < 221 then
                  5
                else
                  21
              else
                if i < 223 then
                  20
                else
                  22
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  30
                else
                  14
              else
                if i < 227 then
                  6
                else
                  4
            else
              if i < 230 then
                if i < 229 then
                  0
                else
                  8
              else
                if i < 231 then
                  10
                else
                  11
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  3
                else
                  1
              else
                if i < 235 then
                  17
                else
                  19
            else
              if i < 238 then
                if i < 237 then
                  27
                else
                  26
              else
                if i < 239 then
                  18
                else
                  2
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  6
                else
                  4
              else
                if i < 243 then
                  0
                else
                  16
            else
              if i < 246 then
                if i < 245 then
                  24
                else
                  28
              else
                if i < 247 then
                  29
                else
                  13
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  15
                else
                  7
              else
                if i < 251 then
                  3
                else
                  1
            else
              if i < 254 then
                if i < 253 then
                  17
                else
                  25
              else
                if i < 255 then
                  27
                else
                  if i < 256 then
                    11
                  else
                    9

private def bin6 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 48, 64, 84, 104, 158, 174, 192, 212, 228, 242]
          else
            [1, 63, 85, 109, 129, 147, 167, 193, 215, 233, 251]
        else
          if i < 3 then
            [17, 49, 83, 99, 115, 141, 173, 211, 239]
          else
            [2, 18, 110, 130, 150, 166, 194, 210, 232, 250]
      else
        if i < 6 then
          if i < 5 then
            [15, 33, 51, 81, 105, 133, 157, 191, 227, 241]
          else
            [34, 54, 88, 132, 152, 168, 220]
        else
          if i < 7 then
            [16, 32, 50, 82, 100, 114, 134, 156, 226, 240]
          else
            [3, 35, 89, 111, 131, 151, 249]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [13, 27, 47, 65, 103, 145, 159, 175, 205, 229]
          else
            [12, 62, 78, 92, 146, 164, 216, 256]
        else
          if i < 11 then
            [24, 60, 102, 140, 160, 206, 230]
          else
            [11, 61, 77, 91, 137, 165, 197, 231, 255]
      else
        if i < 14 then
          if i < 13 then
            [14, 26, 80, 122, 162, 176, 200]
          else
            [55, 79, 93, 121, 163, 199, 219, 247]
        else
          if i < 15 then
            [25, 59, 101, 113, 135, 161, 201, 225]
          else
            [4, 90, 112, 136, 198, 248]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [21, 45, 69, 107, 127, 143, 171, 187, 213, 243]
          else
            [20, 42, 86, 108, 128, 148, 170, 188, 214, 234, 252]
        else
          if i < 19 then
            [22, 44, 68, 98, 116, 142, 172, 186, 208, 238]
          else
            [19, 43, 117, 149, 195, 209, 235]
      else
        if i < 22 then
          if i < 21 then
            [30, 52, 70, 106, 126, 154, 190, 222]
          else
            [53, 87, 119, 153, 169, 189, 221]
        else
          if i < 23 then
            [31, 71, 125, 155, 185, 223]
          else
            [36, 118, 184]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 28, 46, 66, 96, 144, 180, 204, 244]
          else
            [9, 41, 95, 179, 217, 253]
        else
          if i < 27 then
            [7, 23, 39, 67, 97, 139, 181, 207, 237]
          else
            [10, 40, 76, 138, 182, 196, 236, 254]
      else
        if i < 30 then
          if i < 29 then
            [29, 57, 73, 123, 177, 203, 245]
          else
            [56, 74, 94, 120, 178, 218, 246]
        else
          if i < 31 then
            [6, 38, 58, 72, 124, 202, 224]
          else
            [5, 37, 75, 183]

private def mask7 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  17
                else
                  19
            else
              if i < 14 then
                if i < 13 then
                  18
                else
                  2
              else
                if i < 15 then
                  0
                else
                  4
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  12
                else
                  14
              else
                if i < 19 then
                  10
                else
                  8
            else
              if i < 22 then
                if i < 21 then
                  9
                else
                  13
              else
                if i < 23 then
                  15
                else
                  7
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  3
                else
                  1
              else
                if i < 27 then
                  5
                else
                  21
            else
              if i < 30 then
                if i < 29 then
                  20
                else
                  22
              else
                if i < 31 then
                  30
                else
                  28
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  12
                else
                  14
              else
                if i < 35 then
                  15
                else
                  11
            else
              if i < 38 then
                if i < 37 then
                  27
                else
                  26
              else
                if i < 39 then
                  24
                else
                  25
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  9
                else
                  8
              else
                if i < 43 then
                  0
                else
                  2
            else
              if i < 46 then
                if i < 45 then
                  3
                else
                  1
              else
                if i < 47 then
                  17
                else
                  19
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  23
                else
                  31
              else
                if i < 51 then
                  29
                else
                  21
            else
              if i < 54 then
                if i < 53 then
                  20
                else
                  28
              else
                if i < 55 then
                  12
                else
                  14
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  6
                else
                  2
              else
                if i < 59 then
                  18
                else
                  26
            else
              if i < 62 then
                if i < 61 then
                  24
                else
                  25
              else
                if i < 63 then
                  9
                else
                  1
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0
                else
                  4
              else
                if i < 67 then
                  20
                else
                  16
            else
              if i < 70 then
                if i < 69 then
                  17
                else
                  19
              else
                if i < 71 then
                  27
                else
                  31
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  29
                else
                  13
              else
                if i < 75 then
                  5
                else
                  7
            else
              if i < 78 then
                if i < 77 then
                  3
                else
                  1
              else
                if i < 79 then
                  0
                else
                  2
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  6
                else
                  22
              else
                if i < 83 then
                  30
                else
                  14
            else
              if i < 86 then
                if i < 85 then
                  10
                else
                  11
              else
                if i < 87 then
                  9
                else
                  25
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  17
                else
                  16
              else
                if i < 91 then
                  20
                else
                  28
            else
              if i < 94 then
                if i < 93 then
                  29
                else
                  21
              else
                if i < 95 then
                  23
                else
                  31
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  27
                else
                  26
              else
                if i < 99 then
                  24
                else
                  8
            else
              if i < 102 then
                if i < 101 then
                  12
                else
                  13
              else
                if i < 103 then
                  15
                else
                  11
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  3
                else
                  1
              else
                if i < 107 then
                  5
                else
                  4
            else
              if i < 110 then
                if i < 109 then
                  6
                else
                  2
              else
                if i < 111 then
                  0
                else
                  16
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  18
                else
                  22
              else
                if i < 115 then
                  30
                else
                  14
            else
              if i < 118 then
                if i < 117 then
                  10
                else
                  26
              else
                if i < 119 then
                  24
                else
                  28
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  12
                else
                  13
              else
                if i < 123 then
                  29
                else
                  31
            else
              if i < 126 then
                if i < 125 then
                  23
                else
                  21
              else
                if i < 127 then
                  20
                else
                  22
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  6
                else
                  4
              else
                if i < 131 then
                  0
                else
                  1
            else
              if i < 134 then
                if i < 133 then
                  9
                else
                  25
              else
                if i < 135 then
                  29
                else
                  31
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  23
                else
                  21
              else
                if i < 139 then
                  5
                else
                  7
            else
              if i < 142 then
                if i < 141 then
                  15
                else
                  14
              else
                if i < 143 then
                  10
                else
                  2
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  18
                else
                  22
              else
                if i < 147 then
                  6
                else
                  4
            else
              if i < 150 then
                if i < 149 then
                  20
                else
                  16
              else
                if i < 151 then
                  0
                else
                  8
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  12
                else
                  13
              else
                if i < 155 then
                  29
                else
                  28
            else
              if i < 158 then
                if i < 157 then
                  24
                else
                  26
              else
                if i < 159 then
                  10
                else
                  14
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  30
                else
                  31
              else
                if i < 163 then
                  27
                else
                  19
            else
              if i < 166 then
                if i < 165 then
                  18
                else
                  16
              else
                if i < 167 then
                  17
                else
                  1
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  5
                else
                  21
              else
                if i < 171 then
                  23
                else
                  7
            else
              if i < 174 then
                if i < 173 then
                  3
                else
                  2
              else
                if i < 175 then
                  0
                else
                  4
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  20
                else
                  22
              else
                if i < 179 then
                  6
                else
                  14
            else
              if i < 182 then
                if i < 181 then
                  10
                else
                  8
              else
                if i < 183 then
                  24
                else
                  16
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  18
                else
                  26
              else
                if i < 187 then
                  27
                else
                  11
            else
              if i < 190 then
                if i < 189 then
                  9
                else
                  25
              else
                if i < 191 then
                  29
                else
                  31
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  23
                else
                  7
              else
                if i < 195 then
                  15
                else
                  14
            else
              if i < 198 then
                if i < 197 then
                  10
                else
                  8
              else
                if i < 199 then
                  24
                else
                  16
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  20
                else
                  22
              else
                if i < 203 then
                  30
                else
                  26
            else
              if i < 206 then
                if i < 205 then
                  27
                else
                  19
              else
                if i < 207 then
                  18
                else
                  2
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  3
                else
                  11
              else
                if i < 211 then
                  9
                else
                  25
            else
              if i < 214 then
                if i < 213 then
                  17
                else
                  1
              else
                if i < 215 then
                  5
                else
                  7
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  6
                else
                  14
              else
                if i < 219 then
                  15
                else
                  13
            else
              if i < 222 then
                if i < 221 then
                  12
                else
                  4
              else
                if i < 223 then
                  0
                else
                  2
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  3
                else
                  19
              else
                if i < 227 then
                  27
                else
                  31
            else
              if i < 230 then
                if i < 229 then
                  23
                else
                  22
              else
                if i < 231 then
                  20
                else
                  28
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  24
                else
                  8
              else
                if i < 235 then
                  12
                else
                  4
            else
              if i < 238 then
                if i < 237 then
                  6
                else
                  2
              else
                if i < 239 then
                  10
                else
                  26
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  18
                else
                  16
              else
                if i < 243 then
                  17
                else
                  25
            else
              if i < 246 then
                if i < 245 then
                  27
                else
                  31
              else
                if i < 247 then
                  15
                else
                  11
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  3
                else
                  19
              else
                if i < 251 then
                  23
                else
                  21
            else
              if i < 254 then
                if i < 253 then
                  20
                else
                  28
              else
                if i < 255 then
                  29
                else
                  if i < 256 then
                    13
                  else
                    9

private def bin7 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 14, 42, 64, 78, 110, 130, 150, 174, 222]
          else
            [1, 25, 45, 63, 77, 105, 131, 167, 213]
        else
          if i < 3 then
            [13, 43, 57, 79, 109, 143, 173, 207, 223, 237]
          else
            [2, 24, 44, 76, 104, 172, 208, 224, 248]
      else
        if i < 6 then
          if i < 5 then
            [15, 65, 107, 129, 147, 175, 221, 235]
          else
            [26, 74, 106, 138, 168, 214]
        else
          if i < 7 then
            [56, 80, 108, 128, 146, 178, 216, 236]
          else
            [3, 23, 75, 139, 171, 193, 215]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [19, 41, 99, 151, 181, 197, 233]
          else
            [20, 40, 62, 86, 132, 188, 210, 256]
        else
          if i < 11 then
            [18, 84, 116, 142, 158, 180, 196, 238]
          else
            [35, 85, 103, 187, 209, 247]
      else
        if i < 14 then
          if i < 13 then
            [16, 32, 54, 100, 120, 152, 220, 234]
          else
            [21, 73, 101, 121, 153, 219, 255]
        else
          if i < 15 then
            [17, 33, 55, 83, 115, 141, 159, 179, 195, 217]
          else
            [4, 22, 34, 102, 140, 194, 218, 246]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [67, 89, 111, 149, 165, 183, 199, 241]
          else
            [10, 46, 68, 88, 166, 212, 242]
        else
          if i < 19 then
            [12, 58, 112, 144, 164, 184, 206, 240]
          else
            [11, 47, 69, 163, 205, 225, 249]
      else
        if i < 22 then
          if i < 21 then
            [28, 52, 66, 90, 126, 148, 176, 200, 230, 252]
          else
            [27, 51, 93, 125, 137, 169, 251]
        else
          if i < 23 then
            [29, 81, 113, 127, 145, 177, 201, 229]
          else
            [48, 94, 124, 136, 170, 192, 228, 250]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 38, 60, 98, 118, 156, 182, 198, 232]
          else
            [9, 39, 61, 87, 133, 189, 211, 243]
        else
          if i < 27 then
            [7, 37, 59, 97, 117, 157, 185, 203, 239]
          else
            [36, 70, 96, 162, 186, 204, 226, 244]
      else
        if i < 30 then
          if i < 29 then
            [31, 53, 91, 119, 155, 231, 253]
          else
            [50, 72, 92, 122, 134, 154, 190, 254]
        else
          if i < 31 then
            [6, 30, 82, 114, 160, 202]
          else
            [5, 49, 71, 95, 123, 135, 161, 191, 227, 245]

private def mask8 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  10
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  9
                else
                  1
              else
                if i < 15 then
                  17
                else
                  19
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  23
                else
                  21
              else
                if i < 19 then
                  5
                else
                  4
            else
              if i < 22 then
                if i < 21 then
                  6
                else
                  22
              else
                if i < 23 then
                  20
                else
                  16
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0
                else
                  2
              else
                if i < 27 then
                  18
                else
                  26
            else
              if i < 30 then
                if i < 29 then
                  24
                else
                  28
              else
                if i < 31 then
                  29
                else
                  31
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  30
                else
                  14
              else
                if i < 35 then
                  15
                else
                  11
            else
              if i < 38 then
                if i < 37 then
                  9
                else
                  8
              else
                if i < 39 then
                  0
                else
                  16
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  17
                else
                  25
              else
                if i < 43 then
                  27
                else
                  19
            else
              if i < 46 then
                if i < 45 then
                  18
                else
                  22
              else
                if i < 47 then
                  23
                else
                  31
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  30
                else
                  28
              else
                if i < 51 then
                  29
                else
                  21
            else
              if i < 54 then
                if i < 53 then
                  5
                else
                  4
              else
                if i < 55 then
                  0
                else
                  1
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  3
                else
                  2
              else
                if i < 59 then
                  10
                else
                  26
            else
              if i < 62 then
                if i < 61 then
                  24
                else
                  8
              else
                if i < 63 then
                  9
                else
                  11
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  15
                else
                  13
              else
                if i < 67 then
                  5
                else
                  4
            else
              if i < 70 then
                if i < 69 then
                  0
                else
                  16
              else
                if i < 71 then
                  18
                else
                  22
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  20
                else
                  21
              else
                if i < 75 then
                  23
                else
                  19
            else
              if i < 78 then
                if i < 77 then
                  27
                else
                  26
              else
                if i < 79 then
                  24
                else
                  28
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  30
                else
                  31
              else
                if i < 83 then
                  29
                else
                  25
            else
              if i < 86 then
                if i < 85 then
                  17
                else
                  1
              else
                if i < 87 then
                  3
                else
                  2
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  10
                else
                  14
              else
                if i < 91 then
                  6
                else
                  4
            else
              if i < 94 then
                if i < 93 then
                  20
                else
                  16
              else
                if i < 95 then
                  0
                else
                  8
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  9
                else
                  25
              else
                if i < 99 then
                  27
                else
                  31
            else
              if i < 102 then
                if i < 101 then
                  23
                else
                  22
              else
                if i < 103 then
                  18
                else
                  2
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  3
                else
                  7
              else
                if i < 107 then
                  6
                else
                  4
            else
              if i < 110 then
                if i < 109 then
                  20
                else
                  16
              else
                if i < 111 then
                  24
                else
                  26
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  10
                else
                  8
              else
                if i < 115 then
                  9
                else
                  25
            else
              if i < 118 then
                if i < 117 then
                  27
                else
                  19
              else
                if i < 119 then
                  23
                else
                  22
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  30
                else
                  14
              else
                if i < 123 then
                  6
                else
                  2
            else
              if i < 126 then
                if i < 125 then
                  18
                else
                  16
              else
                if i < 127 then
                  24
                else
                  26
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  10
                else
                  11
              else
                if i < 131 then
                  15
                else
                  7
            else
              if i < 134 then
                if i < 133 then
                  5
                else
                  21
              else
                if i < 135 then
                  17
                else
                  25
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  29
                else
                  31
              else
                if i < 139 then
                  30
                else
                  22
            else
              if i < 142 then
                if i < 141 then
                  20
                else
                  28
              else
                if i < 143 then
                  12
                else
                  4
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  6
                else
                  14
              else
                if i < 147 then
                  15
                else
                  7
            else
              if i < 150 then
                if i < 149 then
                  5
                else
                  21
              else
                if i < 151 then
                  23
                else
                  19
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  17
                else
                  16
              else
                if i < 155 then
                  24
                else
                  25
            else
              if i < 158 then
                if i < 157 then
                  27
                else
                  11
              else
                if i < 159 then
                  9
                else
                  1
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  0
                else
                  8
              else
                if i < 163 then
                  12
                else
                  13
            else
              if i < 166 then
                if i < 165 then
                  29
                else
                  21
              else
                if i < 167 then
                  20
                else
                  16
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  17
                else
                  19
              else
                if i < 171 then
                  3
                else
                  2
            else
              if i < 174 then
                if i < 173 then
                  10
                else
                  26
              else
                if i < 175 then
                  27
                else
                  11
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  15
                else
                  7
              else
                if i < 179 then
                  6
                else
                  22
            else
              if i < 182 then
                if i < 181 then
                  23
                else
                  21
              else
                if i < 183 then
                  17
                else
                  25
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  9
                else
                  13
              else
                if i < 187 then
                  12
                else
                  8
            else
              if i < 190 then
                if i < 189 then
                  0
                else
                  16
              else
                if i < 191 then
                  18
                else
                  19
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  27
                else
                  31
              else
                if i < 195 then
                  15
                else
                  7
            else
              if i < 198 then
                if i < 197 then
                  6
                else
                  2
              else
                if i < 199 then
                  10
                else
                  26
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  30
                else
                  28
              else
                if i < 203 then
                  24
                else
                  16
            else
              if i < 206 then
                if i < 205 then
                  0
                else
                  4
              else
                if i < 207 then
                  5
                else
                  1
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  3
                else
                  19
              else
                if i < 211 then
                  17
                else
                  25
            else
              if i < 214 then
                if i < 213 then
                  27
                else
                  11
              else
                if i < 215 then
                  15
                else
                  31
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  30
                else
                  14
              else
                if i < 219 then
                  10
                else
                  2
            else
              if i < 222 then
                if i < 221 then
                  0
                else
                  4
              else
                if i < 223 then
                  12
                else
                  13
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  29
                else
                  28
              else
                if i < 227 then
                  20
                else
                  21
            else
              if i < 230 then
                if i < 229 then
                  5
                else
                  7
              else
                if i < 231 then
                  6
                else
                  22
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  30
                else
                  14
              else
                if i < 235 then
                  10
                else
                  8
            else
              if i < 238 then
                if i < 237 then
                  24
                else
                  25
              else
                if i < 239 then
                  9
                else
                  1
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  3
                else
                  2
              else
                if i < 243 then
                  0
                else
                  16
            else
              if i < 246 then
                if i < 245 then
                  18
                else
                  19
              else
                if i < 247 then
                  17
                else
                  21
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  23
                else
                  22
              else
                if i < 251 then
                  20
                else
                  28
            else
              if i < 254 then
                if i < 253 then
                  30
                else
                  31
              else
                if i < 255 then
                  27
                else
                  if i < 256 then
                    11
                  else
                    15

private def bin8 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 24, 38, 54, 68, 94, 160, 188, 204, 220, 242]
          else
            [1, 13, 55, 85, 159, 207, 239]
        else
          if i < 3 then
            [25, 57, 87, 103, 123, 171, 197, 219, 241]
          else
            [2, 56, 86, 104, 170, 208, 240]
      else
        if i < 6 then
          if i < 5 then
            [19, 53, 67, 91, 107, 143, 205, 221]
          else
            [18, 52, 66, 132, 148, 206, 228]
        else
          if i < 7 then
            [20, 90, 106, 122, 144, 178, 196, 230]
          else
            [3, 105, 131, 147, 177, 195, 229]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 37, 61, 95, 113, 161, 187, 235]
          else
            [12, 36, 62, 96, 114, 158, 184, 238]
        else
          if i < 11 then
            [10, 58, 88, 112, 128, 172, 198, 218, 234]
          else
            [11, 35, 63, 129, 157, 175, 213, 255]
      else
        if i < 14 then
          if i < 13 then
            [142, 162, 186, 222]
          else
            [65, 163, 185, 223]
        else
          if i < 15 then
            [33, 89, 121, 145, 217, 233]
          else
            [4, 34, 64, 130, 146, 176, 194, 214, 256]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [23, 39, 69, 93, 109, 125, 153, 167, 189, 203, 243]
          else
            [14, 40, 84, 134, 152, 168, 182, 210, 246]
        else
          if i < 19 then
            [26, 44, 70, 102, 124, 190, 244]
          else
            [15, 43, 75, 117, 151, 169, 191, 209, 245]
      else
        if i < 22 then
          if i < 21 then
            [22, 72, 92, 108, 140, 166, 226, 250]
          else
            [17, 51, 73, 133, 149, 165, 181, 227, 247]
        else
          if i < 23 then
            [21, 45, 71, 101, 119, 139, 179, 231, 249]
          else
            [16, 46, 74, 100, 118, 150, 180, 248]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 28, 60, 78, 110, 126, 154, 202, 236]
          else
            [41, 83, 97, 115, 135, 155, 183, 211, 237]
        else
          if i < 27 then
            [7, 27, 59, 77, 111, 127, 173, 199]
          else
            [42, 76, 98, 116, 156, 174, 192, 212, 254]
      else
        if i < 30 then
          if i < 29 then
            [29, 49, 79, 141, 201, 225, 251]
          else
            [30, 50, 82, 136, 164, 224]
        else
          if i < 31 then
            [6, 32, 48, 80, 120, 138, 200, 216, 232, 252]
          else
            [5, 31, 47, 81, 99, 137, 193, 215, 253]

private def mask9 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  12
                else
                  28
            else
              if i < 14 then
                if i < 13 then
                  29
                else
                  25
              else
                if i < 15 then
                  9
                else
                  11
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  27
                else
                  19
              else
                if i < 19 then
                  23
                else
                  21
            else
              if i < 22 then
                if i < 21 then
                  5
                else
                  1
              else
                if i < 23 then
                  17
                else
                  16
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  18
                else
                  22
              else
                if i < 27 then
                  6
                else
                  4
            else
              if i < 30 then
                if i < 29 then
                  12
                else
                  14
              else
                if i < 31 then
                  10
                else
                  2
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  0
                else
                  8
              else
                if i < 35 then
                  9
                else
                  25
            else
              if i < 38 then
                if i < 37 then
                  27
                else
                  11
              else
                if i < 39 then
                  3
                else
                  7
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  6
                else
                  14
              else
                if i < 43 then
                  30
                else
                  31
            else
              if i < 46 then
                if i < 45 then
                  29
                else
                  21
              else
                if i < 47 then
                  20
                else
                  28
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  24
                else
                  8
              else
                if i < 51 then
                  0
                else
                  2
            else
              if i < 54 then
                if i < 53 then
                  18
                else
                  26
              else
                if i < 55 then
                  27
                else
                  25
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  17
                else
                  1
              else
                if i < 59 then
                  5
                else
                  4
            else
              if i < 62 then
                if i < 61 then
                  6
                else
                  7
              else
                if i < 63 then
                  15
                else
                  31
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  23
                else
                  22
              else
                if i < 67 then
                  20
                else
                  28
            else
              if i < 70 then
                if i < 69 then
                  30
                else
                  14
              else
                if i < 71 then
                  12
                else
                  13
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  29
                else
                  21
              else
                if i < 75 then
                  5
                else
                  1
            else
              if i < 78 then
                if i < 77 then
                  3
                else
                  11
              else
                if i < 79 then
                  15
                else
                  7
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  23
                else
                  22
              else
                if i < 83 then
                  30
                else
                  31
            else
              if i < 86 then
                if i < 85 then
                  27
                else
                  26
              else
                if i < 87 then
                  24
                else
                  16
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  20
                else
                  28
              else
                if i < 91 then
                  12
                else
                  14
            else
              if i < 94 then
                if i < 93 then
                  10
                else
                  8
              else
                if i < 95 then
                  9
                else
                  11
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  15
                else
                  31
              else
                if i < 99 then
                  30
                else
                  22
            else
              if i < 102 then
                if i < 101 then
                  18
                else
                  19
              else
                if i < 103 then
                  27
                else
                  25
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  29
                else
                  28
              else
                if i < 107 then
                  12
                else
                  14
            else
              if i < 110 then
                if i < 109 then
                  6
                else
                  7
              else
                if i < 111 then
                  3
                else
                  11
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  10
                else
                  2
              else
                if i < 115 then
                  18
                else
                  26
            else
              if i < 118 then
                if i < 117 then
                  24
                else
                  25
              else
                if i < 119 then
                  29
                else
                  31
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  23
                else
                  21
              else
                if i < 123 then
                  20
                else
                  4
            else
              if i < 126 then
                if i < 125 then
                  12
                else
                  13
              else
                if i < 127 then
                  5
                else
                  1
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  0
                else
                  8
              else
                if i < 131 then
                  9
                else
                  11
            else
              if i < 134 then
                if i < 133 then
                  27
                else
                  19
              else
                if i < 135 then
                  18
                else
                  22
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  6
                else
                  2
              else
                if i < 139 then
                  10
                else
                  26
            else
              if i < 142 then
                if i < 141 then
                  30
                else
                  14
              else
                if i < 143 then
                  12
                else
                  4
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  0
                else
                  16
              else
                if i < 147 then
                  20
                else
                  21
            else
              if i < 150 then
                if i < 149 then
                  17
                else
                  1
              else
                if i < 151 then
                  9
                else
                  13
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  15
                else
                  7
              else
                if i < 155 then
                  23
                else
                  31
            else
              if i < 158 then
                if i < 157 then
                  27
                else
                  11
              else
                if i < 159 then
                  3
                else
                  19
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  18
                else
                  22
              else
                if i < 163 then
                  30
                else
                  28
            else
              if i < 166 then
                if i < 165 then
                  12
                else
                  8
              else
                if i < 167 then
                  10
                else
                  2
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  0
                else
                  4
              else
                if i < 171 then
                  6
                else
                  14
            else
              if i < 174 then
                if i < 173 then
                  15
                else
                  31
              else
                if i < 175 then
                  23
                else
                  7
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  5
                else
                  21
              else
                if i < 179 then
                  29
                else
                  13
            else
              if i < 182 then
                if i < 181 then
                  9
                else
                  1
              else
                if i < 183 then
                  17
                else
                  19
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  27
                else
                  26
              else
                if i < 187 then
                  10
                else
                  11
            else
              if i < 190 then
                if i < 189 then
                  3
                else
                  2
              else
                if i < 191 then
                  0
                else
                  4
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  5
                else
                  7
              else
                if i < 195 then
                  15
                else
                  13
            else
              if i < 198 then
                if i < 197 then
                  29
                else
                  31
              else
                if i < 199 then
                  27
                else
                  25
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  17
                else
                  16
              else
                if i < 203 then
                  20
                else
                  22
            else
              if i < 206 then
                if i < 205 then
                  6
                else
                  14
              else
                if i < 207 then
                  12
                else
                  28
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  30
                else
                  26
              else
                if i < 211 then
                  18
                else
                  2
            else
              if i < 214 then
                if i < 213 then
                  10
                else
                  8
              else
                if i < 215 then
                  0
                else
                  1
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  9
                else
                  11
              else
                if i < 219 then
                  15
                else
                  31
            else
              if i < 222 then
                if i < 221 then
                  29
                else
                  25
              else
                if i < 223 then
                  17
                else
                  19
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  3
                else
                  7
              else
                if i < 227 then
                  5
                else
                  4
            else
              if i < 230 then
                if i < 229 then
                  12
                else
                  13
              else
                if i < 231 then
                  9
                else
                  1
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  0
                else
                  2
              else
                if i < 235 then
                  6
                else
                  14
            else
              if i < 238 then
                if i < 237 then
                  15
                else
                  11
              else
                if i < 239 then
                  27
                else
                  19
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  3
                else
                  7
              else
                if i < 243 then
                  5
                else
                  4
            else
              if i < 246 then
                if i < 245 then
                  12
                else
                  13
              else
                if i < 247 then
                  29
                else
                  28
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  30
                else
                  26
              else
                if i < 251 then
                  27
                else
                  25
            else
              if i < 254 then
                if i < 253 then
                  24
                else
                  8
              else
                if i < 255 then
                  10
                else
                  if i < 256 then
                    2
                  else
                    0

private def bin9 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 32, 50, 128, 144, 168, 190, 214, 232, 256]
          else
            [1, 21, 57, 75, 127, 149, 181, 215, 231]
        else
          if i < 3 then
            [31, 51, 113, 137, 167, 189, 211, 233, 255]
          else
            [2, 38, 76, 110, 158, 188, 224, 240]
      else
        if i < 6 then
          if i < 5 then
            [27, 59, 123, 143, 169, 191, 227, 243]
          else
            [20, 58, 74, 126, 176, 192, 226, 242]
        else
          if i < 7 then
            [26, 40, 60, 108, 136, 170, 204, 234]
          else
            [3, 39, 61, 79, 109, 153, 175, 193, 225, 241]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 33, 49, 93, 129, 165, 213, 253]
          else
            [14, 34, 94, 130, 150, 180, 216, 230]
        else
          if i < 11 then
            [30, 92, 112, 138, 166, 186, 212, 254]
          else
            [15, 37, 77, 95, 111, 131, 157, 187, 217, 237]
      else
        if i < 14 then
          if i < 13 then
            [10, 28, 70, 90, 106, 124, 142, 164, 206, 228, 244]
          else
            [71, 125, 151, 179, 195, 229, 245]
        else
          if i < 15 then
            [29, 41, 69, 91, 107, 141, 171, 205, 235]
          else
            [4, 62, 78, 96, 152, 172, 194, 218, 236]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [23, 87, 145, 201]
          else
            [22, 56, 148, 182, 200, 222]
        else
          if i < 19 then
            [24, 52, 100, 114, 134, 160, 210]
          else
            [17, 101, 133, 159, 183, 223, 239]
      else
        if i < 22 then
          if i < 21 then
            [46, 66, 88, 122, 146, 202]
          else
            [19, 45, 73, 121, 147, 177]
        else
          if i < 23 then
            [25, 65, 81, 99, 135, 161, 203]
          else
            [18, 64, 80, 120, 154, 174]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 48, 86, 116, 252]
          else
            [13, 35, 55, 103, 117, 199, 221, 251]
        else
          if i < 27 then
            [7, 53, 85, 115, 139, 185, 209, 249]
          else
            [16, 36, 54, 84, 102, 132, 156, 184, 198, 238, 250]
      else
        if i < 30 then
          if i < 29 then
            [11, 47, 67, 89, 105, 163, 207, 247]
          else
            [12, 44, 72, 104, 118, 178, 196, 220, 246]
        else
          if i < 31 then
            [6, 42, 68, 82, 98, 140, 162, 208, 248]
          else
            [5, 43, 63, 83, 97, 119, 155, 173, 197, 219]

private def mask10 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  9
                else
                  25
            else
              if i < 14 then
                if i < 13 then
                  17
                else
                  19
              else
                if i < 15 then
                  23
                else
                  22
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  18
                else
                  2
              else
                if i < 19 then
                  10
                else
                  11
            else
              if i < 22 then
                if i < 21 then
                  27
                else
                  31
              else
                if i < 23 then
                  29
                else
                  21
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  17
                else
                  25
              else
                if i < 27 then
                  9
                else
                  13
            else
              if i < 30 then
                if i < 29 then
                  15
                else
                  14
              else
                if i < 31 then
                  30
                else
                  28
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  20
                else
                  4
              else
                if i < 35 then
                  5
                else
                  1
            else
              if i < 38 then
                if i < 37 then
                  3
                else
                  2
              else
                if i < 39 then
                  10
                else
                  11
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  27
                else
                  19
              else
                if i < 43 then
                  17
                else
                  16
            else
              if i < 46 then
                if i < 45 then
                  18
                else
                  26
              else
                if i < 47 then
                  24
                else
                  28
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  20
                else
                  4
              else
                if i < 51 then
                  0
                else
                  1
            else
              if i < 54 then
                if i < 53 then
                  9
                else
                  25
              else
                if i < 55 then
                  29
                else
                  31
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  30
                else
                  22
              else
                if i < 59 then
                  23
                else
                  21
            else
              if i < 62 then
                if i < 61 then
                  5
                else
                  13
              else
                if i < 63 then
                  15
                else
                  11
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  27
                else
                  26
              else
                if i < 67 then
                  24
                else
                  25
            else
              if i < 70 then
                if i < 69 then
                  29
                else
                  28
              else
                if i < 71 then
                  12
                else
                  4
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  20
                else
                  16
              else
                if i < 75 then
                  18
                else
                  22
            else
              if i < 78 then
                if i < 77 then
                  30
                else
                  26
              else
                if i < 79 then
                  27
                else
                  31
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  23
                else
                  7
              else
                if i < 83 then
                  3
                else
                  2
            else
              if i < 86 then
                if i < 85 then
                  6
                else
                  14
              else
                if i < 87 then
                  10
                else
                  8
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  0
                else
                  1
              else
                if i < 91 then
                  9
                else
                  13
            else
              if i < 94 then
                if i < 93 then
                  29
                else
                  28
              else
                if i < 95 then
                  30
                else
                  31
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  27
                else
                  26
              else
                if i < 99 then
                  10
                else
                  11
            else
              if i < 102 then
                if i < 101 then
                  3
                else
                  2
              else
                if i < 103 then
                  18
                else
                  22
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  6
                else
                  14
              else
                if i < 107 then
                  15
                else
                  13
            else
              if i < 110 then
                if i < 109 then
                  9
                else
                  25
              else
                if i < 111 then
                  29
                else
                  21
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  17
                else
                  16
              else
                if i < 115 then
                  20
                else
                  28
            else
              if i < 118 then
                if i < 117 then
                  12
                else
                  8
              else
                if i < 119 then
                  0
                else
                  4
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  5
                else
                  1
              else
                if i < 123 then
                  3
                else
                  2
            else
              if i < 126 then
                if i < 125 then
                  10
                else
                  11
              else
                if i < 127 then
                  27
                else
                  19
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  23
                else
                  31
              else
                if i < 131 then
                  30
                else
                  26
            else
              if i < 134 then
                if i < 133 then
                  18
                else
                  22
              else
                if i < 135 then
                  6
                else
                  7
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  5
                else
                  1
              else
                if i < 139 then
                  17
                else
                  25
            else
              if i < 142 then
                if i < 141 then
                  29
                else
                  21
              else
                if i < 143 then
                  20
                else
                  4
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  0
                else
                  8
              else
                if i < 147 then
                  10
                else
                  26
            else
              if i < 150 then
                if i < 149 then
                  30
                else
                  31
              else
                if i < 151 then
                  27
                else
                  19
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  18
                else
                  2
              else
                if i < 155 then
                  3
                else
                  11
            else
              if i < 158 then
                if i < 157 then
                  15
                else
                  7
              else
                if i < 159 then
                  6
                else
                  4
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  0
                else
                  8
              else
                if i < 163 then
                  10
                else
                  26
            else
              if i < 166 then
                if i < 165 then
                  30
                else
                  22
              else
                if i < 167 then
                  20
                else
                  16
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  18
                else
                  19
              else
                if i < 171 then
                  23
                else
                  31
            else
              if i < 174 then
                if i < 173 then
                  29
                else
                  13
              else
                if i < 175 then
                  5
                else
                  21
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  17
                else
                  25
              else
                if i < 179 then
                  24
                else
                  28
            else
              if i < 182 then
                if i < 181 then
                  12
                else
                  14
              else
                if i < 183 then
                  30
                else
                  22
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  6
                else
                  2
              else
                if i < 187 then
                  3
                else
                  7
            else
              if i < 190 then
                if i < 189 then
                  15
                else
                  11
              else
                if i < 191 then
                  27
                else
                  26
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  24
                else
                  16
              else
                if i < 195 then
                  0
                else
                  1
            else
              if i < 198 then
                if i < 197 then
                  5
                else
                  13
              else
                if i < 199 then
                  9
                else
                  25
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  17
                else
                  19
              else
                if i < 203 then
                  23
                else
                  22
            else
              if i < 206 then
                if i < 205 then
                  18
                else
                  2
              else
                if i < 207 then
                  3
                else
                  11
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  27
                else
                  31
              else
                if i < 211 then
                  15
                else
                  13
            else
              if i < 214 then
                if i < 213 then
                  29
                else
                  25
              else
                if i < 215 then
                  17
                else
                  16
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  0
                else
                  1
              else
                if i < 219 then
                  5
                else
                  21
            else
              if i < 222 then
                if i < 221 then
                  23
                else
                  7
              else
                if i < 223 then
                  6
                else
                  4
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  12
                else
                  8
              else
                if i < 227 then
                  24
                else
                  28
            else
              if i < 230 then
                if i < 229 then
                  20
                else
                  22
              else
                if i < 231 then
                  30
                else
                  26
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  10
                else
                  14
              else
                if i < 235 then
                  15
                else
                  13
            else
              if i < 238 then
                if i < 237 then
                  29
                else
                  31
              else
                if i < 239 then
                  27
                else
                  11
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  3
                else
                  2
              else
                if i < 243 then
                  0
                else
                  8
            else
              if i < 246 then
                if i < 245 then
                  12
                else
                  4
              else
                if i < 247 then
                  20
                else
                  22
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  23
                else
                  21
              else
                if i < 251 then
                  5
                else
                  7
            else
              if i < 254 then
                if i < 253 then
                  6
                else
                  14
              else
                if i < 255 then
                  15
                else
                  if i < 256 then
                    31
                  else
                    27

private def bin10 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 50, 88, 118, 144, 160, 194, 216, 242]
          else
            [1, 35, 51, 89, 121, 137, 195, 217]
        else
          if i < 3 then
            [17, 37, 83, 101, 123, 153, 185, 205, 241]
          else
            [2, 36, 82, 100, 122, 154, 186, 206, 240]
      else
        if i < 6 then
          if i < 5 then
            [33, 49, 71, 119, 143, 159, 223, 245]
          else
            [34, 60, 120, 136, 174, 196, 218, 250]
        else
          if i < 7 then
            [84, 104, 134, 158, 184, 222, 252]
          else
            [3, 81, 135, 157, 187, 221, 251]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 87, 117, 145, 161, 225, 243]
          else
            [10, 26, 52, 90, 108, 198]
        else
          if i < 11 then
            [18, 38, 86, 98, 124, 146, 162, 232]
          else
            [19, 39, 63, 99, 125, 155, 189, 207, 239]
      else
        if i < 14 then
          if i < 13 then
            [70, 116, 180, 224, 244]
          else
            [27, 61, 91, 107, 173, 197, 211, 235]
        else
          if i < 15 then
            [29, 85, 105, 181, 233, 253]
          else
            [4, 28, 62, 106, 156, 188, 210, 234, 254]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [43, 73, 113, 167, 193, 215]
          else
            [12, 24, 42, 112, 138, 176, 200, 214]
        else
          if i < 19 then
            [16, 44, 74, 102, 132, 152, 168, 204]
          else
            [13, 41, 127, 151, 169, 201]
      else
        if i < 22 then
          if i < 21 then
            [32, 48, 72, 114, 142, 166, 228, 246]
          else
            [23, 59, 111, 141, 175, 219, 249]
        else
          if i < 23 then
            [15, 57, 75, 103, 133, 165, 183, 203, 229, 247]
          else
            [14, 58, 80, 128, 170, 202, 220, 248]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 46, 66, 178, 192, 226]
          else
            [11, 25, 53, 67, 109, 139, 177, 199, 213]
        else
          if i < 27 then
            [7, 45, 65, 77, 97, 131, 147, 163, 191, 231]
          else
            [20, 40, 64, 78, 96, 126, 150, 190, 208, 238, 256]
      else
        if i < 30 then
          if i < 29 then
            [31, 47, 69, 93, 115, 179, 227]
          else
            [22, 54, 68, 92, 110, 140, 172, 212, 236]
        else
          if i < 31 then
            [6, 30, 56, 76, 94, 130, 148, 164, 182, 230]
          else
            [5, 21, 55, 79, 95, 129, 149, 171, 209, 237, 255]

private def mask11 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  27
                else
                  19
            else
              if i < 14 then
                if i < 13 then
                  23
                else
                  21
              else
                if i < 15 then
                  5
                else
                  13
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  29
                else
                  28
              else
                if i < 19 then
                  12
                else
                  14
            else
              if i < 22 then
                if i < 21 then
                  6
                else
                  4
              else
                if i < 23 then
                  0
                else
                  1
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  9
                else
                  11
              else
                if i < 27 then
                  27
                else
                  26
            else
              if i < 30 then
                if i < 29 then
                  10
                else
                  2
              else
                if i < 31 then
                  3
                else
                  7
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  15
                else
                  31
              else
                if i < 35 then
                  30
                else
                  22
            else
              if i < 38 then
                if i < 37 then
                  18
                else
                  19
              else
                if i < 39 then
                  17
                else
                  25
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  29
                else
                  21
              else
                if i < 43 then
                  5
                else
                  13
            else
              if i < 46 then
                if i < 45 then
                  9
                else
                  1
              else
                if i < 47 then
                  0
                else
                  4
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  12
                else
                  28
              else
                if i < 51 then
                  24
                else
                  8
            else
              if i < 54 then
                if i < 53 then
                  10
                else
                  11
              else
                if i < 55 then
                  15
                else
                  31
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  23
                else
                  7
              else
                if i < 59 then
                  6
                else
                  14
            else
              if i < 62 then
                if i < 61 then
                  30
                else
                  26
              else
                if i < 63 then
                  18
                else
                  22
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  20
                else
                  28
              else
                if i < 67 then
                  12
                else
                  13
            else
              if i < 70 then
                if i < 69 then
                  5
                else
                  1
              else
                if i < 71 then
                  17
                else
                  16
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  0
                else
                  8
              else
                if i < 75 then
                  9
                else
                  25
            else
              if i < 78 then
                if i < 77 then
                  29
                else
                  21
              else
                if i < 79 then
                  23
                else
                  19
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  18
                else
                  22
              else
                if i < 83 then
                  30
                else
                  28
            else
              if i < 86 then
                if i < 85 then
                  24
                else
                  26
              else
                if i < 87 then
                  10
                else
                  14
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  15
                else
                  31
              else
                if i < 91 then
                  27
                else
                  11
            else
              if i < 94 then
                if i < 93 then
                  3
                else
                  7
              else
                if i < 95 then
                  23
                else
                  22
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  18
                else
                  2
              else
                if i < 99 then
                  6
                else
                  4
            else
              if i < 102 then
                if i < 101 then
                  20
                else
                  21
              else
                if i < 103 then
                  29
                else
                  13
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  5
                else
                  1
              else
                if i < 107 then
                  0
                else
                  8
            else
              if i < 110 then
                if i < 109 then
                  24
                else
                  25
              else
                if i < 111 then
                  17
                else
                  16
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  18
                else
                  26
              else
                if i < 115 then
                  10
                else
                  2
            else
              if i < 118 then
                if i < 117 then
                  3
                else
                  19
              else
                if i < 119 then
                  27
                else
                  31
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  23
                else
                  7
              else
                if i < 123 then
                  5
                else
                  1
            else
              if i < 126 then
                if i < 125 then
                  17
                else
                  16
              else
                if i < 127 then
                  18
                else
                  26
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  24
                else
                  25
              else
                if i < 131 then
                  29
                else
                  21
            else
              if i < 134 then
                if i < 133 then
                  20
                else
                  4
              else
                if i < 135 then
                  0
                else
                  1
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  5
                else
                  13
              else
                if i < 139 then
                  12
                else
                  28
            else
              if i < 142 then
                if i < 141 then
                  30
                else
                  31
              else
                if i < 143 then
                  27
                else
                  19
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  3
                else
                  2
              else
                if i < 147 then
                  18
                else
                  26
            else
              if i < 150 then
                if i < 149 then
                  24
                else
                  8
              else
                if i < 151 then
                  9
                else
                  25
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  29
                else
                  13
              else
                if i < 155 then
                  12
                else
                  28
            else
              if i < 158 then
                if i < 157 then
                  30
                else
                  31
              else
                if i < 159 then
                  23
                else
                  7
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  6
                else
                  14
              else
                if i < 163 then
                  15
                else
                  11
            else
              if i < 166 then
                if i < 165 then
                  27
                else
                  19
              else
                if i < 167 then
                  18
                else
                  22
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  20
                else
                  16
              else
                if i < 171 then
                  24
                else
                  8
            else
              if i < 174 then
                if i < 173 then
                  12
                else
                  4
              else
                if i < 175 then
                  0
                else
                  2
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  10
                else
                  14
              else
                if i < 179 then
                  6
                else
                  7
            else
              if i < 182 then
                if i < 181 then
                  3
                else
                  19
              else
                if i < 183 then
                  18
                else
                  22
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  23
                else
                  21
              else
                if i < 187 then
                  20
                else
                  4
            else
              if i < 190 then
                if i < 189 then
                  12
                else
                  8
              else
                if i < 191 then
                  24
                else
                  26
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  10
                else
                  11
              else
                if i < 195 then
                  15
                else
                  31
            else
              if i < 198 then
                if i < 197 then
                  29
                else
                  28
              else
                if i < 199 then
                  30
                else
                  14
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  6
                else
                  2
              else
                if i < 203 then
                  18
                else
                  22
            else
              if i < 206 then
                if i < 205 then
                  20
                else
                  4
              else
                if i < 207 then
                  5
                else
                  7
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  3
                else
                  11
              else
                if i < 211 then
                  15
                else
                  13
            else
              if i < 214 then
                if i < 213 then
                  12
                else
                  8
              else
                if i < 215 then
                  9
                else
                  25
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  24
                else
                  26
              else
                if i < 219 then
                  10
                else
                  14
            else
              if i < 222 then
                if i < 221 then
                  30
                else
                  28
              else
                if i < 223 then
                  29
                else
                  31
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  23
                else
                  22
              else
                if i < 227 then
                  6
                else
                  7
            else
              if i < 230 then
                if i < 229 then
                  5
                else
                  13
              else
                if i < 231 then
                  15
                else
                  11
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  3
                else
                  19
              else
                if i < 235 then
                  17
                else
                  16
            else
              if i < 238 then
                if i < 237 then
                  0
                else
                  4
              else
                if i < 239 then
                  20
                else
                  21
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  29
                else
                  31
              else
                if i < 243 then
                  27
                else
                  25
            else
              if i < 246 then
                if i < 245 then
                  9
                else
                  8
              else
                if i < 247 then
                  24
                else
                  28
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  30
                else
                  14
              else
                if i < 251 then
                  15
                else
                  11
            else
              if i < 254 then
                if i < 253 then
                  10
                else
                  26
              else
                if i < 255 then
                  18
                else
                  if i < 256 then
                    2
                  else
                    6

private def bin11 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 22, 46, 72, 106, 134, 174, 236]
          else
            [1, 23, 45, 69, 105, 123, 135]
        else
          if i < 3 then
            [29, 97, 115, 145, 175, 201, 255]
          else
            [2, 30, 92, 116, 144, 180, 208, 232]
      else
        if i < 6 then
          if i < 5 then
            [21, 47, 99, 133, 173, 187, 205, 237]
          else
            [14, 42, 68, 104, 122, 136, 206, 228]
        else
          if i < 7 then
            [20, 58, 98, 160, 178, 200, 226, 256]
          else
            [3, 31, 57, 93, 121, 159, 179, 207, 227]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [51, 73, 107, 149, 171, 189, 213, 245]
          else
            [24, 44, 74, 150, 214, 244]
        else
          if i < 11 then
            [28, 52, 86, 114, 176, 192, 218, 252]
          else
            [25, 53, 91, 163, 193, 209, 231, 251]
      else
        if i < 14 then
          if i < 13 then
            [18, 48, 66, 138, 154, 172, 188, 212]
          else
            [15, 43, 67, 103, 137, 153, 211, 229]
        else
          if i < 15 then
            [19, 59, 87, 161, 177, 199, 219, 249]
          else
            [4, 32, 54, 88, 162, 194, 210, 230, 250]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [71, 111, 125, 169, 235]
          else
            [38, 70, 110, 124, 234]
        else
          if i < 19 then
            [36, 62, 80, 96, 112, 126, 146, 166, 182, 202, 254]
          else
            [11, 37, 79, 117, 143, 165, 181, 233]
      else
        if i < 22 then
          if i < 21 then
            [64, 100, 132, 168, 186, 204, 238]
          else
            [13, 41, 77, 101, 131, 185, 239]
        else
          if i < 23 then
            [35, 63, 81, 95, 167, 183, 203, 225]
          else
            [12, 56, 78, 94, 120, 158, 184, 224]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 50, 84, 108, 128, 148, 170, 190, 216, 246]
          else
            [9, 39, 75, 109, 129, 151, 215, 243]
        else
          if i < 27 then
            [7, 27, 61, 85, 113, 127, 147, 191, 217, 253]
          else
            [10, 26, 90, 118, 142, 164, 242]
      else
        if i < 30 then
          if i < 29 then
            [17, 49, 65, 83, 139, 155, 197, 221, 247]
          else
            [16, 40, 76, 102, 130, 152, 196, 222, 240]
        else
          if i < 31 then
            [6, 34, 60, 82, 140, 156, 198, 220, 248]
          else
            [5, 33, 55, 89, 119, 141, 157, 195, 223, 241]

private def mask12 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  10
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  9
                else
                  25
              else
                if i < 15 then
                  29
                else
                  28
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  12
                else
                  14
              else
                if i < 19 then
                  6
                else
                  2
            else
              if i < 22 then
                if i < 21 then
                  0
                else
                  4
              else
                if i < 23 then
                  5
                else
                  21
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  17
                else
                  16
              else
                if i < 27 then
                  20
                else
                  22
            else
              if i < 30 then
                if i < 29 then
                  18
                else
                  26
              else
                if i < 31 then
                  30
                else
                  31
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  15
                else
                  11
              else
                if i < 35 then
                  10
                else
                  8
            else
              if i < 38 then
                if i < 37 then
                  24
                else
                  28
              else
                if i < 39 then
                  29
                else
                  13
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  12
                else
                  4
              else
                if i < 43 then
                  0
                else
                  2
            else
              if i < 46 then
                if i < 45 then
                  3
                else
                  1
              else
                if i < 47 then
                  5
                else
                  21
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  17
                else
                  16
              else
                if i < 51 then
                  20
                else
                  28
            else
              if i < 54 then
                if i < 53 then
                  12
                else
                  14
              else
                if i < 55 then
                  6
                else
                  7
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  23
                else
                  19
              else
                if i < 59 then
                  3
                else
                  11
            else
              if i < 62 then
                if i < 61 then
                  15
                else
                  13
              else
                if i < 63 then
                  9
                else
                  1
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0
                else
                  2
              else
                if i < 67 then
                  10
                else
                  8
            else
              if i < 70 then
                if i < 69 then
                  24
                else
                  25
              else
                if i < 71 then
                  29
                else
                  28
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  20
                else
                  21
              else
                if i < 75 then
                  23
                else
                  7
            else
              if i < 78 then
                if i < 77 then
                  15
                else
                  11
              else
                if i < 79 then
                  27
                else
                  19
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  3
                else
                  1
              else
                if i < 83 then
                  5
                else
                  13
            else
              if i < 86 then
                if i < 85 then
                  9
                else
                  8
              else
                if i < 87 then
                  10
                else
                  14
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  30
                else
                  31
              else
                if i < 91 then
                  23
                else
                  21
            else
              if i < 94 then
                if i < 93 then
                  17
                else
                  25
              else
                if i < 95 then
                  24
                else
                  16
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  0
                else
                  2
              else
                if i < 99 then
                  6
                else
                  7
            else
              if i < 102 then
                if i < 101 then
                  3
                else
                  11
              else
                if i < 103 then
                  9
                else
                  8
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  12
                else
                  4
              else
                if i < 107 then
                  5
                else
                  1
            else
              if i < 110 then
                if i < 109 then
                  17
                else
                  25
              else
                if i < 111 then
                  29
                else
                  13
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  15
                else
                  14
              else
                if i < 115 then
                  30
                else
                  28
            else
              if i < 118 then
                if i < 117 then
                  24
                else
                  16
              else
                if i < 119 then
                  20
                else
                  22
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  23
                else
                  21
              else
                if i < 123 then
                  5
                else
                  4
            else
              if i < 126 then
                if i < 125 then
                  6
                else
                  7
              else
                if i < 127 then
                  3
                else
                  19
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  27
                else
                  26
              else
                if i < 131 then
                  24
                else
                  16
            else
              if i < 134 then
                if i < 133 then
                  20
                else
                  22
              else
                if i < 135 then
                  18
                else
                  2
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  10
                else
                  14
              else
                if i < 139 then
                  30
                else
                  28
            else
              if i < 142 then
                if i < 141 then
                  29
                else
                  25
              else
                if i < 143 then
                  17
                else
                  19
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  3
                else
                  7
              else
                if i < 147 then
                  6
                else
                  22
            else
              if i < 150 then
                if i < 149 then
                  23
                else
                  21
              else
                if i < 151 then
                  20
                else
                  4
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  12
                else
                  14
              else
                if i < 155 then
                  15
                else
                  31
            else
              if i < 158 then
                if i < 157 then
                  27
                else
                  11
              else
                if i < 159 then
                  9
                else
                  13
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  29
                else
                  28
              else
                if i < 163 then
                  24
                else
                  26
            else
              if i < 166 then
                if i < 165 then
                  30
                else
                  22
              else
                if i < 167 then
                  20
                else
                  21
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  23
                else
                  7
              else
                if i < 171 then
                  6
                else
                  2
            else
              if i < 174 then
                if i < 173 then
                  10
                else
                  8
              else
                if i < 175 then
                  0
                else
                  4
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  5
                else
                  13
              else
                if i < 179 then
                  29
                else
                  31
            else
              if i < 182 then
                if i < 181 then
                  15
                else
                  14
              else
                if i < 183 then
                  12
                else
                  28
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  20
                else
                  16
              else
                if i < 187 then
                  24
                else
                  26
            else
              if i < 190 then
                if i < 189 then
                  10
                else
                  2
              else
                if i < 191 then
                  3
                else
                  1
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  9
                else
                  11
              else
                if i < 195 then
                  27
                else
                  25
            else
              if i < 198 then
                if i < 197 then
                  29
                else
                  13
              else
                if i < 199 then
                  5
                else
                  21
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  17
                else
                  16
              else
                if i < 203 then
                  20
                else
                  28
            else
              if i < 206 then
                if i < 205 then
                  12
                else
                  8
              else
                if i < 207 then
                  0
                else
                  4
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  6
                else
                  22
              else
                if i < 211 then
                  18
                else
                  2
            else
              if i < 214 then
                if i < 213 then
                  10
                else
                  11
              else
                if i < 215 then
                  9
                else
                  1
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  3
                else
                  7
              else
                if i < 219 then
                  23
                else
                  21
            else
              if i < 222 then
                if i < 221 then
                  20
                else
                  16
              else
                if i < 223 then
                  17
                else
                  19
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  27
                else
                  31
              else
                if i < 227 then
                  29
                else
                  25
            else
              if i < 230 then
                if i < 229 then
                  24
                else
                  26
              else
                if i < 231 then
                  30
                else
                  22
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  18
                else
                  2
              else
                if i < 235 then
                  3
                else
                  11
            else
              if i < 238 then
                if i < 237 then
                  15
                else
                  7
              else
                if i < 239 then
                  5
                else
                  1
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  0
                else
                  4
              else
                if i < 243 then
                  20
                else
                  21
            else
              if i < 246 then
                if i < 245 then
                  17
                else
                  19
              else
                if i < 247 then
                  27
                else
                  31
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  30
                else
                  26
              else
                if i < 251 then
                  18
                else
                  16
            else
              if i < 254 then
                if i < 253 then
                  24
                else
                  25
              else
                if i < 255 then
                  29
                else
                  if i < 256 then
                    13
                  else
                    9

private def bin12 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 20, 42, 64, 96, 174, 206, 240]
          else
            [1, 45, 63, 81, 107, 191, 215, 239]
        else
          if i < 3 then
            [19, 43, 65, 97, 135, 171, 189, 211, 233]
          else
            [2, 44, 58, 80, 100, 126, 144, 190, 216, 234]
      else
        if i < 6 then
          if i < 5 then
            [21, 41, 105, 123, 151, 175, 207, 241]
          else
            [22, 46, 82, 106, 122, 176, 198, 238]
        else
          if i < 7 then
            [18, 54, 98, 124, 146, 170, 208]
          else
            [3, 55, 75, 99, 125, 145, 169, 217, 237]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 35, 67, 85, 103, 173, 205]
          else
            [12, 62, 84, 102, 158, 192, 214, 256]
        else
          if i < 11 then
            [10, 34, 66, 86, 136, 172, 188, 212]
          else
            [11, 33, 59, 77, 101, 157, 193, 213, 235]
      else
        if i < 14 then
          if i < 13 then
            [16, 40, 52, 104, 152, 182, 204]
          else
            [39, 61, 83, 111, 159, 177, 197, 255]
        else
          if i < 15 then
            [17, 53, 87, 113, 137, 153, 181]
          else
            [4, 32, 60, 76, 112, 154, 180, 236]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [25, 49, 95, 117, 131, 185, 201, 221, 251]
          else
            [24, 48, 92, 108, 142, 200, 222, 244]
        else
          if i < 19 then
            [28, 134, 210, 232, 250]
          else
            [57, 79, 127, 143, 223, 245]
      else
        if i < 22 then
          if i < 21 then
            [26, 50, 72, 118, 132, 150, 166, 184, 202, 220, 242]
          else
            [23, 47, 73, 91, 121, 149, 167, 199, 219, 243]
        else
          if i < 23 then
            [27, 119, 133, 147, 165, 209, 231]
          else
            [56, 74, 90, 120, 148, 168, 218]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 36, 68, 94, 116, 130, 162, 186, 228, 252]
          else
            [13, 69, 93, 109, 141, 195, 227, 253]
        else
          if i < 27 then
            [7, 29, 129, 163, 187, 229, 249]
          else
            [78, 128, 156, 194, 224, 246]
      else
        if i < 30 then
          if i < 29 then
            [15, 37, 51, 71, 115, 139, 161, 183, 203]
          else
            [14, 38, 70, 110, 140, 160, 178, 196, 226, 254]
        else
          if i < 31 then
            [6, 30, 88, 114, 138, 164, 230, 248]
          else
            [5, 31, 89, 155, 179, 225, 247]

private def mask13 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  10
                else
                  2
            else
              if i < 14 then
                if i < 13 then
                  6
                else
                  4
              else
                if i < 15 then
                  0
                else
                  16
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  18
                else
                  19
              else
                if i < 19 then
                  23
                else
                  22
            else
              if i < 22 then
                if i < 21 then
                  20
                else
                  21
              else
                if i < 23 then
                  17
                else
                  1
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  3
                else
                  11
              else
                if i < 27 then
                  10
                else
                  14
            else
              if i < 30 then
                if i < 29 then
                  12
                else
                  13
              else
                if i < 31 then
                  15
                else
                  7
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  5
                else
                  4
              else
                if i < 35 then
                  0
                else
                  8
            else
              if i < 38 then
                if i < 37 then
                  24
                else
                  25
              else
                if i < 39 then
                  29
                else
                  28
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  30
                else
                  26
              else
                if i < 43 then
                  27
                else
                  11
            else
              if i < 46 then
                if i < 45 then
                  15
                else
                  13
              else
                if i < 47 then
                  5
                else
                  7
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  3
                else
                  19
              else
                if i < 51 then
                  23
                else
                  22
            else
              if i < 54 then
                if i < 53 then
                  20
                else
                  21
              else
                if i < 55 then
                  29
                else
                  25
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  9
                else
                  1
              else
                if i < 59 then
                  17
                else
                  16
            else
              if i < 62 then
                if i < 61 then
                  24
                else
                  26
              else
                if i < 63 then
                  30
                else
                  31
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  15
                else
                  7
              else
                if i < 67 then
                  5
                else
                  13
            else
              if i < 70 then
                if i < 69 then
                  12
                else
                  14
              else
                if i < 71 then
                  6
                else
                  2
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  0
                else
                  8
              else
                if i < 75 then
                  24
                else
                  26
            else
              if i < 78 then
                if i < 77 then
                  10
                else
                  11
              else
                if i < 79 then
                  9
                else
                  1
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  3
                else
                  19
              else
                if i < 83 then
                  23
                else
                  31
            else
              if i < 86 then
                if i < 85 then
                  29
                else
                  28
              else
                if i < 87 then
                  20
                else
                  22
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  18
                else
                  2
              else
                if i < 91 then
                  10
                else
                  11
            else
              if i < 94 then
                if i < 93 then
                  27
                else
                  25
              else
                if i < 95 then
                  9
                else
                  8
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  24
                else
                  16
              else
                if i < 99 then
                  0
                else
                  1
            else
              if i < 102 then
                if i < 101 then
                  5
                else
                  7
              else
                if i < 103 then
                  15
                else
                  31
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  29
                else
                  28
              else
                if i < 107 then
                  12
                else
                  14
            else
              if i < 110 then
                if i < 109 then
                  30
                else
                  22
              else
                if i < 111 then
                  23
                else
                  19
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  17
                else
                  21
              else
                if i < 115 then
                  5
                else
                  13
            else
              if i < 118 then
                if i < 117 then
                  9
                else
                  11
              else
                if i < 119 then
                  3
                else
                  7
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  15
                else
                  31
              else
                if i < 123 then
                  30
                else
                  14
            else
              if i < 126 then
                if i < 125 then
                  10
                else
                  2
              else
                if i < 127 then
                  18
                else
                  26
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  27
                else
                  25
              else
                if i < 131 then
                  29
                else
                  13
            else
              if i < 134 then
                if i < 133 then
                  15
                else
                  7
              else
                if i < 135 then
                  3
                else
                  11
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  9
                else
                  1
              else
                if i < 139 then
                  5
                else
                  4
            else
              if i < 142 then
                if i < 141 then
                  12
                else
                  14
              else
                if i < 143 then
                  6
                else
                  22
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  18
                else
                  26
              else
                if i < 147 then
                  30
                else
                  31
            else
              if i < 150 then
                if i < 149 then
                  29
                else
                  25
              else
                if i < 151 then
                  27
                else
                  19
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  17
                else
                  16
              else
                if i < 155 then
                  24
                else
                  8
            else
              if i < 158 then
                if i < 157 then
                  10
                else
                  11
              else
                if i < 159 then
                  15
                else
                  7
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  3
                else
                  2
              else
                if i < 163 then
                  0
                else
                  1
            else
              if i < 166 then
                if i < 165 then
                  9
                else
                  13
              else
                if i < 167 then
                  29
                else
                  25
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  27
                else
                  26
              else
                if i < 171 then
                  24
                else
                  28
            else
              if i < 174 then
                if i < 173 then
                  20
                else
                  16
              else
                if i < 175 then
                  17
                else
                  21
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  23
                else
                  31
              else
                if i < 179 then
                  30
                else
                  22
            else
              if i < 182 then
                if i < 181 then
                  18
                else
                  19
              else
                if i < 183 then
                  3
                else
                  7
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  15
                else
                  11
              else
                if i < 187 then
                  27
                else
                  26
            else
              if i < 190 then
                if i < 189 then
                  24
                else
                  8
              else
                if i < 191 then
                  9
                else
                  1
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  17
                else
                  25
              else
                if i < 195 then
                  29
                else
                  13
            else
              if i < 198 then
                if i < 197 then
                  12
                else
                  28
              else
                if i < 199 then
                  30
                else
                  14
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  6
                else
                  22
              else
                if i < 203 then
                  20
                else
                  21
            else
              if i < 206 then
                if i < 205 then
                  5
                else
                  7
              else
                if i < 207 then
                  15
                else
                  11
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  27
                else
                  19
              else
                if i < 211 then
                  23
                else
                  31
            else
              if i < 214 then
                if i < 213 then
                  29
                else
                  25
              else
                if i < 215 then
                  24
                else
                  26
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  30
                else
                  14
              else
                if i < 219 then
                  12
                else
                  8
            else
              if i < 222 then
                if i < 221 then
                  10
                else
                  2
              else
                if i < 223 then
                  3
                else
                  1
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  17
                else
                  21
              else
                if i < 227 then
                  20
                else
                  22
            else
              if i < 230 then
                if i < 229 then
                  23
                else
                  19
              else
                if i < 231 then
                  18
                else
                  16
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  24
                else
                  25
              else
                if i < 235 then
                  9
                else
                  11
            else
              if i < 238 then
                if i < 237 then
                  27
                else
                  31
              else
                if i < 239 then
                  15
                else
                  13
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  5
                else
                  1
              else
                if i < 243 then
                  0
                else
                  2
            else
              if i < 246 then
                if i < 245 then
                  10
                else
                  8
              else
                if i < 247 then
                  12
                else
                  4
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  6
                else
                  7
              else
                if i < 251 then
                  23
                else
                  19
            else
              if i < 254 then
                if i < 253 then
                  3
                else
                  11
              else
                if i < 255 then
                  9
                else
                  if i < 256 then
                    25
                  else
                    27

private def bin13 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 14, 34, 72, 98, 162, 242]
          else
            [1, 23, 57, 79, 99, 137, 163, 191, 223, 241]
        else
          if i < 3 then
            [11, 71, 89, 125, 161, 221, 243]
          else
            [2, 24, 48, 80, 118, 134, 160, 182, 222, 252]
      else
        if i < 6 then
          if i < 5 then
            [13, 33, 139, 247]
          else
            [32, 46, 66, 100, 114, 138, 204, 240]
        else
          if i < 7 then
            [12, 70, 142, 200, 248]
          else
            [3, 31, 47, 65, 101, 119, 133, 159, 183, 205, 249]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 35, 73, 95, 155, 189, 219, 245]
          else
            [56, 78, 94, 116, 136, 164, 190, 234, 254]
        else
          if i < 11 then
            [10, 26, 76, 90, 124, 156, 220, 244]
          else
            [25, 43, 77, 91, 117, 135, 157, 185, 207, 235, 253]
      else
        if i < 14 then
          if i < 13 then
            [28, 68, 106, 140, 196, 218, 246]
          else
            [29, 45, 67, 115, 131, 165, 195, 239]
        else
          if i < 15 then
            [27, 69, 107, 123, 141, 199, 217]
          else
            [4, 30, 44, 64, 102, 120, 132, 158, 184, 206, 238]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [15, 59, 97, 153, 173, 231]
          else
            [22, 58, 112, 152, 174, 192, 224]
        else
          if i < 19 then
            [16, 88, 126, 144, 180, 230]
          else
            [17, 49, 81, 111, 151, 181, 209, 229, 251]
      else
        if i < 22 then
          if i < 21 then
            [20, 52, 86, 172, 202, 226]
          else
            [21, 53, 113, 175, 203, 225]
        else
          if i < 23 then
            [19, 51, 87, 109, 143, 179, 201, 227]
          else
            [18, 50, 82, 110, 176, 210, 228, 250]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 36, 60, 74, 96, 154, 170, 188, 214, 232]
          else
            [37, 55, 93, 129, 149, 167, 193, 213, 233, 255]
        else
          if i < 27 then
            [7, 41, 61, 75, 127, 145, 169, 187, 215]
          else
            [42, 92, 128, 150, 168, 186, 208, 236, 256]
      else
        if i < 30 then
          if i < 29 then
            [39, 85, 105, 171, 197]
          else
            [38, 54, 84, 104, 130, 148, 166, 194, 212]
        else
          if i < 31 then
            [6, 40, 62, 108, 122, 146, 178, 198, 216]
          else
            [5, 63, 83, 103, 121, 147, 177, 211, 237]

private def mask14 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  9
                else
                  25
            else
              if i < 14 then
                if i < 13 then
                  29
                else
                  13
              else
                if i < 15 then
                  5
                else
                  21
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  17
                else
                  19
              else
                if i < 19 then
                  23
                else
                  22
            else
              if i < 22 then
                if i < 21 then
                  6
                else
                  14
              else
                if i < 23 then
                  10
                else
                  2
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0
                else
                  16
              else
                if i < 27 then
                  20
                else
                  4
            else
              if i < 30 then
                if i < 29 then
                  12
                else
                  8
              else
                if i < 31 then
                  24
                else
                  28
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  29
                else
                  31
              else
                if i < 35 then
                  30
                else
                  14
            else
              if i < 38 then
                if i < 37 then
                  10
                else
                  2
              else
                if i < 39 then
                  6
                else
                  7
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  3
                else
                  11
              else
                if i < 43 then
                  27
                else
                  25
            else
              if i < 46 then
                if i < 45 then
                  9
                else
                  1
              else
                if i < 47 then
                  17
                else
                  21
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  20
                else
                  22
              else
                if i < 51 then
                  30
                else
                  28
            else
              if i < 54 then
                if i < 53 then
                  24
                else
                  26
              else
                if i < 55 then
                  18
                else
                  2
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  3
                else
                  19
              else
                if i < 59 then
                  23
                else
                  31
            else
              if i < 62 then
                if i < 61 then
                  29
                else
                  13
              else
                if i < 63 then
                  9
                else
                  8
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  0
                else
                  4
              else
                if i < 67 then
                  12
                else
                  14
            else
              if i < 70 then
                if i < 69 then
                  15
                else
                  7
              else
                if i < 71 then
                  6
                else
                  22
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  20
                else
                  28
              else
                if i < 75 then
                  29
                else
                  21
            else
              if i < 78 then
                if i < 77 then
                  5
                else
                  1
              else
                if i < 79 then
                  3
                else
                  19
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  23
                else
                  31
              else
                if i < 83 then
                  30
                else
                  26
            else
              if i < 86 then
                if i < 85 then
                  24
                else
                  16
              else
                if i < 87 then
                  17
                else
                  25
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  27
                else
                  11
              else
                if i < 91 then
                  10
                else
                  14
            else
              if i < 94 then
                if i < 93 then
                  6
                else
                  2
              else
                if i < 95 then
                  0
                else
                  1
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  3
                else
                  7
              else
                if i < 99 then
                  23
                else
                  22
            else
              if i < 102 then
                if i < 101 then
                  30
                else
                  31
              else
                if i < 103 then
                  15
                else
                  11
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  27
                else
                  25
              else
                if i < 107 then
                  24
                else
                  26
            else
              if i < 110 then
                if i < 109 then
                  18
                else
                  19
              else
                if i < 111 then
                  17
                else
                  1
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  9
                else
                  13
              else
                if i < 115 then
                  12
                else
                  14
            else
              if i < 118 then
                if i < 117 then
                  15
                else
                  11
              else
                if i < 119 then
                  27
                else
                  25
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  29
                else
                  21
              else
                if i < 123 then
                  5
                else
                  7
            else
              if i < 126 then
                if i < 125 then
                  6
                else
                  22
              else
                if i < 127 then
                  20
                else
                  28
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  30
                else
                  14
              else
                if i < 131 then
                  10
                else
                  8
            else
              if i < 134 then
                if i < 133 then
                  9
                else
                  1
              else
                if i < 135 then
                  3
                else
                  19
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  17
                else
                  16
              else
                if i < 139 then
                  0
                else
                  2
            else
              if i < 142 then
                if i < 141 then
                  18
                else
                  26
              else
                if i < 143 then
                  24
                else
                  25
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  27
                else
                  11
              else
                if i < 147 then
                  15
                else
                  13
            else
              if i < 150 then
                if i < 149 then
                  5
                else
                  1
              else
                if i < 151 then
                  17
                else
                  21
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  23
                else
                  19
              else
                if i < 155 then
                  3
                else
                  7
            else
              if i < 158 then
                if i < 157 then
                  6
                else
                  4
              else
                if i < 159 then
                  0
                else
                  8
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  24
                else
                  16
              else
                if i < 163 then
                  20
                else
                  22
            else
              if i < 166 then
                if i < 165 then
                  18
                else
                  26
              else
                if i < 167 then
                  27
                else
                  25
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  29
                else
                  28
              else
                if i < 171 then
                  30
                else
                  14
            else
              if i < 174 then
                if i < 173 then
                  10
                else
                  11
              else
                if i < 175 then
                  15
                else
                  31
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  23
                else
                  21
              else
                if i < 179 then
                  20
                else
                  4
            else
              if i < 182 then
                if i < 181 then
                  0
                else
                  1
              else
                if i < 183 then
                  17
                else
                  19
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  3
                else
                  7
              else
                if i < 187 then
                  6
                else
                  22
            else
              if i < 190 then
                if i < 189 then
                  18
                else
                  16
              else
                if i < 191 then
                  24
                else
                  8
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  9
                else
                  11
              else
                if i < 195 then
                  10
                else
                  26
            else
              if i < 198 then
                if i < 197 then
                  30
                else
                  14
              else
                if i < 199 then
                  15
                else
                  31
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  23
                else
                  19
              else
                if i < 203 then
                  17
                else
                  1
            else
              if i < 206 then
                if i < 205 then
                  3
                else
                  7
              else
                if i < 207 then
                  5
                else
                  13
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  12
                else
                  4
              else
                if i < 211 then
                  6
                else
                  14
            else
              if i < 214 then
                if i < 213 then
                  10
                else
                  2
              else
                if i < 215 then
                  0
                else
                  8
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  9
                else
                  25
              else
                if i < 219 then
                  24
                else
                  16
            else
              if i < 222 then
                if i < 221 then
                  18
                else
                  26
              else
                if i < 223 then
                  27
                else
                  31
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  29
                else
                  21
              else
                if i < 227 then
                  17
                else
                  19
            else
              if i < 230 then
                if i < 229 then
                  3
                else
                  1
              else
                if i < 231 then
                  5
                else
                  13
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  12
                else
                  4
              else
                if i < 235 then
                  20
                else
                  28
            else
              if i < 238 then
                if i < 237 then
                  30
                else
                  31
              else
                if i < 239 then
                  23
                else
                  21
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  29
                else
                  25
              else
                if i < 243 then
                  24
                else
                  16
            else
              if i < 246 then
                if i < 245 then
                  18
                else
                  26
              else
                if i < 247 then
                  27
                else
                  19
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  17
                else
                  1
              else
                if i < 251 then
                  5
                else
                  13
            else
              if i < 254 then
                if i < 253 then
                  9
                else
                  11
              else
                if i < 255 then
                  15
                else
                  if i < 256 then
                    31
                  else
                    29

private def bin14 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 24, 64, 94, 138, 158, 180, 214]
          else
            [1, 45, 77, 95, 111, 133, 149, 181, 203, 229, 249]
        else
          if i < 3 then
            [23, 37, 55, 93, 139, 213]
          else
            [2, 40, 56, 78, 96, 134, 154, 184, 204, 228]
      else
        if i < 6 then
          if i < 5 then
            [27, 65, 157, 179, 209, 233]
          else
            [14, 76, 122, 148, 206, 230, 250]
        else
          if i < 7 then
            [20, 38, 70, 92, 124, 156, 186, 210]
          else
            [3, 39, 69, 97, 123, 155, 185, 205]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 29, 63, 131, 159, 191, 215]
          else
            [10, 44, 62, 112, 132, 192, 216, 252]
        else
          if i < 11 then
            [22, 36, 90, 130, 172, 194, 212]
          else
            [41, 89, 103, 117, 145, 173, 193, 253]
      else
        if i < 14 then
          if i < 13 then
            [28, 66, 114, 208, 232]
          else
            [13, 61, 113, 147, 207, 231, 251]
        else
          if i < 15 then
            [21, 35, 67, 91, 115, 129, 171, 197, 211]
          else
            [4, 68, 102, 116, 146, 174, 198, 254]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [25, 85, 137, 161, 189, 219, 243]
          else
            [16, 46, 86, 110, 136, 150, 182, 202, 226, 248]
        else
          if i < 19 then
            [54, 108, 140, 164, 188, 220, 244]
          else
            [17, 57, 79, 109, 135, 153, 183, 201, 227, 247]
      else
        if i < 22 then
          if i < 21 then
            [26, 48, 72, 126, 162, 178, 234]
          else
            [15, 47, 75, 121, 151, 177, 225, 239]
        else
          if i < 23 then
            [19, 49, 71, 99, 125, 163, 187]
          else
            [18, 58, 80, 98, 152, 176, 200, 238]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 30, 52, 84, 106, 142, 160, 190, 218, 242]
          else
            [11, 43, 87, 105, 119, 143, 167, 217, 241]
        else
          if i < 27 then
            [7, 53, 83, 107, 141, 165, 195, 221, 245]
          else
            [42, 88, 104, 118, 144, 166, 222, 246]
      else
        if i < 30 then
          if i < 29 then
            [31, 51, 73, 127, 169, 235]
          else
            [12, 32, 60, 74, 120, 168, 224, 240, 256]
        else
          if i < 31 then
            [6, 34, 50, 82, 100, 128, 170, 196, 236]
          else
            [5, 33, 59, 81, 101, 175, 199, 223, 237, 255]

private def mask15 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  25
              else
                if i < 11 then
                  9
                else
                  11
            else
              if i < 14 then
                if i < 13 then
                  27
                else
                  19
              else
                if i < 15 then
                  17
                else
                  16
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  18
                else
                  2
              else
                if i < 19 then
                  0
                else
                  1
            else
              if i < 22 then
                if i < 21 then
                  3
                else
                  7
              else
                if i < 23 then
                  6
                else
                  22
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  23
                else
                  21
              else
                if i < 27 then
                  20
                else
                  28
            else
              if i < 30 then
                if i < 29 then
                  24
                else
                  26
              else
                if i < 31 then
                  10
                else
                  2
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  0
                else
                  8
              else
                if i < 35 then
                  12
                else
                  13
            else
              if i < 38 then
                if i < 37 then
                  29
                else
                  31
              else
                if i < 39 then
                  27
                else
                  25
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  17
                else
                  1
              else
                if i < 43 then
                  5
                else
                  21
            else
              if i < 46 then
                if i < 45 then
                  20
                else
                  4
              else
                if i < 47 then
                  0
                else
                  2
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  6
                else
                  22
              else
                if i < 51 then
                  18
                else
                  26
            else
              if i < 54 then
                if i < 53 then
                  24
                else
                  25
              else
                if i < 55 then
                  9
                else
                  13
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  29
                else
                  31
              else
                if i < 59 then
                  23
                else
                  19
            else
              if i < 62 then
                if i < 61 then
                  3
                else
                  7
              else
                if i < 63 then
                  5
                else
                  4
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  20
                else
                  21
              else
                if i < 67 then
                  17
                else
                  25
            else
              if i < 70 then
                if i < 69 then
                  24
                else
                  28
              else
                if i < 71 then
                  29
                else
                  13
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  15
                else
                  14
              else
                if i < 75 then
                  10
                else
                  2
            else
              if i < 78 then
                if i < 77 then
                  0
                else
                  16
              else
                if i < 79 then
                  18
                else
                  22
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  6
                else
                  7
              else
                if i < 83 then
                  5
                else
                  21
            else
              if i < 86 then
                if i < 85 then
                  29
                else
                  13
              else
                if i < 87 then
                  9
                else
                  25
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  17
                else
                  1
              else
                if i < 91 then
                  3
                else
                  19
            else
              if i < 94 then
                if i < 93 then
                  27
                else
                  31
              else
                if i < 95 then
                  30
                else
                  26
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  18
                else
                  22
              else
                if i < 99 then
                  20
                else
                  28
            else
              if i < 102 then
                if i < 101 then
                  29
                else
                  13
              else
                if i < 103 then
                  12
                else
                  14
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  15
                else
                  11
              else
                if i < 107 then
                  9
                else
                  25
            else
              if i < 110 then
                if i < 109 then
                  17
                else
                  16
              else
                if i < 111 then
                  24
                else
                  8
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  10
                else
                  2
              else
                if i < 115 then
                  0
                else
                  4
            else
              if i < 118 then
                if i < 117 then
                  12
                else
                  13
              else
                if i < 119 then
                  5
                else
                  21
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  23
                else
                  31
              else
                if i < 123 then
                  27
                else
                  19
            else
              if i < 126 then
                if i < 125 then
                  3
                else
                  7
              else
                if i < 127 then
                  6
                else
                  14
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  10
                else
                  8
              else
                if i < 131 then
                  24
                else
                  16
            else
              if i < 134 then
                if i < 133 then
                  18
                else
                  22
              else
                if i < 135 then
                  20
                else
                  21
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  23
                else
                  31
              else
                if i < 139 then
                  30
                else
                  26
            else
              if i < 142 then
                if i < 141 then
                  10
                else
                  8
              else
                if i < 143 then
                  24
                else
                  25
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  17
                else
                  19
              else
                if i < 147 then
                  27
                else
                  11
            else
              if i < 150 then
                if i < 149 then
                  3
                else
                  1
              else
                if i < 151 then
                  5
                else
                  4
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  6
                else
                  2
              else
                if i < 155 then
                  10
                else
                  14
            else
              if i < 158 then
                if i < 157 then
                  30
                else
                  26
              else
                if i < 159 then
                  24
                else
                  8
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  12
                else
                  13
              else
                if i < 163 then
                  15
                else
                  7
            else
              if i < 166 then
                if i < 165 then
                  23
                else
                  22
              else
                if i < 167 then
                  18
                else
                  16
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  0
                else
                  4
              else
                if i < 171 then
                  5
                else
                  21
            else
              if i < 174 then
                if i < 173 then
                  29
                else
                  31
              else
                if i < 175 then
                  27
                else
                  25
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  17
                else
                  19
              else
                if i < 179 then
                  3
                else
                  11
            else
              if i < 182 then
                if i < 181 then
                  10
                else
                  2
              else
                if i < 183 then
                  18
                else
                  26
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  30
                else
                  22
              else
                if i < 187 then
                  20
                else
                  28
            else
              if i < 190 then
                if i < 189 then
                  12
                else
                  8
              else
                if i < 191 then
                  0
                else
                  1
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  9
                else
                  13
              else
                if i < 195 then
                  15
                else
                  14
            else
              if i < 198 then
                if i < 197 then
                  10
                else
                  26
              else
                if i < 199 then
                  18
                else
                  2
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  6
                else
                  22
              else
                if i < 203 then
                  23
                else
                  31
            else
              if i < 206 then
                if i < 205 then
                  29
                else
                  25
              else
                if i < 207 then
                  9
                else
                  11
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  27
                else
                  19
              else
                if i < 211 then
                  3
                else
                  7
            else
              if i < 214 then
                if i < 213 then
                  6
                else
                  22
              else
                if i < 215 then
                  23
                else
                  31
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  29
                else
                  21
              else
                if i < 219 then
                  20
                else
                  4
            else
              if i < 222 then
                if i < 221 then
                  0
                else
                  2
              else
                if i < 223 then
                  10
                else
                  8
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  9
                else
                  25
              else
                if i < 227 then
                  24
                else
                  26
            else
              if i < 230 then
                if i < 229 then
                  30
                else
                  22
              else
                if i < 231 then
                  18
                else
                  19
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  3
                else
                  11
              else
                if i < 235 then
                  15
                else
                  14
            else
              if i < 238 then
                if i < 237 then
                  12
                else
                  13
              else
                if i < 239 then
                  5
                else
                  7
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  23
                else
                  21
              else
                if i < 243 then
                  17
                else
                  16
            else
              if i < 246 then
                if i < 245 then
                  0
                else
                  2
              else
                if i < 247 then
                  10
                else
                  8
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  24
                else
                  28
              else
                if i < 251 then
                  20
                else
                  4
            else
              if i < 254 then
                if i < 253 then
                  5
                else
                  13
              else
                if i < 255 then
                  29
                else
                  if i < 256 then
                    21
                  else
                    17

private def bin15 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 18, 32, 46, 76, 114, 168, 190, 220, 244]
          else
            [1, 19, 41, 89, 149, 191]
        else
          if i < 3 then
            [17, 31, 47, 75, 113, 153, 181, 199, 221, 245]
          else
            [2, 20, 60, 90, 124, 148, 178, 210, 232]
      else
        if i < 6 then
          if i < 5 then
            [45, 63, 115, 151, 169, 219, 251]
          else
            [42, 62, 82, 118, 150, 170, 238, 252]
        else
          if i < 7 then
            [22, 48, 80, 126, 152, 200, 212]
          else
            [3, 21, 61, 81, 125, 163, 211, 239]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [33, 111, 129, 141, 159, 189, 223, 247]
          else
            [10, 54, 86, 106, 192, 206, 224]
        else
          if i < 11 then
            [30, 74, 112, 128, 140, 154, 180, 196, 222, 246]
          else
            [11, 105, 147, 179, 207, 233]
      else
        if i < 14 then
          if i < 13 then
            [34, 102, 116, 160, 188, 236]
          else
            [35, 55, 71, 85, 101, 117, 161, 193, 237, 253]
        else
          if i < 15 then
            [73, 103, 127, 155, 195, 235]
          else
            [4, 72, 104, 162, 194, 234]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [15, 77, 109, 131, 167, 243]
          else
            [14, 40, 66, 88, 108, 144, 176, 242, 256]
        else
          if i < 19 then
            [16, 50, 78, 96, 132, 166, 182, 198, 230]
          else
            [13, 59, 91, 123, 145, 177, 209, 231]
      else
        if i < 22 then
          if i < 21 then
            [26, 44, 64, 98, 134, 186, 218, 250]
          else
            [25, 43, 65, 83, 119, 135, 171, 217, 241, 255]
        else
          if i < 23 then
            [23, 49, 79, 97, 133, 165, 185, 201, 213, 229]
          else
            [24, 58, 120, 136, 164, 202, 214, 240]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 28, 52, 68, 110, 130, 142, 158, 226, 248]
          else
            [9, 39, 53, 67, 87, 107, 143, 175, 205, 225]
        else
          if i < 27 then
            [7, 29, 51, 95, 139, 157, 183, 197, 227]
          else
            [12, 38, 92, 122, 146, 174, 208]
      else
        if i < 30 then
          if i < 29 then
            [27, 69, 99, 187, 249]
          else
            [36, 56, 70, 84, 100, 172, 204, 216, 254]
        else
          if i < 31 then
            [6, 94, 138, 156, 184, 228]
          else
            [5, 37, 57, 93, 121, 137, 173, 203, 215]

private def mask16 (i : Nat) : Nat :=
  if i < 128 then
    if i < 64 then
      if i < 32 then
        if i < 16 then
          if i < 8 then
            if i < 4 then
              if i < 2 then
                if i < 1 then
                  0
                else
                  1
              else
                if i < 3 then
                  3
                else
                  7
            else
              if i < 6 then
                if i < 5 then
                  15
                else
                  31
              else
                if i < 7 then
                  30
                else
                  26
          else
            if i < 12 then
              if i < 10 then
                if i < 9 then
                  24
                else
                  8
              else
                if i < 11 then
                  12
                else
                  28
            else
              if i < 14 then
                if i < 13 then
                  20
                else
                  4
              else
                if i < 15 then
                  6
                else
                  14
        else
          if i < 24 then
            if i < 20 then
              if i < 18 then
                if i < 17 then
                  10
                else
                  11
              else
                if i < 19 then
                  15
                else
                  7
            else
              if i < 22 then
                if i < 21 then
                  23
                else
                  21
              else
                if i < 23 then
                  5
                else
                  1
          else
            if i < 28 then
              if i < 26 then
                if i < 25 then
                  0
                else
                  2
              else
                if i < 27 then
                  3
                else
                  19
            else
              if i < 30 then
                if i < 29 then
                  17
                else
                  16
              else
                if i < 31 then
                  24
                else
                  26
      else
        if i < 48 then
          if i < 40 then
            if i < 36 then
              if i < 34 then
                if i < 33 then
                  30
                else
                  31
              else
                if i < 35 then
                  15
                else
                  14
            else
              if i < 38 then
                if i < 37 then
                  6
                else
                  7
              else
                if i < 39 then
                  23
                else
                  22
          else
            if i < 44 then
              if i < 42 then
                if i < 41 then
                  18
                else
                  2
              else
                if i < 43 then
                  10
                else
                  11
            else
              if i < 46 then
                if i < 45 then
                  3
                else
                  19
              else
                if i < 47 then
                  17
                else
                  25
        else
          if i < 56 then
            if i < 52 then
              if i < 50 then
                if i < 49 then
                  27
                else
                  31
              else
                if i < 51 then
                  29
                else
                  28
            else
              if i < 54 then
                if i < 53 then
                  24
                else
                  16
              else
                if i < 55 then
                  20
                else
                  21
          else
            if i < 60 then
              if i < 58 then
                if i < 57 then
                  23
                else
                  22
              else
                if i < 59 then
                  18
                else
                  2
            else
              if i < 62 then
                if i < 61 then
                  10
                else
                  14
              else
                if i < 63 then
                  15
                else
                  13
    else
      if i < 96 then
        if i < 80 then
          if i < 72 then
            if i < 68 then
              if i < 66 then
                if i < 65 then
                  12
                else
                  4
              else
                if i < 67 then
                  6
                else
                  7
            else
              if i < 70 then
                if i < 69 then
                  3
                else
                  19
              else
                if i < 71 then
                  17
                else
                  25
          else
            if i < 76 then
              if i < 74 then
                if i < 73 then
                  29
                else
                  28
              else
                if i < 75 then
                  30
                else
                  14
            else
              if i < 78 then
                if i < 77 then
                  15
                else
                  13
              else
                if i < 79 then
                  5
                else
                  4
        else
          if i < 88 then
            if i < 84 then
              if i < 82 then
                if i < 81 then
                  0
                else
                  8
              else
                if i < 83 then
                  9
                else
                  11
            else
              if i < 86 then
                if i < 85 then
                  27
                else
                  31
              else
                if i < 87 then
                  23
                else
                  7
          else
            if i < 92 then
              if i < 90 then
                if i < 89 then
                  3
                else
                  2
              else
                if i < 91 then
                  10
                else
                  14
            else
              if i < 94 then
                if i < 93 then
                  15
                else
                  13
              else
                if i < 95 then
                  12
                else
                  28
      else
        if i < 112 then
          if i < 104 then
            if i < 100 then
              if i < 98 then
                if i < 97 then
                  24
                else
                  26
              else
                if i < 99 then
                  30
                else
                  22
            else
              if i < 102 then
                if i < 101 then
                  18
                else
                  16
              else
                if i < 103 then
                  20
                else
                  4
          else
            if i < 108 then
              if i < 106 then
                if i < 105 then
                  0
                else
                  8
              else
                if i < 107 then
                  10
                else
                  11
            else
              if i < 110 then
                if i < 109 then
                  3
                else
                  7
              else
                if i < 111 then
                  23
                else
                  21
        else
          if i < 120 then
            if i < 116 then
              if i < 114 then
                if i < 113 then
                  17
                else
                  19
              else
                if i < 115 then
                  27
                else
                  26
            else
              if i < 118 then
                if i < 117 then
                  30
                else
                  31
              else
                if i < 119 then
                  15
                else
                  11
          else
            if i < 124 then
              if i < 122 then
                if i < 121 then
                  3
                else
                  2
              else
                if i < 123 then
                  0
                else
                  4
            else
              if i < 126 then
                if i < 125 then
                  6
                else
                  14
              else
                if i < 127 then
                  12
                else
                  13
  else
    if i < 192 then
      if i < 160 then
        if i < 144 then
          if i < 136 then
            if i < 132 then
              if i < 130 then
                if i < 129 then
                  29
                else
                  31
              else
                if i < 131 then
                  30
                else
                  28
            else
              if i < 134 then
                if i < 133 then
                  20
                else
                  21
              else
                if i < 135 then
                  23
                else
                  22
          else
            if i < 140 then
              if i < 138 then
                if i < 137 then
                  18
                else
                  26
              else
                if i < 139 then
                  24
                else
                  25
            else
              if i < 142 then
                if i < 141 then
                  27
                else
                  19
              else
                if i < 143 then
                  17
                else
                  1
        else
          if i < 152 then
            if i < 148 then
              if i < 146 then
                if i < 145 then
                  5
                else
                  7
              else
                if i < 147 then
                  3
                else
                  2
            else
              if i < 150 then
                if i < 149 then
                  6
                else
                  4
              else
                if i < 151 then
                  20
                else
                  21
          else
            if i < 156 then
              if i < 154 then
                if i < 153 then
                  29
                else
                  25
              else
                if i < 155 then
                  24
                else
                  26
            else
              if i < 158 then
                if i < 157 then
                  27
                else
                  31
              else
                if i < 159 then
                  15
                else
                  13
      else
        if i < 176 then
          if i < 168 then
            if i < 164 then
              if i < 162 then
                if i < 161 then
                  5
                else
                  4
              else
                if i < 163 then
                  20
                else
                  22
            else
              if i < 166 then
                if i < 165 then
                  6
                else
                  14
              else
                if i < 167 then
                  10
                else
                  8
          else
            if i < 172 then
              if i < 170 then
                if i < 169 then
                  12
                else
                  28
              else
                if i < 171 then
                  29
                else
                  25
            else
              if i < 174 then
                if i < 173 then
                  17
                else
                  16
              else
                if i < 175 then
                  18
                else
                  2
        else
          if i < 184 then
            if i < 180 then
              if i < 178 then
                if i < 177 then
                  3
                else
                  11
              else
                if i < 179 then
                  27
                else
                  31
            else
              if i < 182 then
                if i < 181 then
                  23
                else
                  7
              else
                if i < 183 then
                  6
                else
                  4
          else
            if i < 188 then
              if i < 186 then
                if i < 185 then
                  0
                else
                  1
              else
                if i < 187 then
                  5
                else
                  13
            else
              if i < 190 then
                if i < 189 then
                  15
                else
                  14
              else
                if i < 191 then
                  30
                else
                  22
    else
      if i < 224 then
        if i < 208 then
          if i < 200 then
            if i < 196 then
              if i < 194 then
                if i < 193 then
                  18
                else
                  19
              else
                if i < 195 then
                  3
                else
                  7
            else
              if i < 198 then
                if i < 197 then
                  23
                else
                  21
              else
                if i < 199 then
                  17
                else
                  16
          else
            if i < 204 then
              if i < 202 then
                if i < 201 then
                  0
                else
                  4
              else
                if i < 203 then
                  20
                else
                  28
            else
              if i < 206 then
                if i < 205 then
                  12
                else
                  8
              else
                if i < 207 then
                  24
                else
                  26
        else
          if i < 216 then
            if i < 212 then
              if i < 210 then
                if i < 209 then
                  27
                else
                  31
              else
                if i < 211 then
                  29
                else
                  13
            else
              if i < 214 then
                if i < 213 then
                  5
                else
                  21
              else
                if i < 215 then
                  23
                else
                  19
          else
            if i < 220 then
              if i < 218 then
                if i < 217 then
                  3
                else
                  11
              else
                if i < 219 then
                  15
                else
                  14
            else
              if i < 222 then
                if i < 221 then
                  30
                else
                  26
              else
                if i < 223 then
                  10
                else
                  8
      else
        if i < 240 then
          if i < 232 then
            if i < 228 then
              if i < 226 then
                if i < 225 then
                  0
                else
                  4
              else
                if i < 227 then
                  6
                else
                  7
            else
              if i < 230 then
                if i < 229 then
                  5
                else
                  1
              else
                if i < 231 then
                  3
                else
                  11
          else
            if i < 236 then
              if i < 234 then
                if i < 233 then
                  27
                else
                  25
              else
                if i < 235 then
                  17
                else
                  16
            else
              if i < 238 then
                if i < 237 then
                  20
                else
                  28
              else
                if i < 239 then
                  24
                else
                  8
        else
          if i < 248 then
            if i < 244 then
              if i < 242 then
                if i < 241 then
                  9
                else
                  13
              else
                if i < 243 then
                  29
                else
                  31
            else
              if i < 246 then
                if i < 245 then
                  30
                else
                  26
              else
                if i < 247 then
                  10
                else
                  14
          else
            if i < 252 then
              if i < 250 then
                if i < 249 then
                  6
                else
                  4
              else
                if i < 251 then
                  0
                else
                  1
            else
              if i < 254 then
                if i < 253 then
                  3
                else
                  11
              else
                if i < 255 then
                  27
                else
                  if i < 256 then
                    19
                  else
                    23

private def bin16 (i : Nat) : List Nat :=
  if i < 16 then
    if i < 8 then
      if i < 4 then
        if i < 2 then
          if i < 1 then
            [0, 24, 80, 104, 122, 184, 200, 224, 250]
          else
            [1, 23, 143, 185, 229, 251]
        else
          if i < 3 then
            [25, 41, 59, 89, 121, 147, 175]
          else
            [2, 26, 44, 68, 88, 108, 120, 146, 176, 194, 216, 230, 252]
      else
        if i < 6 then
          if i < 5 then
            [13, 65, 79, 103, 123, 149, 161, 183, 201, 225, 249]
          else
            [22, 78, 144, 160, 186, 212, 228]
        else
          if i < 7 then
            [14, 36, 66, 124, 148, 164, 182, 226, 248]
          else
            [3, 19, 37, 67, 87, 109, 145, 181, 195, 227]
    else
      if i < 12 then
        if i < 10 then
          if i < 9 then
            [9, 81, 105, 167, 205, 223, 239]
          else
            [82, 240]
        else
          if i < 11 then
            [16, 42, 60, 90, 106, 166, 222, 246]
          else
            [17, 43, 83, 107, 119, 177, 217, 231, 253]
      else
        if i < 14 then
          if i < 13 then
            [10, 64, 94, 126, 168, 204]
          else
            [63, 77, 93, 127, 159, 187, 211, 241]
        else
          if i < 15 then
            [15, 35, 61, 75, 91, 125, 165, 189, 219, 247]
          else
            [4, 18, 34, 62, 76, 92, 118, 158, 188, 218]
  else
    if i < 24 then
      if i < 20 then
        if i < 18 then
          if i < 17 then
            [29, 53, 101, 173, 199, 235]
          else
            [28, 46, 70, 112, 142, 172, 198, 234]
        else
          if i < 19 then
            [40, 58, 100, 136, 174, 192]
          else
            [27, 45, 69, 113, 141, 193, 215, 255]
      else
        if i < 22 then
          if i < 21 then
            [12, 54, 102, 132, 150, 162, 202, 236]
          else
            [21, 55, 111, 133, 151, 197, 213]
        else
          if i < 23 then
            [39, 57, 99, 135, 163, 191]
          else
            [20, 38, 56, 86, 110, 134, 180, 196, 214, 256]
    else
      if i < 28 then
        if i < 26 then
          if i < 25 then
            [8, 30, 52, 96, 138, 154, 206, 238]
          else
            [47, 71, 139, 153, 171, 233]
        else
          if i < 27 then
            [7, 31, 97, 115, 137, 155, 207, 221, 245]
          else
            [48, 84, 114, 140, 156, 178, 208, 232, 254]
      else
        if i < 30 then
          if i < 29 then
            [11, 51, 73, 95, 131, 169, 203, 237]
          else
            [50, 72, 128, 152, 170, 210, 242]
        else
          if i < 31 then
            [6, 32, 74, 98, 116, 130, 190, 220, 244]
          else
            [5, 33, 49, 85, 117, 129, 157, 179, 209, 243]

def mask (a : Fin 17) (i : Nat) : BitVec 5 :=
  BitVec.ofNat 5 (
    if a.val < 8 then
      if a.val < 4 then
        if a.val < 2 then
          if a.val < 1 then
            mask0 i
          else
            mask1 i
        else
          if a.val < 3 then
            mask2 i
          else
            mask3 i
      else
        if a.val < 6 then
          if a.val < 5 then
            mask4 i
          else
            mask5 i
        else
          if a.val < 7 then
            mask6 i
          else
            mask7 i
    else
      if a.val < 12 then
        if a.val < 10 then
          if a.val < 9 then
            mask8 i
          else
            mask9 i
        else
          if a.val < 11 then
            mask10 i
          else
            mask11 i
      else
        if a.val < 14 then
          if a.val < 13 then
            mask12 i
          else
            mask13 i
        else
          if a.val < 15 then
            mask14 i
          else
            if a.val < 16 then
              mask15 i
            else
              mask16 i)

def bin (a : Fin 17) (label : BitVec 5) : List Nat :=
  if a.val < 8 then
    if a.val < 4 then
      if a.val < 2 then
        if a.val < 1 then
          bin0 label.toNat
        else
          bin1 label.toNat
      else
        if a.val < 3 then
          bin2 label.toNat
        else
          bin3 label.toNat
    else
      if a.val < 6 then
        if a.val < 5 then
          bin4 label.toNat
        else
          bin5 label.toNat
      else
        if a.val < 7 then
          bin6 label.toNat
        else
          bin7 label.toNat
  else
    if a.val < 12 then
      if a.val < 10 then
        if a.val < 9 then
          bin8 label.toNat
        else
          bin9 label.toNat
      else
        if a.val < 11 then
          bin10 label.toNat
        else
          bin11 label.toNat
    else
      if a.val < 14 then
        if a.val < 13 then
          bin12 label.toNat
        else
          bin13 label.toNat
      else
        if a.val < 15 then
          bin14 label.toNat
        else
          if a.val < 16 then
            bin15 label.toNat
          else
            bin16 label.toNat

end Tangrams.ConcreteRange
