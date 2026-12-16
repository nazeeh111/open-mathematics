import OrderForest

namespace ThreeRows.Physical
open MapFolding

set_option maxHeartbeats 80000000
set_option maxRecDepth 100000

-- Bits are stored in physical traversal order, least significant first.
private def bit112 (i : Nat) :=
  (0x164d591ce4d59349b2a6c4eb2a6c852a2f0252a31b920a2f0252a2f05ad5d0fdad5d7993b5d0fdad5d0ffc3b92fbc3b5a712eb92fbc3b92f03c46d043c453e1e606d043c46d0 >>> i) % 2

def forward112 := readLabels 112 ((List.range 557).map bit112).toArray

theorem labels112 :
    (List.range 557).map bit112 =
  [0,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,0,0,1,
    0,0,0,0,0,1,0,1,1,0,1,1,0,0,0,0,0,0,1,1,0,0,1,1,1,1,0,
    0,0,0,1,1,1,1,1,0,0,1,0,1,0,0,0,1,0,0,0,1,1,1,1,0,0,0,
    0,1,0,0,0,0,0,1,0,1,1,0,1,1,0,0,0,1,0,0,0,1,1,1,1,0,0,
    0,0,0,0,1,1,1,1,0,1,0,0,1,0,0,1,1,1,0,1,1,1,0,0,0,0,1,
    1,1,1,0,1,1,1,1,1,0,1,0,0,1,0,0,1,1,1,0,1,0,1,1,1,0,1,
    0,0,1,0,0,0,1,1,1,0,0,1,0,1,1,0,1,0,1,1,0,1,1,1,0,0,0,
    0,1,1,1,1,0,1,1,1,1,1,0,1,0,0,1,0,0,1,1,1,0,1,1,1,0,0,
    0,0,1,1,1,1,1,1,1,1,1,1,0,0,0,0,1,0,1,1,1,0,1,0,1,0,1,
    1,0,1,0,1,1,0,1,1,1,1,1,1,0,0,0,0,1,0,1,1,1,0,1,0,1,1,
    0,1,1,1,0,0,1,0,0,1,1,0,0,1,1,1,1,0,1,0,1,1,1,0,1,0,1,
    0,1,1,0,1,0,1,1,0,1,1,1,1,1,1,0,0,0,0,1,0,1,1,1,0,1,0,
    1,0,1,1,0,1,0,1,1,0,1,0,0,0,0,0,1,1,1,1,0,1,0,0,0,1,0,
    1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,0,0,1,1,1,1,0,1,0,0,0,1,
    0,1,0,0,0,0,0,1,0,0,1,0,0,1,1,1,0,1,1,0,0,0,1,1,0,0,0,
    1,0,1,0,1,0,0,1,0,1,0,0,1,0,0,0,0,0,0,1,1,1,1,0,1,0,0,
    0,1,0,1,0,1,0,0,1,0,1,0,0,0,0,1,0,0,1,1,0,1,1,0,0,1,0,
    1,0,1,0,0,1,1,0,1,0,1,1,1,0,0,1,0,0,0,1,1,0,1,1,0,0,1,
    0,1,0,1,0,0,1,1,0,1,1,0,0,1,0,0,1,0,1,1,0,0,1,0,0,1,1,
    0,1,0,1,0,1,1,0,0,1,0,0,1,1,1,0,0,1,1,1,0,0,0,1,0,0,1,
    1,0,1,0,1,0,1,1,0,0,1,0,0,1,1,0,1] := by decide +kernel

private def quick112 : Assignment 112 where
  horizontalMountain := fun (r,j) =>
    bit112 (r.val * 223 + 2*j.val + (if j.val+1 < 112 then 1 else 0)) == 0
  verticalMountain := fun (r,j) =>
    bit112 (r.val * 223 + (if r.val < 2 then 2*j.val else j.val)) == 0

private theorem at112 (f : Nat → Nat) (k : Nat) (h : k < 557) :
    ((List.range 557).map f).toArray[k]! = f k := by
  simp [getElem!_pos,h]

private theorem input112 : forward112 = quick112 := by
  have ext (x y : Assignment 112) (h : x.horizontalMountain = y.horizontalMountain)
      (v : x.verticalMountain = y.verticalMountain) : x = y := by
    cases x; cases y; simp_all only [Assignment.mk.injEq, and_self]
  apply ext
  · funext ⟨r,j⟩
    have a : r.val * (2 * 112 - 1) + 2*j.val + (if j.val+1 < 112 then 1 else 0) < 557 := by
      split <;> omega
    simp only [forward112,readLabels,at112 bit112 _ a,quick112] <;> rfl
  · funext ⟨r,j⟩
    have a : r.val * (2 * 112 - 1) + (if r.val < 2 then 2*j.val else j.val) < 557 := by
      split <;> omega
    simp only [forward112,readLabels,at112 bit112 _ a,quick112] <;> rfl

private def rank112 (x : Cell 112) :=
  (0x2818121a0c828522a248e8724a26938b25a2e9b8da5e3e9f9a2ce67b411aaa5dad166bc54a399ad278b89c2f27abda030282c5a2b0692c9a8b369ad1a934aa5d228f349bd124f2483c522f0481c01eef479b81c6f069b311ea85eac96eb85cad96aba55a30fe7c2f9b0de5c2d9609e4c258e07648158a016180d8200e040107424150b0344c2d230f47c411b144ac71331a4d4613d20504c56220d1489422bd60bf5324594d577395cce96f3e5fd19874462509914a685399d4f6654da64ce793b9c50e51238444e210f8c3fdf0df7439dc8ef6a32d20a75f2c55887432b55c854422d007b301acd0673815ca037200fc78471609c18170a04c380300878220e108884a2e188c88a421a948aa7232988ea763cb193a9e4fa712a964da8186c052a4992d66cb69daea6ebe9fb1a86c2a3b1e90caa5b2ea0cfa634ea7cc27f4097cb257208fc72170c8dbf1f6dc75bb1b6d86bb2126a460b0946984ca89429a4ba518e783b9d0c66439950a634219106630178904620078403e00 >>> (9 * index x)) % 512

private def inverse112 (i : Nat) :=
  (0x1b8e150a78bc6233168ac6a3b12512b476341a8e954a5522ad58a389c723714532a47236198f07a32188f95ca188c7a3f10502bc7e3017900822e15911689b86c8a430e4f2c5649d4e2cc862c16909609f87c82470c85c924b0a4d2d48a2a149196c9984c9a4f0883ca257044a2ec92261392170974b2e5749582caa53064c2dc8e2812928962411931789381cb273369bce25b02492f49a220a96990c7288783e506023dff3099be1f6fc7ebe9f33298bf91cc161225148d7bcd25f00482fc9e200e86832522b960b25629860361c0b950aa16109397c9180cba6af64331588874622d10c36332594857acea76f44232cb61409970ba1207981a07f78cfa7af2413359c814033cbe1008979988379cf27ef077d0282ee3f344c20e06989a47d76d0a86ec75d128ee83c35cca0a05991a87b3d355ac7974d1a8aea3e34cc60c04998ce08039a1b07773d2292e63b364d206029a8d604009b9bc7171d3296e43a36db87339374da02019b1b47572d2a9ae270d3a9ee03837cde00 >>> (9 * i)) % 512

-- Endpoint pairs in rank coordinates, nested by containment.
private def forest112 : Side → Forest
  | .right =>
    (.node 0 31 (.node 1 30 (.node 2 29 (.node 3 28 (.node 4 7 (.node 5 6 .nil .nil) (.node 8
    27 (.node 9 26 (.node 10 25 (.node 11 24 (.node 12 23 (.node 13 22 (.node 14 17 (.node
    15 16 .nil .nil) (.node 18 21 (.node 19 20 .nil .nil) .nil)) .nil) .nil) .nil) .nil)
    .nil) .nil)) .nil) .nil) .nil) (.node 32 35 (.node 33 34 .nil .nil) (.node 36 47 (.node
    37 46 (.node 38 45 (.node 39 44 (.node 40 43 (.node 41 42 .nil .nil) .nil) .nil) .nil)
    .nil) (.node 48 51 (.node 49 50 .nil .nil) (.node 52 83 (.node 53 82 (.node 54 81
    (.node 55 80 (.node 56 75 (.node 57 74 (.node 58 73 (.node 59 72 (.node 60 71 (.node 61
    70 (.node 62 65 (.node 63 64 .nil .nil) (.node 66 69 (.node 67 68 .nil .nil) .nil))
    .nil) .nil) .nil) .nil) .nil) (.node 76 79 (.node 77 78 .nil .nil) .nil)) .nil) .nil)
    .nil) (.node 84 115 (.node 85 114 (.node 86 113 (.node 87 112 (.node 88 91 (.node 89 90
    .nil .nil) (.node 92 111 (.node 93 110 (.node 94 109 (.node 95 108 (.node 96 107 (.node
    97 106 (.node 98 101 (.node 99 100 .nil .nil) (.node 102 105 (.node 103 104 .nil .nil)
    .nil)) .nil) .nil) .nil) .nil) .nil) .nil)) .nil) .nil) .nil) (.node 116 119 (.node 117
    118 .nil .nil) (.node 120 199 (.node 121 198 (.node 122 129 (.node 123 128 (.node 124
    127 (.node 125 126 .nil .nil) .nil) .nil) (.node 130 197 (.node 131 196 (.node 132 175
    (.node 133 174 (.node 134 173 (.node 135 172 (.node 136 139 (.node 137 138 .nil .nil)
    (.node 140 171 (.node 141 170 (.node 142 169 (.node 143 168 (.node 144 167 (.node 145
    166 (.node 146 165 (.node 147 164 (.node 148 151 (.node 149 150 .nil .nil) (.node 152
    163 (.node 153 162 (.node 154 161 (.node 155 160 (.node 156 159 (.node 157 158 .nil
    .nil) .nil) .nil) .nil) .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil))
    .nil) .nil) .nil) (.node 176 191 (.node 177 190 (.node 178 189 (.node 179 188 (.node
    180 187 (.node 181 186 (.node 182 185 (.node 183 184 .nil .nil) .nil) .nil) .nil) .nil)
    .nil) .nil) (.node 192 195 (.node 193 194 .nil .nil) .nil))) .nil) .nil)) .nil) (.node
    200 215 (.node 201 214 (.node 202 213 (.node 203 212 (.node 204 211 (.node 205 210
    (.node 206 209 (.node 207 208 .nil .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 216
    219 (.node 217 218 .nil .nil) (.node 220 251 (.node 221 250 (.node 222 249 (.node 223
    248 (.node 224 243 (.node 225 242 (.node 226 241 (.node 227 240 (.node 228 239 (.node
    229 238 (.node 230 233 (.node 231 232 .nil .nil) (.node 234 237 (.node 235 236 .nil
    .nil) .nil)) .nil) .nil) .nil) .nil) .nil) (.node 244 247 (.node 245 246 .nil .nil)
    .nil)) .nil) .nil) .nil) (.node 252 283 (.node 253 282 (.node 254 281 (.node 255 280
    (.node 256 259 (.node 257 258 .nil .nil) (.node 260 279 (.node 261 278 (.node 262 277
    (.node 263 276 (.node 264 275 (.node 265 274 (.node 266 269 (.node 267 268 .nil .nil)
    (.node 270 273 (.node 271 272 .nil .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil))
    .nil) .nil) .nil) (.node 284 287 (.node 285 286 .nil .nil) (.node 288 299 (.node 289
    298 (.node 290 297 (.node 291 296 (.node 292 295 (.node 293 294 .nil .nil) .nil) .nil)
    .nil) .nil) (.node 300 303 (.node 301 302 .nil .nil) (.node 304 335 (.node 305 334
    (.node 306 333 (.node 307 332 (.node 308 327 (.node 309 326 (.node 310 325 (.node 311
    324 (.node 312 323 (.node 313 322 (.node 314 317 (.node 315 316 .nil .nil) (.node 318
    321 (.node 319 320 .nil .nil) .nil)) .nil) .nil) .nil) .nil) .nil) (.node 328 331
    (.node 329 330 .nil .nil) .nil)) .nil) .nil) .nil) .nil))))))))))))))))
  | .left =>
    (.node 6 9 (.node 7 8 .nil .nil) (.node 10 41 (.node 11 40 (.node 12 39 (.node 13 38 (.node
    14 33 (.node 15 32 (.node 16 31 (.node 17 30 (.node 18 29 (.node 19 28 (.node 20 23
    (.node 21 22 .nil .nil) (.node 24 27 (.node 25 26 .nil .nil) .nil)) .nil) .nil) .nil)
    .nil) .nil) (.node 34 37 (.node 35 36 .nil .nil) .nil)) .nil) .nil) .nil) (.node 42 73
    (.node 43 72 (.node 44 71 (.node 45 70 (.node 46 49 (.node 47 48 .nil .nil) (.node 50
    69 (.node 51 68 (.node 52 67 (.node 53 66 (.node 54 65 (.node 55 64 (.node 56 59 (.node
    57 58 .nil .nil) (.node 60 63 (.node 61 62 .nil .nil) .nil)) .nil) .nil) .nil) .nil)
    .nil) .nil)) .nil) .nil) .nil) (.node 74 77 (.node 75 76 .nil .nil) (.node 78 89 (.node
    79 88 (.node 80 87 (.node 81 86 (.node 82 85 (.node 83 84 .nil .nil) .nil) .nil) .nil)
    .nil) (.node 90 93 (.node 91 92 .nil .nil) (.node 94 125 (.node 95 124 (.node 96 123
    (.node 97 122 (.node 98 117 (.node 99 116 (.node 100 115 (.node 101 114 (.node 102 113
    (.node 103 112 (.node 104 107 (.node 105 106 .nil .nil) (.node 108 111 (.node 109 110
    .nil .nil) .nil)) .nil) .nil) .nil) .nil) .nil) (.node 118 121 (.node 119 120 .nil
    .nil) .nil)) .nil) .nil) .nil) (.node 126 209 (.node 127 140 (.node 128 139 (.node 129
    130 .nil (.node 131 138 (.node 132 137 (.node 133 136 (.node 134 135 .nil .nil) .nil)
    .nil) .nil)) .nil) (.node 141 208 (.node 142 205 (.node 143 204 (.node 144 203 (.node
    145 202 (.node 146 201 (.node 147 200 (.node 148 199 (.node 149 156 (.node 150 155
    (.node 151 154 (.node 152 153 .nil .nil) .nil) .nil) (.node 157 198 (.node 158 159 .nil
    (.node 160 195 (.node 161 162 .nil (.node 163 194 (.node 164 193 (.node 165 192 (.node
    166 191 (.node 167 190 (.node 168 189 (.node 169 188 (.node 170 187 (.node 171 186
    (.node 172 177 (.node 173 174 .nil (.node 175 176 .nil .nil)) (.node 178 183 (.node 179
    180 .nil (.node 181 182 .nil .nil)) (.node 184 185 .nil .nil))) .nil) .nil) .nil) .nil)
    .nil) .nil) .nil) .nil) .nil)) (.node 196 197 .nil .nil))) .nil)) .nil) .nil) .nil)
    .nil) .nil) .nil) (.node 206 207 .nil .nil)) .nil)) (.node 210 241 (.node 211 240
    (.node 212 239 (.node 213 238 (.node 214 217 (.node 215 216 .nil .nil) (.node 218 237
    (.node 219 236 (.node 220 235 (.node 221 234 (.node 222 233 (.node 223 232 (.node 224
    227 (.node 225 226 .nil .nil) (.node 228 231 (.node 229 230 .nil .nil) .nil)) .nil)
    .nil) .nil) .nil) .nil) .nil)) .nil) .nil) .nil) (.node 242 245 (.node 243 244 .nil
    .nil) (.node 246 257 (.node 247 256 (.node 248 255 (.node 249 254 (.node 250 253 (.node
    251 252 .nil .nil) .nil) .nil) .nil) .nil) (.node 258 261 (.node 259 260 .nil .nil)
    (.node 262 293 (.node 263 292 (.node 264 291 (.node 265 290 (.node 266 285 (.node 267
    284 (.node 268 283 (.node 269 282 (.node 270 281 (.node 271 280 (.node 272 275 (.node
    273 274 .nil .nil) (.node 276 279 (.node 277 278 .nil .nil) .nil)) .nil) .nil) .nil)
    .nil) .nil) (.node 286 289 (.node 287 288 .nil .nil) .nil)) .nil) .nil) .nil) (.node
    294 325 (.node 295 324 (.node 296 323 (.node 297 322 (.node 298 301 (.node 299 300 .nil
    .nil) (.node 302 321 (.node 303 320 (.node 304 319 (.node 305 318 (.node 306 317 (.node
    307 316 (.node 308 311 (.node 309 310 .nil .nil) (.node 312 315 (.node 313 314 .nil
    .nil) .nil)) .nil) .nil) .nil) .nil) .nil) .nil)) .nil) .nil) .nil) (.node 326 329
    (.node 327 328 .nil .nil) (.node 330 331 .nil (.node 332 333 .nil (.node 334 335 .nil
    .nil))))))))))))))))))
  | .bottom =>
    (.node 0 3 (.node 1 2 .nil .nil) (.node 12 35 (.node 13 34 (.node 14 21 (.node 15 20 (.node
    16 19 (.node 17 18 .nil .nil) .nil) .nil) (.node 22 33 (.node 23 32 (.node 28 31 (.node
    29 30 .nil .nil) .nil) .nil) .nil)) .nil) (.node 36 39 (.node 37 38 .nil .nil) (.node
    44 47 (.node 45 46 .nil .nil) (.node 48 71 (.node 49 70 (.node 50 61 (.node 51 60
    (.node 52 55 (.node 53 54 .nil .nil) .nil) .nil) (.node 62 69 (.node 63 68 (.node 64 67
    (.node 65 66 .nil .nil) .nil) .nil) .nil)) .nil) (.node 80 83 (.node 81 82 .nil .nil)
    (.node 84 87 (.node 85 86 .nil .nil) (.node 96 119 (.node 97 118 (.node 98 105 (.node
    99 104 (.node 100 103 (.node 101 102 .nil .nil) .nil) .nil) (.node 106 117 (.node 107
    116 (.node 112 115 (.node 113 114 .nil .nil) .nil) .nil) .nil)) .nil) (.node 120 123
    (.node 121 122 .nil .nil) (.node 128 199 (.node 129 198 (.node 130 157 (.node 131 156
    (.node 132 155 (.node 133 154 (.node 134 153 (.node 135 152 (.node 136 151 (.node 137
    150 (.node 138 149 (.node 139 148 (.node 144 147 (.node 145 146 .nil .nil) .nil) .nil)
    .nil) .nil) .nil) .nil) .nil) .nil) .nil) .nil) (.node 158 197 (.node 159 196 (.node
    160 175 (.node 161 174 (.node 162 173 (.node 163 172 (.node 164 167 (.node 165 166 .nil
    .nil) .nil) .nil) .nil) .nil) (.node 176 195 (.node 177 194 (.node 190 193 (.node 191
    192 .nil .nil) .nil) .nil) .nil)) .nil) .nil)) .nil) (.node 200 203 (.node 201 202 .nil
    .nil) (.node 212 215 (.node 213 214 .nil .nil) (.node 216 239 (.node 217 238 (.node 218
    229 (.node 219 228 (.node 220 223 (.node 221 222 .nil .nil) .nil) .nil) (.node 230 237
    (.node 231 236 (.node 232 235 (.node 233 234 .nil .nil) .nil) .nil) .nil)) .nil) (.node
    248 251 (.node 249 250 .nil .nil) (.node 252 255 (.node 253 254 .nil .nil) (.node 264
    287 (.node 265 286 (.node 266 273 (.node 267 272 (.node 268 271 (.node 269 270 .nil
    .nil) .nil) .nil) (.node 274 285 (.node 275 284 (.node 280 283 (.node 281 282 .nil
    .nil) .nil) .nil) .nil)) .nil) (.node 288 291 (.node 289 290 .nil .nil) (.node 296 299
    (.node 297 298 .nil .nil) (.node 300 323 (.node 301 322 (.node 302 313 (.node 303 312
    (.node 304 307 (.node 305 306 .nil .nil) .nil) .nil) (.node 314 321 (.node 315 320
    (.node 316 319 (.node 317 318 .nil .nil) .nil) .nil) .nil)) .nil) (.node 332 335 (.node
    333 334 .nil .nil) .nil))))))))))))))))))))
  | .top =>
    (.node 2 5 (.node 3 4 .nil .nil) (.node 6 29 (.node 7 28 (.node 8 19 (.node 9 18 (.node 10
    13 (.node 11 12 .nil .nil) .nil) .nil) (.node 20 27 (.node 21 26 (.node 22 25 (.node 23
    24 .nil .nil) .nil) .nil) .nil)) .nil) (.node 38 41 (.node 39 40 .nil .nil) (.node 42
    45 (.node 43 44 .nil .nil) (.node 54 77 (.node 55 76 (.node 56 63 (.node 57 62 (.node
    58 61 (.node 59 60 .nil .nil) .nil) .nil) (.node 64 75 (.node 65 74 (.node 70 73 (.node
    71 72 .nil .nil) .nil) .nil) .nil)) .nil) (.node 78 81 (.node 79 80 .nil .nil) (.node
    86 89 (.node 87 88 .nil .nil) (.node 90 113 (.node 91 112 (.node 92 103 (.node 93 102
    (.node 94 97 (.node 95 96 .nil .nil) .nil) .nil) (.node 104 111 (.node 105 110 (.node
    106 109 (.node 107 108 .nil .nil) .nil) .nil) .nil)) .nil) (.node 122 125 (.node 123
    124 .nil .nil) (.node 126 129 (.node 127 128 .nil .nil) (.node 130 209 (.node 131 208
    (.node 132 187 (.node 133 186 (.node 134 185 (.node 135 184 (.node 136 171 (.node 137
    170 (.node 138 141 (.node 139 140 .nil .nil) (.node 142 145 (.node 143 144 .nil .nil)
    (.node 166 169 (.node 167 168 .nil .nil) .nil))) .nil) (.node 172 183 (.node 173 182
    (.node 174 181 (.node 175 180 (.node 176 179 (.node 177 178 .nil .nil) .nil) .nil)
    .nil) .nil) .nil)) .nil) .nil) .nil) (.node 188 191 (.node 189 190 .nil .nil) (.node
    196 207 (.node 197 206 (.node 202 205 (.node 203 204 .nil .nil) .nil) .nil) .nil)))
    .nil) (.node 210 213 (.node 211 212 .nil .nil) (.node 222 245 (.node 223 244 (.node 224
    231 (.node 225 230 (.node 226 229 (.node 227 228 .nil .nil) .nil) .nil) (.node 232 243
    (.node 233 242 (.node 238 241 (.node 239 240 .nil .nil) .nil) .nil) .nil)) .nil) (.node
    246 249 (.node 247 248 .nil .nil) (.node 254 257 (.node 255 256 .nil .nil) (.node 258
    281 (.node 259 280 (.node 260 271 (.node 261 270 (.node 262 265 (.node 263 264 .nil
    .nil) .nil) .nil) (.node 272 279 (.node 273 278 (.node 274 277 (.node 275 276 .nil
    .nil) .nil) .nil) .nil)) .nil) (.node 290 293 (.node 291 292 .nil .nil) (.node 294 297
    (.node 295 296 .nil .nil) (.node 306 329 (.node 307 328 (.node 308 315 (.node 309 314
    (.node 310 313 (.node 311 312 .nil .nil) .nil) .nil) (.node 316 327 (.node 317 326
    (.node 322 325 (.node 323 324 .nil .nil) .nil) .nil) .nil)) .nil) (.node 330 333 (.node
    331 332 .nil .nil) .nil))))))))))))))))))))

theorem fold_forward112 : ∃ below, ValidStack forward112 below := by
  rw [input112]
  refine ⟨_,stack_of_forest (by decide) quick112 rank112
    inverse112 forest112 ?_ ?_ ?_ ?_⟩
  · decide +kernel
  · intro s; cases s <;> decide +kernel
  · decide +kernel
  · decide +kernel

end ThreeRows.Physical
