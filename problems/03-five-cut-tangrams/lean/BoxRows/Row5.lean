import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row5
open Tangrams.Boxes

private def data_5_0_s : Tree :=
(.splitStart 205 (.leaf ⟨78, 204, 257, 371, 774239372107⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 231 (.leaf ⟨205, 229, 257, 295, 219365396771⟩) (.splitEnd 277 (.splitStart 244 (.splitEnd 265 (.splitStart 238 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.leaf ⟨231, 239, 265, 273, 151415563026⟩)) (.splitEnd 270 (.splitStart 252 (.splitStart 251 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨251, 251, 267, 267, 73300779538⟩)) (.splitStart 253 (.leaf ⟨252, 252, 268, 268, 73300783633⟩) (.leaf ⟨253, 253, 269, 269, 210739728945⟩))) (.splitStart 254 (.leaf ⟨248, 249, 275, 276, 220135040017⟩) (.leaf ⟨254, 255, 270, 271, 81890709794⟩)))) (.splitStart 243 (.leaf ⟨234, 242, 278, 290, 155477783075⟩) (.splitEnd 291 (.splitEnd 284 (.splitEnd 283 (.leaf ⟨247, 247, 277, 277, 253690528018⟩) (.leaf ⟨245, 245, 283, 283, 146636227131⟩)) (.leaf ⟨246, 253, 284, 287, 146636223538⟩)) (.leaf ⟨243, 252, 291, 295, 73588159163⟩))))) (.leaf ⟨205, 255, 296, 334, 224197292875⟩)) (.leaf ⟨205, 255, 335, 430, 219653323707⟩)))

theorem join_5_0_s : Certified 5 0 false :=
  ⟨data_5_0_s, by decide +kernel⟩

private def data_5_1_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 375, 426330241851⟩) (.splitEnd 332 (.splitEnd 296 (.splitStart 229 (.leaf ⟨204, 228, 257, 295, 219633832243⟩) (.splitEnd 278 (.splitStart 241 (.splitEnd 268 (.splitEnd 265 (.leaf ⟨231, 238, 257, 264, 150611309073⟩) (.leaf ⟨229, 237, 265, 267, 77882044946⟩)) (.leaf ⟨233, 239, 268, 275, 142306578971⟩)) (.splitEnd 269 (.splitStart 246 (.leaf ⟨241, 244, 260, 263, 77865226785⟩) (.leaf ⟨246, 247, 265, 266, 73318605074⟩)) (.splitStart 254 (.leaf ⟨245, 248, 269, 270, 77596856850⟩) (.leaf ⟨254, 255, 275, 276, 211276665361⟩)))) (.splitStart 245 (.leaf ⟨229, 242, 278, 292, 155191485243⟩) (.leaf ⟨245, 253, 279, 295, 155191419187⟩)))) (.leaf ⟨204, 255, 296, 331, 219927425843⟩)) (.leaf ⟨204, 255, 332, 427, 292917328827⟩)))

theorem join_5_1_s : Certified 5 1 false :=
  ⟨data_5_1_s, by decide +kernel⟩

private def data_5_2_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 381, 426330307387⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 226 (.leaf ⟨203, 225, 257, 293, 288620880675⟩) (.splitEnd 277 (.splitStart 244 (.splitEnd 265 (.splitStart 238 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.leaf ⟨229, 236, 265, 276, 77882044722⟩)) (.splitEnd 268 (.splitEnd 266 (.splitEnd 265 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨247, 247, 265, 265, 73318605074⟩)) (.leaf ⟨248, 249, 266, 267, 77596856849⟩)) (.splitEnd 274 (.leaf ⟨250, 251, 268, 269, 146332000786⟩) (.leaf ⟨252, 253, 274, 275, 142305534497⟩)))) (.splitStart 242 (.leaf ⟨226, 240, 277, 289, 215874679474⟩) (.leaf ⟨242, 255, 284, 292, 284310123043⟩)))) (.leaf ⟨203, 253, 294, 332, 353331524395⟩)) (.leaf ⟨204, 255, 333, 431, 292934106043⟩)))

theorem join_5_2_s : Certified 5 2 false :=
  ⟨data_5_2_s, by decide +kernel⟩

private def data_5_3_s : Tree :=
(.splitEnd 309 (.splitStart 176 (.leaf ⟨78, 175, 257, 308, 773971491771⟩) (.splitStart 216 (.leaf ⟨176, 215, 257, 308, 219885679419⟩) (.splitEnd 281 (.splitStart 232 (.leaf ⟨216, 231, 257, 280, 146854261795⟩) (.splitStart 245 (.splitEnd 268 (.splitStart 241 (.leaf ⟨236, 238, 264, 266, 142306517275⟩) (.leaf ⟨241, 244, 260, 263, 77865226785⟩)) (.leaf ⟨232, 244, 268, 280, 146601550627⟩)) (.splitEnd 272 (.splitStart 247 (.leaf ⟨245, 246, 267, 270, 142021366307⟩) (.splitStart 255 (.leaf ⟨247, 247, 271, 271, 142021366306⟩) (.leaf ⟨255, 255, 269, 269, 77612519697⟩))) (.leaf ⟨248, 252, 272, 279, 146333110801⟩)))) (.splitStart 238 (.leaf ⟨216, 237, 281, 308, 288335536827⟩) (.splitEnd 294 (.leaf ⟨238, 255, 281, 293, 150896583187⟩) (.leaf ⟨238, 250, 294, 306, 150897697723⟩)))))) (.leaf ⟨141, 255, 309, 435, 774222660531⟩))

theorem join_5_3_s : Certified 5 3 false :=
  ⟨data_5_3_s, by decide +kernel⟩

private def data_5_4_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 372, 426330307387⟩) (.splitEnd 335 (.splitEnd 295 (.splitStart 228 (.leaf ⟨203, 227, 257, 294, 151181808179⟩) (.splitEnd 276 (.splitStart 238 (.splitEnd 270 (.leaf ⟨229, 236, 257, 269, 210741960978⟩) (.leaf ⟨228, 237, 270, 275, 211026056219⟩)) (.splitEnd 268 (.splitStart 244 (.leaf ⟨238, 241, 263, 264, 146332000817⟩) (.splitEnd 267 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨245, 245, 267, 267, 73586053410⟩))) (.leaf ⟨239, 248, 268, 273, 215304245553⟩))) (.splitStart 248 (.leaf ⟨231, 245, 278, 291, 228205925410⟩) (.splitEnd 287 (.splitEnd 282 (.leaf ⟨252, 253, 276, 277, 82209480993⟩) (.splitStart 255 (.leaf ⟨254, 254, 282, 282, 164070756882⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩))) (.leaf ⟨248, 251, 287, 292, 211078556434⟩))))) (.leaf ⟨203, 255, 295, 334, 219921335859⟩)) (.leaf ⟨203, 255, 335, 427, 288630750139⟩)))

theorem join_5_4_s : Certified 5 4 false :=
  ⟨data_5_4_s, by decide +kernel⟩

private def data_5_6_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 371, 773969892683⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 229 (.splitEnd 275 (.leaf ⟨205, 228, 257, 274, 150914355762⟩) (.leaf ⟨206, 228, 275, 295, 219918050235⟩)) (.splitEnd 279 (.splitStart 246 (.splitEnd 269 (.splitStart 241 (.leaf ⟨231, 238, 257, 264, 150611309073⟩) (.leaf ⟨241, 244, 260, 263, 77865226785⟩)) (.leaf ⟨229, 240, 269, 278, 77900882738⟩)) (.splitStart 250 (.leaf ⟨246, 249, 267, 270, 146315354641⟩) (.splitEnd 272 (.splitStart 255 (.leaf ⟨250, 250, 266, 266, 73300844833⟩) (.residual 255 16)) (.leaf ⟨251, 254, 272, 275, 77865292067⟩)))) (.splitStart 242 (.leaf ⟨229, 241, 279, 295, 284325716795⟩) (.splitStart 252 (.leaf ⟨242, 247, 280, 283, 82446590251⟩) (.leaf ⟨252, 255, 287, 292, 142308680370⟩))))) (.leaf ⟨204, 255, 296, 334, 155460056123⟩)) (.leaf ⟨204, 255, 335, 421, 220305537979⟩)))

theorem join_5_6_s : Certified 5 6 false :=
  ⟨data_5_6_s, by decide +kernel⟩

private def data_5_6_i : Tree :=
(.splitStart 80 (.splitEnd 133 (.splitEnd 91 (.splitStart 25 (.splitEnd 59 (.splitEnd 44 (.splitEnd 36 (.splitStart 3 (.leaf ⟨0, 2, 26, 28, 146601616161⟩) (.splitStart 9 (.leaf ⟨3, 3, 25, 25, 146332131618⟩) (.splitStart 10 (.leaf ⟨9, 9, 31, 31, 146585756194⟩) (.residual 10 20)))) (.splitStart 14 (.leaf ⟨7, 13, 39, 43, 74123977778⟩) (.leaf ⟨14, 17, 36, 40, 284040433937⟩))) (.splitStart 15 (.leaf ⟨0, 9, 44, 58, 77898855090⟩) (.splitEnd 53 (.splitStart 20 (.leaf ⟨15, 15, 45, 45, 142038147683⟩) (.leaf ⟨20, 24, 46, 48, 73837650466⟩)) (.leaf ⟨17, 22, 53, 56, 150905954850⟩)))) (.leaf ⟨0, 24, 59, 90, 284061540947⟩)) (.splitStart 40 (.splitEnd 66 (.splitEnd 58 (.splitEnd 52 (.splitEnd 42 (.leaf ⟨29, 29, 41, 41, 73300775185⟩) (.splitEnd 49 (.leaf ⟨30, 30, 42, 42, 73300775185⟩) (.leaf ⟨25, 25, 49, 49, 77864177963⟩))) (.splitStart 37 (.leaf ⟨31, 31, 57, 57, 282143691025⟩) (.leaf ⟨37, 38, 52, 53, 73300775441⟩))) (.splitStart 35 (.leaf ⟨26, 28, 58, 60, 215472017698⟩) (.leaf ⟨35, 39, 61, 63, 73352291105⟩))) (.leaf ⟨25, 39, 66, 87, 150930137634⟩)) (.splitStart 51 (.splitEnd 73 (.splitStart 48 (.splitEnd 71 (.residual 44 20) (.leaf ⟨40, 47, 71, 72, 210757620771⟩)) (.splitStart 49 (.leaf ⟨48, 48, 70, 70, 77613572642⟩) (.leaf ⟨49, 50, 68, 69, 77613568290⟩))) (.leaf ⟨40, 46, 73, 90, 150611371044⟩)) (.splitStart 60 (.splitEnd 77 (.splitEnd 75 (.leaf ⟨51, 51, 67, 67, 77613568289⟩) (.leaf ⟨54, 55, 75, 76, 78133666321⟩)) (.leaf ⟨53, 59, 77, 85, 142038208802⟩)) (.splitStart 63 (.splitEnd 86 (.leaf ⟨62, 62, 78, 78, 73318600978⟩) (.leaf ⟨60, 61, 86, 87, 146316341522⟩)) (.splitStart 73 (.splitStart 72 (.leaf ⟨63, 63, 79, 79, 73334329617⟩) (.leaf ⟨72, 72, 88, 88, 73317552657⟩)) (.splitStart 74 (.residual 73 16) (.residual 74 16)))))))) (.splitStart 43 (.leaf ⟨0, 42, 92, 132, 151451284923⟩) (.splitEnd 110 (.splitStart 63 (.leaf ⟨44, 62, 91, 107, 146619376162⟩) (.splitStart 70 (.splitEnd 99 (.leaf ⟨63, 69, 93, 98, 146852225827⟩) (.leaf ⟨64, 67, 99, 102, 78151619355⟩)) (.splitEnd 96 (.splitStart 71 (.leaf ⟨70, 70, 92, 92, 215036797474⟩) (.splitStart 77 (.leaf ⟨71, 71, 91, 91, 142053806610⟩) (.leaf ⟨77, 77, 95, 95, 81925313297⟩))) (.splitEnd 105 (.splitStart 79 (.residual 78 18) (.residual 79 18)) (.leaf ⟨75, 76, 105, 106, 73855480497⟩))))) (.leaf ⟨43, 76, 110, 132, 215323193906⟩)))) (.leaf ⟨0, 79, 133, 254, 229045910331⟩)) (.splitStart 127 (.splitEnd 186 (.splitEnd 151 (.splitEnd 134 (.splitEnd 122 (.splitStart 87 (.splitEnd 108 (.splitStart 84 (.leaf ⟨81, 81, 103, 103, 142290854673⟩) (.splitEnd 107 (.leaf ⟨84, 84, 104, 104, 82160202274⟩) (.leaf ⟨85, 85, 107, 107, 142558237475⟩))) (.leaf ⟨80, 83, 108, 118, 142574957091⟩)) (.splitStart 92 (.leaf ⟨87, 91, 113, 116, 77866279442⟩) (.splitEnd 120 (.leaf ⟨92, 94, 112, 114, 146332061986⟩) (.leaf ⟨99, 100, 120, 121, 77865226786⟩)))) (.splitStart 101 (.leaf ⟨81, 98, 122, 133, 215319978547⟩) (.splitEnd 129 (.leaf ⟨104, 107, 124, 126, 77612589585⟩) (.leaf ⟨101, 105, 129, 133, 73855541522⟩)))) (.splitStart 106 (.leaf ⟨80, 105, 134, 150, 219902321442⟩) (.splitStart 118 (.splitEnd 144 (.splitStart 112 (.leaf ⟨108, 108, 134, 134, 215036924449⟩) (.leaf ⟨112, 117, 141, 142, 142324412691⟩)) (.leaf ⟨106, 108, 144, 149, 219633824043⟩)) (.splitEnd 140 (.splitStart 120 (.leaf ⟨119, 119, 139, 139, 142322377234⟩) (.splitStart 121 (.residual 120 18) (.residual 121 16))) (.splitEnd 145 (.splitStart 124 (.leaf ⟨118, 118, 140, 140, 78134780178⟩) (.leaf ⟨124, 124, 144, 144, 73854497074⟩)) (.splitEnd 149 (.leaf ⟨123, 123, 145, 145, 73854497570⟩) (.leaf ⟨125, 125, 149, 149, 142054859570⟩))))))) (.splitStart 104 (.leaf ⟨82, 102, 151, 185, 146872153019⟩) (.splitEnd 168 (.splitStart 115 (.leaf ⟨104, 114, 152, 166, 215087199019⟩) (.leaf ⟨115, 126, 151, 166, 146586866228⟩)) (.leaf ⟨104, 126, 168, 183, 220153914155⟩)))) (.leaf ⟨80, 126, 186, 256, 292916802491⟩)) (.splitEnd 221 (.splitEnd 197 (.splitEnd 182 (.splitEnd 166 (.splitStart 135 (.splitEnd 148 (.splitStart 130 (.leaf ⟨129, 129, 143, 143, 77595742737⟩) (.leaf ⟨130, 133, 146, 147, 73300840721⟩)) (.splitEnd 161 (.leaf ⟨134, 134, 148, 148, 73300775441⟩) (.leaf ⟨127, 132, 161, 162, 284040446483⟩))) (.splitStart 140 (.splitEnd 157 (.residual 136 20) (.splitEnd 163 (.leaf ⟨139, 139, 157, 157, 146316268051⟩) (.leaf ⟨135, 135, 163, 163, 86472004641⟩))) (.splitStart 141 (.leaf ⟨140, 140, 158, 158, 146316268050⟩) (.splitStart 149 (.leaf ⟨141, 141, 159, 159, 77596791313⟩) (.leaf ⟨149, 149, 165, 165, 73318605090⟩))))) (.splitStart 144 (.leaf ⟨127, 142, 171, 181, 155209445922⟩) (.splitStart 152 (.leaf ⟨144, 146, 166, 174, 146584707617⟩) (.splitEnd 172 (.leaf ⟨152, 153, 167, 168, 73301889297⟩) (.splitEnd 181 (.leaf ⟨154, 154, 172, 172, 73300844817⟩) (.residual 161 20)))))) (.splitStart 160 (.splitStart 146 (.leaf ⟨130, 145, 189, 196, 146635113403⟩) (.leaf ⟨146, 156, 183, 196, 284074189106⟩)) (.splitStart 171 (.splitStart 168 (.splitStart 165 (.residual 160 22) (.splitStart 167 (.leaf ⟨165, 165, 183, 183, 210740785427⟩) (.leaf ⟨167, 167, 185, 185, 73301824018⟩))) (.leaf ⟨168, 170, 186, 188, 77595746578⟩)) (.splitStart 174 (.splitEnd 190 (.leaf ⟨173, 173, 189, 189, 142021304609⟩) (.leaf ⟨171, 172, 190, 195, 146333049122⟩)) (.splitStart 176 (.splitStart 175 (.leaf ⟨174, 174, 192, 192, 77865292306⟩) (.leaf ⟨175, 175, 193, 193, 142305534242⟩)) (.splitEnd 194 (.leaf ⟨177, 177, 191, 191, 77864177938⟩) (.leaf ⟨176, 176, 194, 194, 142305534241⟩))))))) (.splitStart 161 (.leaf ⟨127, 160, 197, 218, 146872218436⟩) (.splitStart 180 (.splitEnd 208 (.leaf ⟨161, 168, 199, 207, 223912019010⟩) (.leaf ⟨165, 178, 208, 220, 146584842929⟩)) (.splitEnd 213 (.splitStart 185 (.splitEnd 204 (.leaf ⟨181, 181, 201, 201, 73855603489⟩) (.leaf ⟨180, 182, 204, 210, 77630419250⟩)) (.splitStart 186 (.leaf ⟨185, 185, 207, 207, 142306583314⟩) (.splitStart 192 (.leaf ⟨186, 186, 206, 206, 142289740338⟩) (.leaf ⟨192, 192, 212, 212, 146868932914⟩)))) (.splitStart 188 (.leaf ⟨183, 187, 216, 219, 146600567345⟩) (.splitStart 197 (.leaf ⟨188, 189, 213, 220, 284040503842⟩) (.splitStart 198 (.leaf ⟨197, 197, 215, 215, 73838760465⟩) (.residual 198 16)))))))) (.splitStart 176 (.leaf ⟨127, 175, 221, 254, 219901279035⟩) (.splitStart 200 (.splitEnd 237 (.splitStart 186 (.leaf ⟨176, 185, 225, 235, 765346320939⟩) (.splitEnd 227 (.splitStart 196 (.leaf ⟨195, 195, 221, 221, 280282403346⟩) (.splitStart 199 (.leaf ⟨196, 196, 222, 222, 280282403345⟩) (.leaf ⟨199, 199, 223, 223, 211058696738⟩))) (.leaf ⟨186, 194, 227, 236, 284041550627⟩))) (.leaf ⟨176, 199, 237, 256, 146888930107⟩)) (.splitStart 211 (.splitEnd 234 (.splitEnd 230 (.splitEnd 225 (.leaf ⟨200, 200, 224, 224, 78404198689⟩) (.splitEnd 229 (.residual 201 24) (.leaf ⟨203, 203, 229, 229, 146853336083⟩))) (.leaf ⟨204, 206, 230, 232, 215336763713⟩)) (.splitEnd 240 (.leaf ⟨207, 209, 234, 239, 215590445858⟩) (.leaf ⟨202, 210, 240, 256, 78169383475⟩))) (.splitStart 223 (.splitStart 218 (.leaf ⟨211, 217, 241, 251, 348213486113⟩) (.splitEnd 248 (.leaf ⟨220, 221, 244, 245, 90480714785⟩) (.leaf ⟨218, 222, 248, 252, 210806846018⟩))) (.splitEnd 249 (.splitEnd 246 (.leaf ⟨227, 227, 243, 243, 73334329889⟩) (.leaf ⟨228, 229, 246, 247, 142020382995⟩)) (.splitStart 230 (.leaf ⟨223, 226, 249, 254, 219333858082⟩) (.leaf ⟨230, 233, 255, 256, 116250452241⟩))))))))))

theorem join_5_6_i : Certified 5 6 true :=
  ⟨data_5_6_i, by decide +kernel⟩

private def data_5_7_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 372, 426330241851⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 228 (.leaf ⟨204, 227, 257, 295, 219633832499⟩) (.splitEnd 277 (.splitStart 242 (.splitEnd 270 (.splitEnd 264 (.splitStart 241 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨241, 241, 263, 263, 146332000817⟩)) (.leaf ⟨238, 240, 264, 268, 146332000818⟩)) (.leaf ⟨228, 233, 270, 275, 146602529579⟩)) (.splitEnd 273 (.splitEnd 271 (.splitStart 251 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨251, 251, 267, 267, 73300840978⟩)) (.splitStart 255 (.leaf ⟨246, 246, 272, 272, 73318736147⟩) (.leaf ⟨255, 255, 271, 271, 142288687633⟩))) (.leaf ⟨242, 248, 273, 276, 146333180177⟩))) (.splitStart 243 (.leaf ⟨228, 241, 281, 294, 215858946635⟩) (.splitEnd 289 (.splitEnd 285 (.leaf ⟨244, 245, 277, 278, 215856910891⟩) (.leaf ⟨246, 253, 285, 288, 146602607131⟩)) (.leaf ⟨243, 250, 289, 292, 146601587003⟩))))) (.leaf ⟨204, 255, 296, 334, 284074656803⟩)) (.leaf ⟨204, 255, 335, 434, 290769845179⟩)))

theorem join_5_7_s : Certified 5 7 false :=
  ⟨data_5_7_s, by decide +kernel⟩

private def data_5_8_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 379, 297481253691⟩) (.splitEnd 331 (.splitEnd 294 (.splitStart 230 (.splitEnd 274 (.leaf ⟨205, 229, 257, 273, 219633832227⟩) (.leaf ⟨204, 229, 274, 293, 215323132859⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 269 (.splitStart 238 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.leaf ⟨231, 235, 269, 275, 215321088315⟩)) (.splitEnd 268 (.splitStart 247 (.splitEnd 266 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨242, 242, 266, 266, 73855472163⟩)) (.leaf ⟨247, 249, 265, 267, 73301893649⟩)) (.splitStart 252 (.splitStart 251 (.leaf ⟨248, 248, 268, 268, 73301893650⟩) (.leaf ⟨251, 251, 271, 271, 146315289122⟩)) (.splitStart 255 (.leaf ⟨252, 252, 272, 272, 146315285041⟩) (.leaf ⟨255, 255, 275, 275, 146585755937⟩))))) (.splitStart 241 (.leaf ⟨230, 240, 278, 286, 146618327867⟩) (.splitEnd 290 (.splitStart 253 (.leaf ⟨241, 243, 283, 289, 146869981883⟩) (.leaf ⟨253, 254, 276, 277, 146585755938⟩)) (.leaf ⟨244, 249, 290, 293, 149017469515⟩))))) (.leaf ⟨204, 255, 294, 330, 220170761003⟩)) (.leaf ⟨204, 255, 331, 434, 365939637179⟩)))

theorem join_5_8_s : Certified 5 8 false :=
  ⟨data_5_8_s, by decide +kernel⟩

private def data_5_9_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 373, 363783861307⟩) (.splitEnd 333 (.splitEnd 293 (.splitStart 229 (.splitEnd 275 (.leaf ⟨203, 228, 257, 274, 147156259378⟩) (.leaf ⟨203, 228, 275, 292, 220186485691⟩)) (.splitEnd 276 (.splitStart 244 (.splitEnd 265 (.splitStart 238 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.leaf ⟨229, 237, 265, 275, 146603717138⟩)) (.splitEnd 271 (.splitEnd 266 (.splitEnd 265 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨247, 247, 265, 265, 73318605074⟩)) (.leaf ⟨246, 248, 266, 270, 150611300882⟩)) (.splitStart 251 (.leaf ⟨249, 250, 271, 272, 146617279009⟩) (.leaf ⟨251, 252, 273, 274, 146602533409⟩)))) (.splitStart 243 (.leaf ⟨229, 242, 276, 289, 228206978099⟩) (.splitStart 250 (.leaf ⟨243, 248, 284, 290, 147423736340⟩) (.splitEnd 283 (.splitStart 254 (.leaf ⟨253, 253, 281, 281, 417187697426⟩) (.leaf ⟨254, 254, 282, 282, 163513184562⟩)) (.splitEnd 292 (.leaf ⟨255, 255, 283, 283, 163497455921⟩) (.leaf ⟨250, 250, 292, 292, 146651821355⟩))))))) (.leaf ⟨203, 255, 293, 332, 224230851619⟩)) (.leaf ⟨203, 255, 333, 430, 284331588539⟩)))

theorem join_5_9_s : Certified 5 9 false :=
  ⟨data_5_9_s, by decide +kernel⟩

private def data_5_10_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 379, 426330764363⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 225 (.leaf ⟨202, 224, 257, 295, 215590708004⟩) (.splitEnd 278 (.splitStart 244 (.splitStart 238 (.leaf ⟨225, 231, 257, 273, 211043885843⟩) (.splitEnd 272 (.leaf ⟨238, 241, 263, 264, 146332000817⟩) (.leaf ⟨240, 242, 272, 274, 211026060059⟩))) (.splitEnd 270 (.splitEnd 266 (.splitEnd 265 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨247, 247, 265, 265, 73318605074⟩)) (.splitStart 251 (.leaf ⟨248, 248, 266, 266, 77612585490⟩) (.leaf ⟨251, 251, 269, 269, 142037094930⟩))) (.splitEnd 275 (.leaf ⟨252, 253, 270, 271, 73569276465⟩) (.leaf ⟨249, 250, 275, 276, 142037102881⟩)))) (.splitStart 237 (.leaf ⟨225, 236, 278, 293, 146349896635⟩) (.leaf ⟨237, 255, 282, 295, 146585822003⟩)))) (.leaf ⟨204, 255, 296, 333, 228258358195⟩)) (.leaf ⟨202, 255, 334, 426, 301508311995⟩)))

theorem join_5_10_s : Certified 5 10 false :=
  ⟨data_5_10_s, by decide +kernel⟩

private def data_5_11_s : Tree :=
(.splitStart 204 (.leaf ⟨78, 203, 257, 374, 426330207051⟩) (.splitEnd 333 (.splitEnd 296 (.splitStart 226 (.leaf ⟨204, 225, 257, 295, 219901342499⟩) (.splitEnd 275 (.splitStart 241 (.splitEnd 270 (.leaf ⟨231, 238, 257, 269, 146584776993⟩) (.leaf ⟨228, 237, 270, 274, 146601550651⟩)) (.splitEnd 267 (.splitStart 244 (.leaf ⟨241, 241, 263, 263, 146332000817⟩) (.splitStart 250 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨250, 250, 266, 266, 73300844833⟩))) (.splitStart 251 (.leaf ⟨245, 246, 271, 274, 146853204515⟩) (.leaf ⟨251, 252, 267, 268, 73300779537⟩)))) (.splitStart 243 (.leaf ⟨226, 242, 275, 292, 146602668851⟩) (.splitEnd 281 (.splitStart 254 (.leaf ⟨243, 248, 275, 280, 215322014243⟩) (.leaf ⟨254, 255, 276, 277, 211009286433⟩)) (.leaf ⟨244, 253, 281, 293, 215606240306⟩))))) (.leaf ⟨204, 255, 296, 332, 224447898683⟩)) (.leaf ⟨204, 255, 333, 434, 362038999995⟩)))

theorem join_5_11_s : Certified 5 11 false :=
  ⟨data_5_11_s, by decide +kernel⟩

private def data_5_12_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 371, 426330764347⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 230 (.splitEnd 275 (.leaf ⟨203, 229, 257, 274, 150914355491⟩) (.leaf ⟨203, 229, 275, 295, 185543570219⟩)) (.splitEnd 277 (.splitStart 243 (.splitEnd 266 (.splitStart 238 (.leaf ⟨231, 231, 257, 257, 80280101139⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.splitStart 237 (.leaf ⟨230, 236, 270, 276, 215321096763⟩) (.leaf ⟨237, 242, 266, 271, 142323356451⟩))) (.splitEnd 268 (.splitEnd 265 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨247, 249, 265, 267, 73301893649⟩)) (.splitStart 248 (.leaf ⟨243, 246, 272, 273, 146315362579⟩) (.splitStart 254 (.leaf ⟨248, 248, 268, 268, 73301893650⟩) (.leaf ⟨254, 254, 274, 274, 142288687394⟩))))) (.splitStart 240 (.leaf ⟨232, 239, 277, 294, 147406861131⟩) (.splitEnd 288 (.splitStart 253 (.leaf ⟨240, 241, 284, 285, 219608589115⟩) (.leaf ⟨253, 255, 277, 283, 78150570274⟩)) (.leaf ⟨242, 249, 288, 295, 219883643675⟩))))) (.leaf ⟨203, 255, 296, 333, 357609906995⟩)) (.leaf ⟨203, 255, 334, 431, 224484113339⟩)))

theorem join_5_12_s : Certified 5 12 false :=
  ⟨data_5_12_s, by decide +kernel⟩

private def data_5_13_s : Tree :=
(.splitStart 203 (.leaf ⟨78, 202, 257, 381, 254531552107⟩) (.splitEnd 331 (.splitEnd 293 (.splitStart 229 (.leaf ⟨203, 228, 257, 291, 150899675698⟩) (.splitEnd 276 (.splitStart 242 (.splitEnd 269 (.splitStart 238 (.leaf ⟨229, 231, 257, 265, 78167216915⟩) (.leaf ⟨238, 241, 263, 264, 146332000817⟩)) (.leaf ⟨230, 240, 269, 272, 146601550642⟩)) (.splitEnd 269 (.splitStart 247 (.splitEnd 266 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨242, 242, 266, 266, 73855472163⟩)) (.splitStart 254 (.leaf ⟨247, 247, 265, 265, 73318605074⟩) (.leaf ⟨254, 254, 268, 268, 73300775442⟩))) (.splitEnd 274 (.splitStart 255 (.leaf ⟨251, 251, 273, 273, 77864182306⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩)) (.leaf ⟨252, 253, 274, 275, 142289736226⟩)))) (.splitStart 242 (.leaf ⟨229, 238, 276, 292, 151181730331⟩) (.splitStart 246 (.leaf ⟨242, 245, 282, 286, 116554535211⟩) (.leaf ⟨246, 255, 281, 291, 146618396963⟩))))) (.leaf ⟨203, 254, 293, 330, 219642213427⟩)) (.leaf ⟨203, 255, 331, 432, 220171320251⟩)))

theorem join_5_13_s : Certified 5 13 false :=
  ⟨data_5_13_s, by decide +kernel⟩

private def data_5_14_s : Tree :=
(.splitEnd 309 (.splitStart 177 (.leaf ⟨78, 176, 257, 308, 572106980283⟩) (.splitStart 215 (.leaf ⟨177, 214, 257, 307, 219937911355⟩) (.splitEnd 282 (.splitStart 232 (.splitEnd 269 (.leaf ⟨215, 231, 257, 267, 150629197075⟩) (.leaf ⟨216, 230, 269, 280, 146601587243⟩)) (.splitStart 244 (.splitEnd 271 (.leaf ⟨232, 241, 263, 270, 146584773154⟩) (.leaf ⟨235, 243, 271, 281, 146602603042⟩)) (.splitEnd 273 (.splitEnd 266 (.splitEnd 265 (.leaf ⟨244, 244, 260, 260, 77865227025⟩) (.leaf ⟨247, 247, 265, 265, 73318605074⟩)) (.leaf ⟨245, 248, 266, 269, 77596856850⟩)) (.splitStart 253 (.leaf ⟨251, 252, 273, 274, 77881024802⟩) (.leaf ⟨253, 254, 275, 276, 146333110819⟩))))) (.splitStart 235 (.leaf ⟨215, 234, 282, 304, 220169646779⟩) (.splitEnd 294 (.leaf ⟨236, 255, 283, 292, 151167050275⟩) (.leaf ⟨235, 254, 294, 308, 155225109563⟩)))))) (.leaf ⟨133, 255, 309, 435, 224197363131⟩))

theorem join_5_14_s : Certified 5 14 false :=
  ⟨data_5_14_s, by decide +kernel⟩

private def data_5_15_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 380, 773972116555⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 225 (.leaf ⟨202, 224, 257, 294, 357340357412⟩) (.splitEnd 280 (.splitStart 241 (.splitEnd 273 (.splitEnd 271 (.leaf ⟨231, 238, 257, 264, 150611309073⟩) (.leaf ⟨239, 240, 271, 272, 146601488939⟩)) (.leaf ⟨225, 231, 273, 278, 146584777403⟩)) (.splitEnd 268 (.splitStart 248 (.leaf ⟨241, 244, 260, 263, 77865226785⟩) (.leaf ⟨248, 249, 266, 267, 73301893649⟩)) (.splitEnd 278 (.leaf ⟨250, 251, 268, 269, 210739733026⟩) (.leaf ⟨253, 254, 278, 279, 73585987875⟩)))) (.splitStart 238 (.leaf ⟨225, 237, 281, 292, 288620683963⟩) (.leaf ⟨238, 252, 280, 294, 219901207092⟩)))) (.leaf ⟨202, 255, 295, 333, 430069461939⟩)) (.leaf ⟨202, 255, 334, 430, 232821341115⟩)))

theorem join_5_15_s : Certified 5 15 false :=
  ⟨data_5_15_s, by decide +kernel⟩

private def data_5_16_s : Tree :=
(.splitStart 202 (.leaf ⟨78, 201, 257, 377, 572108530763⟩) (.splitEnd 335 (.splitEnd 294 (.splitStart 227 (.splitEnd 277 (.leaf ⟨202, 226, 257, 276, 215606432307⟩) (.leaf ⟨204, 226, 277, 293, 146887815867⟩)) (.splitEnd 272 (.splitStart 238 (.splitEnd 267 (.leaf ⟨228, 231, 257, 266, 78167216915⟩) (.leaf ⟨227, 237, 267, 271, 142306586923⟩)) (.splitStart 246 (.splitEnd 264 (.leaf ⟨241, 244, 260, 263, 77865226785⟩) (.leaf ⟨238, 243, 264, 271, 146349892130⟩)) (.splitStart 254 (.leaf ⟨246, 247, 265, 266, 73318605074⟩) (.leaf ⟨254, 255, 269, 270, 73300779537⟩)))) (.splitStart 242 (.leaf ⟨227, 241, 277, 291, 219617047355⟩) (.splitEnd 283 (.splitStart 249 (.leaf ⟨242, 244, 272, 274, 146333110961⟩) (.leaf ⟨249, 252, 273, 276, 142021370401⟩)) (.leaf ⟨243, 254, 283, 292, 219884495395⟩))))) (.leaf ⟨202, 255, 294, 334, 425800639283⟩)) (.leaf ⟨202, 255, 335, 424, 292952980411⟩)))

theorem join_5_16_s : Certified 5 16 false :=
  ⟨data_5_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (5 : Fin 17) ≠ b) : Certified 5 b false := by
  have hv : b.val ≠ 5 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_5_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_5_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_5_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_5_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_5_4_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_5_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_5_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_5_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_5_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_5_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_5_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_5_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_5_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_5_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_5_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_5_16_s

theorem interior : Certified 5 (nextLetter 5) true := join_5_6_i
end Tangrams.Certificate.Row5
