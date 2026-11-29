import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row9
open Tangrams.Boxes

private def data_9_0_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 380, 358163375211⟩) (.splitEnd 331 (.splitEnd 297 (.splitStart 228 (.splitEnd 275 (.leaf ⟨203, 227, 257, 274, 146618590019⟩) (.leaf ⟨203, 223, 275, 295, 155764077243⟩)) (.splitEnd 277 (.splitStart 240 (.splitEnd 270 (.splitEnd 260 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.leaf ⟨236, 239, 260, 267, 146601550113⟩)) (.leaf ⟨230, 237, 270, 276, 288369611297⟩)) (.splitEnd 264 (.splitStart 248 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨248, 249, 262, 263, 73301823762⟩)) (.splitStart 243 (.leaf ⟨240, 242, 272, 274, 150896452139⟩) (.splitStart 252 (.leaf ⟨243, 243, 271, 271, 142305534754⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩))))) (.splitStart 246 (.leaf ⟨228, 245, 283, 296, 216008966962⟩) (.splitEnd 288 (.splitEnd 282 (.splitStart 253 (.leaf ⟨252, 252, 278, 278, 215339831858⟩) (.leaf ⟨253, 253, 277, 277, 215036989732⟩)) (.leaf ⟨246, 247, 282, 285, 223945630771⟩)) (.leaf ⟨248, 254, 288, 296, 284343612195⟩))))) (.leaf ⟨203, 255, 297, 330, 215607423563⟩)) (.leaf ⟨203, 255, 331, 430, 219888204731⟩)))

theorem join_9_0_s : Certified 9 0 false :=
  ⟨data_9_0_s, by decide +kernel⟩

private def data_9_1_s : Tree :=
(.splitStart 202 (.leaf ⟨79, 201, 257, 376, 220189640379⟩) (.splitEnd 330 (.splitEnd 292 (.splitStart 229 (.leaf ⟨202, 228, 257, 291, 146601747522⟩) (.splitEnd 275 (.splitStart 245 (.splitStart 236 (.leaf ⟨229, 231, 257, 270, 146600501540⟩) (.splitStart 241 (.leaf ⟨236, 240, 258, 260, 142038212897⟩) (.splitEnd 266 (.residual 241 18) (.leaf ⟨244, 244, 266, 266, 142305468978⟩)))) (.splitEnd 267 (.splitStart 252 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)) (.splitStart 247 (.leaf ⟨245, 246, 268, 269, 77613568547⟩) (.splitStart 251 (.leaf ⟨247, 247, 267, 267, 73585987874⟩) (.leaf ⟨251, 251, 271, 271, 77595742482⟩))))) (.splitStart 243 (.leaf ⟨231, 241, 276, 290, 155208270379⟩) (.splitEnd 282 (.leaf ⟨243, 255, 275, 281, 146617213218⟩) (.leaf ⟨249, 253, 282, 291, 185506861857⟩))))) (.leaf ⟨202, 255, 292, 329, 224750875187⟩)) (.leaf ⟨202, 255, 330, 430, 292665670587⟩)))

theorem join_9_1_s : Certified 9 1 false :=
  ⟨data_9_1_s, by decide +kernel⟩

private def data_9_2_s : Tree :=
(.splitStart 201 (.leaf ⟨79, 200, 257, 376, 220171879611⟩) (.splitEnd 332 (.splitEnd 294 (.splitStart 230 (.splitEnd 277 (.leaf ⟨202, 225, 257, 276, 146354086708⟩) (.leaf ⟨201, 229, 277, 293, 223910974395⟩)) (.splitEnd 279 (.splitStart 241 (.splitEnd 266 (.splitStart 236 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.leaf ⟨236, 240, 258, 260, 142038212897⟩)) (.leaf ⟨230, 239, 266, 269, 760780890401⟩)) (.splitEnd 265 (.splitStart 249 (.splitStart 248 (.residual 241 18) (.leaf ⟨248, 248, 262, 262, 73317552417⟩)) (.splitStart 252 (.leaf ⟨249, 249, 263, 263, 73301823762⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩))) (.splitStart 251 (.leaf ⟨246, 250, 268, 272, 146332066322⟩) (.splitEnd 271 (.leaf ⟨253, 253, 265, 265, 73300775185⟩) (.leaf ⟨251, 251, 271, 271, 142288753169⟩))))) (.splitStart 240 (.leaf ⟨231, 238, 279, 292, 215338000939⟩) (.splitStart 245 (.leaf ⟨240, 243, 282, 287, 219867717979⟩) (.splitEnd 290 (.splitStart 255 (.leaf ⟨245, 245, 285, 285, 219346514507⟩) (.leaf ⟨255, 255, 279, 279, 283771023892⟩)) (.leaf ⟨250, 254, 290, 293, 147407974699⟩)))))) (.leaf ⟨201, 255, 294, 331, 220172862245⟩)) (.leaf ⟨201, 255, 332, 423, 292934106043⟩)))

theorem join_9_2_s : Certified 9 2 false :=
  ⟨data_9_2_s, by decide +kernel⟩

private def data_9_3_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 378, 228510184251⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 229 (.splitEnd 273 (.leaf ⟨206, 228, 257, 272, 146601820962⟩) (.leaf ⟨203, 227, 273, 293, 215354581691⟩)) (.splitEnd 272 (.splitStart 244 (.splitStart 240 (.leaf ⟨229, 236, 257, 267, 73587106594⟩) (.splitEnd 268 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨242, 243, 268, 269, 73570263579⟩))) (.splitStart 249 (.splitEnd 267 (.leaf ⟨246, 248, 262, 266, 73585987873⟩) (.leaf ⟨244, 245, 267, 270, 142305468962⟩)) (.splitEnd 265 (.splitStart 252 (.leaf ⟨249, 249, 263, 263, 73301823762⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitEnd 271 (.leaf ⟨251, 251, 265, 265, 73300840721⟩) (.leaf ⟨253, 253, 271, 271, 77864178193⟩))))) (.splitStart 239 (.leaf ⟨230, 237, 272, 292, 151166005803⟩) (.leaf ⟨239, 254, 277, 293, 146618327585⟩)))) (.leaf ⟨203, 254, 294, 332, 284091921218⟩)) (.leaf ⟨203, 255, 333, 421, 292933057467⟩)))

theorem join_9_3_s : Certified 9 3 false :=
  ⟨data_9_3_s, by decide +kernel⟩

private def data_9_4_s : Tree :=
(.splitStart 205 (.leaf ⟨79, 204, 257, 380, 220171879611⟩) (.splitEnd 337 (.splitEnd 297 (.splitStart 230 (.splitEnd 274 (.leaf ⟨206, 229, 257, 271, 146601747251⟩) (.leaf ⟨205, 229, 274, 294, 220035424859⟩)) (.splitEnd 280 (.splitStart 246 (.splitEnd 267 (.splitStart 240 (.leaf ⟨231, 236, 257, 260, 150628012305⟩) (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18))) (.splitStart 244 (.leaf ⟨230, 233, 268, 279, 150878692139⟩) (.leaf ⟨244, 245, 267, 270, 142305468962⟩))) (.splitEnd 266 (.splitStart 251 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨251, 252, 264, 265, 73300779281⟩)) (.splitEnd 271 (.splitStart 253 (.leaf ⟨246, 246, 266, 266, 73585987875⟩) (.leaf ⟨253, 253, 269, 269, 77864178193⟩)) (.splitStart 255 (.leaf ⟨247, 247, 271, 271, 73585987874⟩) (.leaf ⟨255, 255, 279, 279, 210778525970⟩))))) (.splitStart 240 (.leaf ⟨230, 239, 281, 292, 220422410539⟩) (.splitEnd 288 (.splitStart 243 (.leaf ⟨240, 242, 284, 286, 426093126427⟩) (.splitStart 254 (.leaf ⟨243, 243, 283, 283, 164069774123⟩) (.leaf ⟨254, 254, 280, 280, 215655452961⟩))) (.leaf ⟨245, 252, 288, 296, 150964742929⟩))))) (.leaf ⟨205, 255, 297, 336, 151435502651⟩)) (.leaf ⟨205, 255, 337, 433, 361645194171⟩)))

theorem join_9_4_s : Certified 9 4 false :=
  ⟨data_9_4_s, by decide +kernel⟩

private def data_9_5_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 377, 220205368763⟩) (.splitEnd 336 (.splitEnd 291 (.splitStart 230 (.splitEnd 277 (.leaf ⟨208, 227, 257, 275, 150899663667⟩) (.leaf ⟨204, 229, 277, 290, 151166141115⟩)) (.splitEnd 277 (.splitStart 242 (.splitEnd 260 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18))) (.leaf ⟨236, 239, 260, 269, 73588150561⟩)) (.splitEnd 266 (.splitStart 252 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)) (.splitStart 250 (.leaf ⟨242, 243, 274, 275, 146316272155⟩) (.splitStart 254 (.leaf ⟨250, 250, 268, 268, 73300779283⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩))))) (.splitStart 241 (.leaf ⟨230, 240, 279, 288, 151164957739⟩) (.splitStart 247 (.leaf ⟨241, 246, 278, 290, 219632710451⟩) (.splitEnd 286 (.splitStart 255 (.leaf ⟨247, 247, 277, 277, 82444362011⟩) (.leaf ⟨255, 255, 285, 285, 146601487123⟩)) (.leaf ⟨253, 254, 286, 287, 146601550379⟩)))))) (.leaf ⟨203, 255, 291, 335, 150922797875⟩)) (.leaf ⟨203, 255, 336, 426, 219928050619⟩)))

theorem join_9_5_s : Certified 9 5 false :=
  ⟨data_9_5_s, by decide +kernel⟩

private def data_9_6_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 382, 357375948219⟩) (.splitEnd 333 (.splitEnd 293 (.splitStart 228 (.leaf ⟨203, 227, 257, 291, 146874180387⟩) (.splitEnd 272 (.splitStart 243 (.splitStart 237 (.leaf ⟨228, 236, 257, 270, 77882077713⟩) (.splitEnd 266 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨237, 238, 266, 267, 211010261547⟩))) (.splitStart 250 (.splitEnd 270 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨243, 244, 270, 271, 77897736754⟩)) (.splitEnd 266 (.leaf ⟨251, 252, 264, 265, 73300779281⟩) (.splitStart 253 (.leaf ⟨250, 250, 266, 266, 73300906258⟩) (.leaf ⟨253, 253, 269, 269, 81890710289⟩))))) (.splitStart 242 (.leaf ⟨228, 241, 272, 291, 215857902114⟩) (.splitEnd 283 (.splitStart 254 (.leaf ⟨244, 249, 279, 282, 215606243890⟩) (.splitEnd 280 (.residual 255 18) (.leaf ⟨254, 254, 280, 280, 77899895330⟩))) (.leaf ⟨242, 253, 283, 290, 215606239794⟩))))) (.leaf ⟨203, 255, 293, 332, 284611003188⟩)) (.leaf ⟨203, 255, 333, 431, 224466287547⟩)))

theorem join_9_6_s : Certified 9 6 false :=
  ⟨data_9_6_s, by decide +kernel⟩

private def data_9_7_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 382, 773971006539⟩) (.splitEnd 331 (.splitEnd 292 (.splitStart 228 (.leaf ⟨203, 227, 257, 291, 215073563427⟩) (.splitEnd 274 (.splitStart 241 (.splitEnd 269 (.splitEnd 260 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.leaf ⟨240, 240, 258, 258, 73586057505⟩)) (.splitEnd 267 (.leaf ⟨236, 236, 260, 260, 146315325713⟩) (.leaf ⟨239, 239, 267, 267, 82160267841⟩))) (.leaf ⟨228, 235, 269, 273, 254245224978⟩)) (.splitStart 249 (.splitEnd 271 (.splitStart 248 (.residual 241 18) (.leaf ⟨248, 248, 262, 262, 73317552417⟩)) (.leaf ⟨243, 244, 271, 272, 215053709874⟩)) (.splitStart 252 (.leaf ⟨249, 251, 263, 265, 73300840721⟩) (.splitEnd 269 (.leaf ⟨252, 252, 264, 264, 73300775185⟩) (.leaf ⟨255, 255, 269, 269, 142288687378⟩))))) (.splitStart 240 (.leaf ⟨228, 237, 276, 291, 155729474075⟩) (.splitStart 245 (.leaf ⟨240, 244, 279, 288, 146603778859⟩) (.splitEnd 277 (.splitStart 254 (.leaf ⟨253, 253, 275, 275, 211277648689⟩) (.residual 254 20)) (.leaf ⟨245, 248, 277, 287, 146886832929⟩)))))) (.leaf ⟨204, 255, 292, 330, 292900127539⟩)) (.leaf ⟨203, 255, 331, 429, 223929416635⟩)))

theorem join_9_7_s : Certified 9 7 false :=
  ⟨data_9_7_s, by decide +kernel⟩

private def data_9_8_s : Tree :=
(.splitStart 202 (.leaf ⟨79, 201, 257, 381, 293186325307⟩) (.splitEnd 335 (.splitEnd 294 (.splitStart 226 (.splitEnd 277 (.leaf ⟨204, 225, 257, 276, 146354086708⟩) (.leaf ⟨202, 220, 277, 293, 146601589691⟩)) (.splitEnd 275 (.splitStart 240 (.splitEnd 268 (.leaf ⟨231, 237, 257, 267, 77882069537⟩) (.leaf ⟨226, 239, 268, 274, 150896517921⟩)) (.splitEnd 264 (.splitStart 248 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨248, 249, 262, 263, 73301823762⟩)) (.splitStart 253 (.splitStart 252 (.leaf ⟨242, 242, 274, 274, 146885710635⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.leaf ⟨253, 254, 265, 266, 73300775185⟩)))) (.splitStart 243 (.leaf ⟨227, 237, 275, 292, 146603651675⟩) (.splitEnd 285 (.splitStart 252 (.leaf ⟨243, 249, 275, 283, 151148114466⟩) (.leaf ⟨252, 255, 281, 284, 146602660371⟩)) (.leaf ⟨246, 253, 285, 293, 78150509099⟩))))) (.leaf ⟨202, 255, 294, 334, 224197227307⟩)) (.leaf ⟨202, 255, 335, 430, 498826197947⟩)))

theorem join_9_8_s : Certified 9 8 false :=
  ⟨data_9_8_s, by decide +kernel⟩

private def data_9_10_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 370, 288673183163⟩) (.splitEnd 337 (.splitEnd 294 (.splitStart 229 (.splitEnd 274 (.leaf ⟨203, 225, 257, 273, 146873135924⟩) (.leaf ⟨205, 227, 274, 293, 150915400379⟩)) (.splitEnd 276 (.splitStart 241 (.splitEnd 266 (.splitStart 236 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.leaf ⟨236, 240, 258, 260, 142038212897⟩)) (.leaf ⟨230, 239, 266, 275, 760514486561⟩)) (.splitEnd 265 (.splitStart 249 (.splitStart 248 (.residual 241 18) (.leaf ⟨248, 248, 262, 262, 73317552417⟩)) (.splitStart 252 (.leaf ⟨249, 249, 263, 263, 73301823762⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩))) (.splitEnd 273 (.leaf ⟨251, 253, 265, 267, 73569210641⟩) (.leaf ⟨254, 255, 273, 274, 146583720465⟩)))) (.splitStart 242 (.leaf ⟨229, 240, 276, 293, 219616584499⟩) (.splitEnd 286 (.leaf ⟨245, 251, 276, 283, 215304249890⟩) (.leaf ⟨242, 255, 286, 293, 219347555115⟩))))) (.leaf ⟨203, 254, 294, 335, 289140777803⟩)) (.leaf ⟨203, 255, 337, 420, 301759970235⟩)))

theorem join_9_10_s : Certified 9 10 false :=
  ⟨data_9_10_s, by decide +kernel⟩

private def data_9_10_i : Tree :=
(.splitStart 80 (.splitEnd 137 (.splitEnd 95 (.splitEnd 72 (.splitEnd 54 (.splitStart 11 (.splitEnd 42 (.splitEnd 33 (.splitEnd 28 (.residual 1 20) (.splitStart 10 (.leaf ⟨0, 0, 32, 32, 146605675051⟩) (.leaf ⟨10, 10, 28, 28, 210757554482⟩))) (.splitStart 3 (.leaf ⟨2, 2, 38, 38, 77882090162⟩) (.splitStart 9 (.leaf ⟨3, 3, 39, 39, 73570329931⟩) (.leaf ⟨9, 9, 33, 33, 146618257715⟩)))) (.leaf ⟨0, 9, 42, 53, 357054960435⟩)) (.splitStart 19 (.splitEnd 37 (.leaf ⟨13, 16, 34, 36, 142306517521⟩) (.splitEnd 44 (.leaf ⟨15, 15, 37, 37, 77881024785⟩) (.leaf ⟨11, 12, 44, 47, 764809454131⟩))) (.splitStart 29 (.splitEnd 45 (.leaf ⟨26, 26, 40, 40, 73300779282⟩) (.leaf ⟨19, 24, 45, 52, 215052591650⟩)) (.splitEnd 50 (.splitEnd 49 (.leaf ⟨29, 29, 41, 41, 73300775185⟩) (.leaf ⟨33, 33, 49, 49, 73301889297⟩)) (.leaf ⟨31, 32, 50, 51, 150611239186⟩))))) (.splitStart 25 (.leaf ⟨1, 22, 54, 70, 146889974322⟩) (.splitStart 39 (.splitEnd 60 (.splitStart 35 (.leaf ⟨27, 27, 59, 59, 82444431915⟩) (.splitStart 36 (.residual 35 20) (.leaf ⟨36, 36, 54, 54, 77880955410⟩))) (.leaf ⟨25, 29, 60, 70, 142591730475⟩)) (.splitEnd 66 (.splitStart 40 (.leaf ⟨39, 39, 61, 61, 82160198418⟩) (.splitStart 43 (.leaf ⟨40, 40, 60, 60, 82160193842⟩) (.leaf ⟨43, 43, 63, 63, 142306517282⟩))) (.splitStart 46 (.leaf ⟨41, 42, 68, 69, 146318434595⟩) (.splitStart 47 (.leaf ⟨46, 46, 66, 66, 142289932817⟩) (.residual 47 20))))))) (.splitStart 36 (.leaf ⟨1, 34, 72, 94, 155460055595⟩) (.splitStart 53 (.splitEnd 83 (.leaf ⟨37, 45, 72, 82, 155460051474⟩) (.leaf ⟨36, 49, 83, 93, 146603713091⟩)) (.splitStart 64 (.splitEnd 79 (.splitStart 58 (.leaf ⟨57, 57, 75, 75, 142021304609⟩) (.splitStart 62 (.leaf ⟨58, 58, 74, 74, 146315285010⟩) (.leaf ⟨62, 62, 78, 78, 73569210898⟩))) (.splitStart 61 (.leaf ⟨53, 54, 84, 85, 142306578731⟩) (.leaf ⟨61, 63, 79, 83, 142037029154⟩))) (.splitEnd 88 (.splitStart 65 (.leaf ⟨64, 64, 80, 80, 142288687393⟩) (.splitStart 68 (.leaf ⟨65, 65, 81, 81, 77612519698⟩) (.leaf ⟨68, 68, 82, 82, 142020317457⟩))) (.leaf ⟨66, 70, 88, 91, 73301037585⟩)))))) (.splitStart 39 (.leaf ⟨0, 38, 95, 136, 155479845819⟩) (.splitEnd 115 (.splitStart 61 (.leaf ⟨39, 60, 97, 114, 146886775339⟩) (.splitStart 70 (.leaf ⟨61, 69, 96, 109, 159469805858⟩) (.splitEnd 106 (.splitEnd 96 (.leaf ⟨77, 77, 95, 95, 73838694675⟩) (.splitEnd 104 (.leaf ⟨78, 78, 96, 96, 146316267794⟩) (.leaf ⟨72, 72, 104, 104, 78133667115⟩))) (.leaf ⟨70, 79, 106, 111, 150627041827⟩)))) (.leaf ⟨40, 77, 115, 136, 215338852907⟩)))) (.leaf ⟨0, 79, 137, 248, 215875799995⟩)) (.splitEnd 210 (.splitEnd 174 (.splitEnd 151 (.splitEnd 133 (.splitEnd 118 (.splitStart 89 (.splitEnd 102 (.leaf ⟨81, 83, 97, 99, 77612519713⟩) (.splitEnd 115 (.leaf ⟨84, 84, 102, 102, 142037094690⟩) (.leaf ⟨85, 86, 115, 116, 77882073643⟩))) (.splitStart 92 (.splitStart 90 (.leaf ⟨89, 89, 105, 105, 142305530145⟩) (.leaf ⟨90, 91, 106, 107, 77613572369⟩)) (.splitStart 100 (.leaf ⟨92, 95, 111, 112, 142021304849⟩) (.splitStart 103 (.leaf ⟨100, 100, 114, 114, 77612519698⟩) (.leaf ⟨103, 103, 117, 117, 73317617937⟩))))) (.splitStart 94 (.leaf ⟨80, 93, 119, 132, 150896529682⟩) (.splitStart 102 (.splitEnd 130 (.leaf ⟨97, 97, 119, 119, 77612524066⟩) (.leaf ⟨94, 95, 130, 131, 146584777259⟩)) (.splitEnd 131 (.splitEnd 124 (.leaf ⟨104, 104, 118, 118, 73301827857⟩) (.residual 106 18)) (.leaf ⟨102, 111, 131, 132, 146601546274⟩))))) (.splitStart 106 (.leaf ⟨81, 101, 133, 150, 80298058530⟩) (.splitStart 121 (.leaf ⟨106, 115, 134, 142, 73569346066⟩) (.splitStart 124 (.leaf ⟨121, 123, 143, 147, 77631394338⟩) (.splitEnd 149 (.splitStart 128 (.leaf ⟨124, 124, 142, 142, 73585988114⟩) (.leaf ⟨128, 128, 144, 144, 73569280274⟩)) (.leaf ⟨127, 130, 149, 150, 210740777761⟩)))))) (.splitStart 111 (.leaf ⟨80, 110, 152, 173, 150913295291⟩) (.splitStart 132 (.splitEnd 164 (.splitStart 120 (.leaf ⟨111, 119, 155, 160, 151164957467⟩) (.splitStart 125 (.leaf ⟨120, 120, 154, 154, 146886763323⟩) (.splitStart 131 (.leaf ⟨125, 125, 151, 151, 77597905426⟩) (.leaf ⟨131, 131, 157, 157, 146886762802⟩)))) (.leaf ⟨112, 129, 164, 173, 78150578715⟩)) (.splitStart 140 (.splitEnd 161 (.splitEnd 159 (.leaf ⟨132, 132, 156, 156, 146886762801⟩) (.leaf ⟨133, 134, 159, 160, 150897631779⟩)) (.leaf ⟨135, 138, 161, 170, 150913229330⟩)) (.splitStart 143 (.splitEnd 164 (.leaf ⟨140, 140, 162, 162, 78151553569⟩) (.leaf ⟨141, 142, 164, 171, 146334167571⟩)) (.splitStart 152 (.leaf ⟨143, 144, 168, 169, 146584838946⟩) (.leaf ⟨152, 155, 172, 173, 211277648161⟩))))))) (.splitStart 130 (.leaf ⟨80, 128, 174, 209, 292630510379⟩) (.splitStart 153 (.splitEnd 191 (.leaf ⟨130, 151, 177, 190, 150628082482⟩) (.leaf ⟨132, 152, 191, 209, 142878130987⟩)) (.splitEnd 195 (.splitStart 166 (.splitEnd 184 (.splitEnd 175 (.leaf ⟨154, 154, 174, 174, 81907487249⟩) (.splitEnd 183 (.leaf ⟨153, 153, 175, 175, 211277648658⟩) (.leaf ⟨159, 159, 183, 183, 146854195745⟩))) (.leaf ⟨153, 158, 184, 193, 146888864290⟩)) (.splitStart 169 (.splitEnd 189 (.residual 166 20) (.splitStart 168 (.residual 167 22) (.residual 168 22))) (.splitStart 175 (.splitStart 172 (.residual 169 22) (.leaf ⟨172, 172, 194, 194, 77596922643⟩)) (.leaf ⟨175, 176, 192, 193, 77596795169⟩)))) (.splitStart 171 (.leaf ⟨155, 170, 197, 208, 146585822003⟩) (.splitStart 179 (.leaf ⟨171, 178, 196, 205, 77880959761⟩) (.splitEnd 200 (.splitStart 184 (.leaf ⟨179, 179, 195, 195, 73569214737⟩) (.leaf ⟨184, 184, 198, 198, 73317617937⟩)) (.splitEnd 209 (.leaf ⟨182, 182, 200, 200, 73318666514⟩) (.leaf ⟨185, 185, 209, 209, 77616783889⟩))))))))) (.splitStart 156 (.leaf ⟨82, 155, 210, 256, 224466842555⟩) (.splitStart 188 (.splitEnd 234 (.splitStart 173 (.leaf ⟨157, 172, 210, 233, 288487584307⟩) (.splitEnd 222 (.splitStart 181 (.leaf ⟨173, 180, 216, 220, 146619381035⟩) (.splitStart 186 (.leaf ⟨181, 181, 215, 215, 211311340322⟩) (.splitEnd 217 (.leaf ⟨186, 186, 212, 212, 284023923233⟩) (.leaf ⟨187, 187, 217, 217, 211311350306⟩)))) (.leaf ⟨175, 183, 222, 231, 77901013835⟩))) (.leaf ⟨156, 187, 234, 256, 220187468475⟩)) (.splitStart 205 (.splitEnd 233 (.splitEnd 222 (.splitStart 196 (.splitEnd 214 (.leaf ⟨189, 189, 211, 211, 90497499666⟩) (.splitStart 194 (.leaf ⟨190, 190, 214, 214, 82444435985⟩) (.residual 194 24))) (.splitStart 197 (.leaf ⟨196, 196, 220, 220, 146852164146⟩) (.splitStart 199 (.leaf ⟨197, 197, 219, 219, 146853147170⟩) (.leaf ⟨199, 199, 221, 221, 77897867794⟩)))) (.splitStart 192 (.leaf ⟨188, 191, 224, 232, 77901013842⟩) (.splitStart 195 (.leaf ⟨192, 193, 225, 226, 279746720309⟩) (.splitEnd 229 (.leaf ⟨200, 200, 222, 222, 77598040593⟩) (.leaf ⟨195, 195, 229, 229, 146634056523⟩))))) (.leaf ⟨188, 204, 233, 256, 228222706213⟩)) (.splitStart 217 (.splitEnd 247 (.splitEnd 232 (.splitStart 215 (.leaf ⟨206, 206, 228, 228, 73352221204⟩) (.leaf ⟨215, 216, 230, 231, 73300779538⟩)) (.splitEnd 235 (.leaf ⟨211, 214, 232, 233, 77595812130⟩) (.leaf ⟨205, 206, 235, 244, 155208261924⟩))) (.leaf ⟨207, 214, 247, 256, 90768613922⟩)) (.splitStart 226 (.splitEnd 240 (.splitStart 218 (.leaf ⟨217, 217, 237, 237, 150610187025⟩) (.splitStart 223 (.leaf ⟨218, 218, 236, 236, 219598098737⟩) (.leaf ⟨223, 223, 239, 239, 73838825745⟩))) (.splitEnd 246 (.splitStart 225 (.leaf ⟨224, 224, 240, 240, 73334403345⟩) (.leaf ⟨225, 225, 241, 241, 73302876945⟩)) (.splitEnd 251 (.leaf ⟨220, 220, 246, 246, 416900265490⟩) (.leaf ⟨221, 221, 251, 251, 94777783825⟩)))) (.splitEnd 245 (.splitStart 227 (.leaf ⟨226, 226, 242, 242, 73300906545⟩) (.leaf ⟨227, 228, 243, 244, 73300783394⟩)) (.splitEnd 255 (.splitStart 238 (.leaf ⟨229, 229, 245, 245, 73300775699⟩) (.leaf ⟨238, 238, 250, 250, 73300775185⟩)) (.leaf ⟨232, 233, 255, 256, 75985129761⟩))))))))))

theorem join_9_10_i : Certified 9 10 true :=
  ⟨data_9_10_i, by decide +kernel⟩

private def data_9_11_s : Tree :=
(.splitStart 201 (.leaf ⟨79, 200, 257, 380, 284596389051⟩) (.splitEnd 330 (.splitEnd 292 (.splitStart 231 (.splitEnd 276 (.leaf ⟨205, 229, 257, 275, 150896718387⟩) (.leaf ⟨203, 230, 276, 291, 215069962827⟩)) (.splitEnd 275 (.splitStart 245 (.splitEnd 266 (.splitStart 240 (.leaf ⟨231, 236, 257, 260, 150628012305⟩) (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18))) (.splitEnd 270 (.leaf ⟨238, 239, 266, 267, 82177106225⟩) (.leaf ⟨242, 244, 270, 274, 146854257202⟩))) (.splitEnd 266 (.splitStart 251 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨251, 252, 264, 265, 73300779281⟩)) (.splitEnd 272 (.splitStart 250 (.leaf ⟨245, 245, 271, 271, 77613633970⟩) (.leaf ⟨250, 250, 266, 266, 73300906258⟩)) (.leaf ⟨246, 247, 272, 273, 146854252834⟩)))) (.splitStart 240 (.leaf ⟨231, 238, 275, 288, 215337937714⟩) (.splitStart 249 (.leaf ⟨240, 248, 277, 290, 215322145826⟩) (.leaf ⟨249, 255, 282, 285, 219614946067⟩))))) (.leaf ⟨201, 254, 292, 329, 765363171906⟩)) (.leaf ⟨201, 255, 330, 432, 306086984635⟩)))

theorem join_9_11_s : Certified 9 11 false :=
  ⟨data_9_11_s, by decide +kernel⟩

private def data_9_12_s : Tree :=
(.splitStart 203 (.leaf ⟨79, 202, 257, 374, 292683012923⟩) (.splitEnd 332 (.splitEnd 294 (.splitStart 227 (.leaf ⟨203, 226, 257, 293, 215593657139⟩) (.splitEnd 273 (.splitStart 246 (.splitStart 237 (.leaf ⟨228, 236, 257, 272, 146601484817⟩) (.splitEnd 267 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨237, 244, 267, 272, 77629301298⟩))) (.splitEnd 266 (.splitStart 252 (.leaf ⟨248, 249, 262, 263, 73301823762⟩) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)) (.splitStart 251 (.leaf ⟨246, 247, 270, 271, 73302876450⟩) (.splitStart 254 (.leaf ⟨251, 251, 269, 269, 142020260129⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩))))) (.splitStart 243 (.leaf ⟨227, 242, 273, 289, 215321031089⟩) (.splitEnd 290 (.splitStart 249 (.leaf ⟨243, 248, 277, 286, 215321031458⟩) (.splitEnd 285 (.leaf ⟨255, 255, 275, 275, 73854423315⟩) (.leaf ⟨249, 249, 285, 285, 146887811867⟩))) (.leaf ⟨247, 254, 290, 293, 151450751537⟩))))) (.leaf ⟨204, 255, 294, 331, 361903825700⟩)) (.leaf ⟨203, 255, 332, 429, 150923361211⟩)))

theorem join_9_12_s : Certified 9 12 false :=
  ⟨data_9_12_s, by decide +kernel⟩

private def data_9_13_s : Tree :=
(.splitStart 205 (.leaf ⟨79, 204, 257, 377, 224214140091⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 231 (.splitEnd 280 (.leaf ⟨208, 227, 257, 279, 219619144483⟩) (.leaf ⟨205, 229, 280, 295, 219633959611⟩)) (.splitEnd 280 (.splitStart 241 (.splitEnd 268 (.splitEnd 260 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.leaf ⟨240, 240, 258, 258, 73586057505⟩)) (.leaf ⟨233, 236, 260, 267, 146601484817⟩)) (.leaf ⟨231, 239, 268, 279, 215337775393⟩)) (.splitStart 252 (.splitEnd 263 (.splitStart 248 (.residual 241 18) (.leaf ⟨248, 248, 262, 262, 73317552417⟩)) (.splitStart 249 (.leaf ⟨243, 243, 269, 269, 142306583329⟩) (.leaf ⟨249, 249, 263, 263, 73301823762⟩))) (.splitStart 254 (.leaf ⟨252, 253, 264, 265, 73300775185⟩) (.leaf ⟨254, 255, 266, 267, 73300775185⟩)))) (.splitStart 244 (.leaf ⟨232, 243, 280, 290, 215590511419⟩) (.leaf ⟨244, 254, 282, 295, 219901269027⟩)))) (.leaf ⟨205, 255, 296, 334, 288622850899⟩)) (.leaf ⟨205, 255, 335, 427, 220179708859⟩)))

theorem join_9_13_s : Certified 9 13 false :=
  ⟨data_9_13_s, by decide +kernel⟩

private def data_9_14_s : Tree :=
(.splitStart 204 (.leaf ⟨79, 203, 257, 382, 292699714747⟩) (.splitEnd 334 (.splitEnd 294 (.splitStart 230 (.splitEnd 276 (.leaf ⟨208, 229, 257, 273, 146601628211⟩) (.leaf ⟨204, 228, 276, 293, 357057045435⟩)) (.splitEnd 277 (.splitStart 242 (.splitEnd 260 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 73328038179⟩) (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18))) (.leaf ⟨230, 239, 260, 276, 142021435923⟩)) (.splitStart 249 (.splitEnd 269 (.splitEnd 268 (.leaf ⟨248, 248, 262, 262, 73317552417⟩) (.leaf ⟨246, 246, 268, 268, 77613568547⟩)) (.leaf ⟨242, 245, 269, 270, 73569276338⟩)) (.splitStart 252 (.splitEnd 267 (.leaf ⟨249, 249, 263, 263, 73301823762⟩) (.leaf ⟨251, 251, 267, 267, 77595742482⟩)) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)))) (.splitStart 247 (.leaf ⟨232, 246, 277, 293, 357055013187⟩) (.splitEnd 287 (.leaf ⟨252, 255, 278, 286, 147138355729⟩) (.leaf ⟨247, 255, 287, 293, 155208847906⟩))))) (.leaf ⟨204, 255, 294, 333, 159522140738⟩)) (.leaf ⟨204, 255, 334, 428, 288371751867⟩)))

theorem join_9_14_s : Certified 9 14 false :=
  ⟨data_9_14_s, by decide +kernel⟩

private def data_9_15_s : Tree :=
(.splitStart 201 (.leaf ⟨79, 200, 257, 378, 220171879611⟩) (.splitEnd 332 (.splitEnd 293 (.splitStart 229 (.splitEnd 274 (.leaf ⟨201, 225, 257, 273, 215325221684⟩) (.leaf ⟨202, 228, 274, 292, 223929967467⟩)) (.splitEnd 275 (.splitStart 240 (.splitEnd 268 (.splitEnd 266 (.leaf ⟨231, 236, 257, 260, 150628012305⟩) (.leaf ⟨230, 237, 266, 267, 142575018785⟩)) (.leaf ⟨232, 239, 268, 274, 147155198513⟩)) (.splitStart 250 (.splitStart 248 (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18)) (.leaf ⟨248, 249, 262, 263, 73301823762⟩)) (.splitEnd 268 (.leaf ⟨251, 252, 264, 265, 73300779281⟩) (.splitStart 255 (.leaf ⟨250, 250, 268, 268, 279459205652⟩) (.leaf ⟨255, 255, 273, 273, 77612519699⟩))))) (.splitStart 245 (.leaf ⟨229, 244, 275, 291, 150913303588⟩) (.leaf ⟨245, 255, 283, 292, 223912075796⟩)))) (.leaf ⟨202, 255, 293, 331, 769657094692⟩)) (.leaf ⟨201, 255, 332, 431, 224231406523⟩)))

theorem join_9_15_s : Certified 9 15 false :=
  ⟨data_9_15_s, by decide +kernel⟩

private def data_9_16_s : Tree :=
(.splitStart 204 (.leaf ⟨79, 203, 257, 374, 322999436363⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 228 (.leaf ⟨204, 227, 257, 296, 155463131939⟩) (.splitEnd 274 (.splitStart 243 (.splitEnd 266 (.splitStart 240 (.leaf ⟨231, 236, 257, 260, 150628012305⟩) (.splitStart 241 (.leaf ⟨240, 240, 258, 258, 73586057505⟩) (.residual 241 18))) (.leaf ⟨228, 237, 266, 273, 146601550115⟩)) (.splitStart 249 (.splitEnd 267 (.splitStart 248 (.leaf ⟨244, 244, 266, 266, 142305468978⟩) (.leaf ⟨248, 248, 262, 262, 73317552417⟩)) (.leaf ⟨243, 247, 267, 269, 73587036706⟩)) (.splitEnd 265 (.splitStart 252 (.leaf ⟨249, 249, 263, 263, 73301823762⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitEnd 272 (.leaf ⟨253, 253, 265, 265, 73300775185⟩) (.leaf ⟨254, 254, 272, 272, 73301823761⟩))))) (.splitStart 240 (.leaf ⟨231, 239, 274, 292, 146869994059⟩) (.splitEnd 286 (.splitStart 242 (.leaf ⟨240, 241, 275, 282, 81925382715⟩) (.leaf ⟨242, 255, 278, 281, 215068385826⟩)) (.leaf ⟨241, 252, 286, 293, 254228439587⟩))))) (.leaf ⟨204, 255, 297, 334, 288922680130⟩)) (.leaf ⟨204, 255, 335, 431, 224233503675⟩)))

theorem join_9_16_s : Certified 9 16 false :=
  ⟨data_9_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (9 : Fin 17) ≠ b) : Certified 9 b false := by
  have hv : b.val ≠ 9 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_9_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_9_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_9_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_9_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_9_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_9_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_9_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_9_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_9_8_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_9_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_9_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_9_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_9_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_9_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_9_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_9_16_s

theorem interior : Certified 9 (nextLetter 9) true := join_9_10_i
end Tangrams.Certificate.Row9
