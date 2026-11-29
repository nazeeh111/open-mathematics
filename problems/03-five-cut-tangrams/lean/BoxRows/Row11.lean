import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row11
open Tangrams.Boxes

private def data_11_0_s : Tree :=
(.splitStart 202 (.leaf ⟨83, 201, 257, 375, 224736330683⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 228 (.leaf ⟨202, 227, 257, 293, 219633754931⟩) (.splitEnd 277 (.splitStart 239 (.splitEnd 272 (.splitEnd 269 (.leaf ⟨228, 234, 258, 268, 146334167843⟩) (.leaf ⟨235, 236, 269, 270, 73587106619⟩)) (.leaf ⟨228, 232, 272, 276, 224447902251⟩)) (.splitStart 247 (.splitStart 244 (.splitEnd 267 (.leaf ⟨243, 243, 261, 261, 73586057506⟩) (.leaf ⟨239, 239, 267, 267, 73587106091⟩)) (.splitStart 246 (.leaf ⟨244, 244, 260, 260, 77596791058⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩))) (.splitEnd 271 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.splitStart 255 (.leaf ⟨250, 250, 276, 276, 279764410915⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 246 (.leaf ⟨231, 245, 281, 294, 151165023035⟩) (.splitEnd 285 (.leaf ⟨248, 252, 277, 284, 215338918418⟩) (.leaf ⟨246, 254, 285, 289, 215322075825⟩))))) (.leaf ⟨202, 255, 295, 333, 284057350987⟩)) (.leaf ⟨202, 255, 334, 425, 426868718523⟩)))

theorem join_11_0_s : Certified 11 0 false :=
  ⟨data_11_0_s, by decide +kernel⟩

private def data_11_1_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨83, 178, 257, 308, 222050368443⟩) (.splitStart 218 (.leaf ⟨179, 217, 257, 307, 151719719483⟩) (.splitEnd 282 (.splitStart 241 (.splitEnd 270 (.leaf ⟨218, 231, 257, 269, 142323430434⟩) (.leaf ⟨223, 238, 270, 279, 215337804465⟩)) (.splitEnd 268 (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16))) (.splitStart 252 (.splitStart 249 (.residual 248 16) (.leaf ⟨249, 249, 265, 265, 77864247570⟩)) (.splitStart 253 (.leaf ⟨252, 252, 266, 266, 73317552417⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩)))) (.splitStart 251 (.splitEnd 271 (.leaf ⟨242, 250, 268, 270, 77880959506⟩) (.leaf ⟨241, 246, 271, 280, 146601484836⟩)) (.splitEnd 275 (.splitEnd 274 (.leaf ⟨251, 251, 269, 269, 73317552418⟩) (.leaf ⟨254, 254, 274, 274, 81891758354⟩)) (.leaf ⟨253, 255, 275, 281, 81924334097⟩))))) (.splitStart 239 (.leaf ⟨218, 236, 282, 308, 288353297339⟩) (.leaf ⟨239, 255, 282, 307, 353045193250⟩))))) (.leaf ⟨140, 255, 309, 431, 224466912443⟩))

theorem join_11_1_s : Certified 11 1 false :=
  ⟨data_11_1_s, by decide +kernel⟩

private def data_11_2_s : Tree :=
(.splitEnd 311 (.splitStart 179 (.leaf ⟨83, 178, 257, 310, 222050368443⟩) (.splitStart 219 (.leaf ⟨179, 216, 257, 310, 151719719979⟩) (.splitEnd 285 (.splitStart 235 (.splitEnd 270 (.leaf ⟨219, 230, 257, 268, 78151623203⟩) (.leaf ⟨223, 234, 270, 282, 215337804587⟩)) (.splitEnd 269 (.splitStart 247 (.splitEnd 262 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 246 (.leaf ⟨240, 240, 268, 268, 146600505906⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩))) (.splitStart 249 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.splitStart 250 (.leaf ⟨249, 249, 265, 265, 77864247570⟩) (.leaf ⟨250, 250, 266, 266, 73317556754⟩)))) (.splitStart 241 (.leaf ⟨235, 239, 269, 279, 146869989954⟩) (.splitStart 244 (.leaf ⟨241, 242, 271, 272, 78150439467⟩) (.splitStart 254 (.leaf ⟨244, 244, 284, 284, 283772138283⟩) (.leaf ⟨254, 254, 276, 276, 142305534481⟩)))))) (.splitStart 235 (.leaf ⟨219, 234, 285, 310, 293184156859⟩) (.splitEnd 300 (.leaf ⟨236, 255, 285, 295, 284326769458⟩) (.leaf ⟨235, 254, 300, 308, 219632845755⟩)))))) (.leaf ⟨133, 255, 311, 434, 224214270907⟩))

theorem join_11_2_s : Certified 11 2 false :=
  ⟨data_11_2_s, by decide +kernel⟩

private def data_11_3_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨83, 178, 257, 308, 222050368443⟩) (.splitStart 218 (.leaf ⟨179, 217, 257, 308, 220439196219⟩) (.splitEnd 283 (.splitStart 234 (.splitEnd 270 (.leaf ⟨220, 232, 257, 268, 146871099937⟩) (.leaf ⟨218, 233, 270, 279, 146869986107⟩)) (.splitStart 246 (.splitEnd 276 (.splitEnd 265 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.leaf ⟨241, 242, 265, 266, 142038082339⟩)) (.leaf ⟨234, 245, 276, 281, 146600501787⟩)) (.splitEnd 269 (.splitStart 248 (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16)) (.splitStart 251 (.residual 248 16) (.leaf ⟨251, 251, 267, 267, 77864178193⟩))) (.splitStart 252 (.leaf ⟨249, 250, 271, 272, 142305468706⟩) (.splitStart 255 (.leaf ⟨252, 252, 270, 270, 142305464594⟩) (.leaf ⟨255, 255, 269, 269, 77612519697⟩)))))) (.leaf ⟨218, 255, 283, 308, 146870051394⟩)))) (.leaf ⟨131, 255, 309, 435, 299358237787⟩))

theorem join_11_3_s : Certified 11 3 false :=
  ⟨data_11_3_s, by decide +kernel⟩

private def data_11_4_s : Tree :=
(.splitStart 203 (.leaf ⟨83, 202, 257, 381, 224734295227⟩) (.splitEnd 333 (.splitEnd 292 (.splitStart 228 (.leaf ⟨203, 227, 257, 291, 151182717506⟩) (.splitEnd 275 (.splitStart 247 (.splitStart 242 (.splitStart 231 (.leaf ⟨228, 230, 258, 268, 78151623203⟩) (.leaf ⟨231, 241, 265, 267, 146601485092⟩)) (.splitEnd 262 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 246 (.leaf ⟨242, 242, 266, 266, 142038082339⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩)))) (.splitEnd 269 (.splitEnd 267 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.leaf ⟨250, 251, 267, 268, 142305468945⟩)) (.splitStart 253 (.splitStart 252 (.leaf ⟨249, 249, 269, 269, 77864247570⟩) (.leaf ⟨252, 252, 270, 270, 215052522017⟩)) (.splitStart 254 (.residual 253 18) (.leaf ⟨254, 254, 272, 272, 146853138707⟩))))) (.splitStart 237 (.leaf ⟨228, 236, 275, 291, 220722307762⟩) (.splitStart 244 (.leaf ⟨237, 240, 278, 288, 219766993458⟩) (.splitStart 251 (.leaf ⟨244, 245, 281, 290, 432467550754⟩) (.leaf ⟨251, 255, 283, 291, 78973899282⟩)))))) (.leaf ⟨203, 255, 292, 332, 215862163010⟩)) (.leaf ⟨203, 255, 333, 426, 156283681723⟩)))

theorem join_11_4_s : Certified 11 4 false :=
  ⟨data_11_4_s, by decide +kernel⟩

private def data_11_5_s : Tree :=
(.splitEnd 309 (.splitStart 177 (.leaf ⟨83, 176, 257, 307, 254296177595⟩) (.splitStart 215 (.leaf ⟨177, 214, 257, 306, 365914436411⟩) (.splitEnd 282 (.splitStart 236 (.splitEnd 267 (.leaf ⟨215, 228, 257, 265, 150914282019⟩) (.leaf ⟨217, 233, 267, 278, 284309992243⟩)) (.splitEnd 269 (.splitStart 246 (.splitEnd 261 (.leaf ⟨244, 244, 260, 260, 77596791058⟩) (.splitEnd 268 (.leaf ⟨243, 243, 261, 261, 73586057506⟩) (.leaf ⟨240, 240, 268, 268, 146600505906⟩))) (.splitStart 248 (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16)) (.splitStart 249 (.residual 248 16) (.leaf ⟨249, 249, 265, 265, 77864247570⟩)))) (.splitStart 252 (.leaf ⟨236, 245, 269, 280, 146601554482⟩) (.leaf ⟨252, 255, 275, 278, 146583724321⟩)))) (.splitStart 235 (.leaf ⟨215, 234, 282, 308, 185812013867⟩) (.leaf ⟨235, 254, 285, 307, 185256260130⟩))))) (.leaf ⟨136, 255, 309, 431, 289158806331⟩))

theorem join_11_5_s : Certified 11 5 false :=
  ⟨data_11_5_s, by decide +kernel⟩

private def data_11_6_s : Tree :=
(.splitEnd 310 (.splitStart 179 (.leaf ⟨83, 178, 257, 309, 222050368443⟩) (.splitStart 219 (.leaf ⟨179, 218, 257, 309, 151459607333⟩) (.splitEnd 283 (.splitStart 238 (.splitEnd 268 (.leaf ⟨220, 229, 257, 267, 78151623204⟩) (.leaf ⟨219, 237, 268, 279, 155192599346⟩)) (.splitEnd 269 (.splitStart 246 (.splitEnd 265 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.leaf ⟨240, 241, 265, 266, 146601485092⟩)) (.splitEnd 264 (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16)) (.splitEnd 268 (.residual 248 16) (.leaf ⟨250, 250, 268, 268, 73317556754⟩)))) (.splitStart 249 (.leaf ⟨238, 247, 275, 281, 146887811891⟩) (.splitEnd 271 (.leaf ⟨249, 252, 269, 270, 73587036705⟩) (.splitEnd 282 (.residual 255 16) (.leaf ⟨252, 252, 282, 282, 211277722289⟩)))))) (.splitStart 237 (.leaf ⟨219, 236, 283, 309, 159771796411⟩) (.splitEnd 296 (.leaf ⟨243, 255, 283, 295, 219901338146⟩) (.leaf ⟨237, 255, 296, 308, 284023927611⟩)))))) (.leaf ⟨137, 255, 310, 433, 155779880283⟩))

theorem join_11_6_s : Certified 11 6 false :=
  ⟨data_11_6_s, by decide +kernel⟩

private def data_11_7_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨83, 178, 257, 308, 222050368443⟩) (.splitStart 217 (.leaf ⟨179, 216, 257, 308, 151703991099⟩) (.splitEnd 285 (.splitStart 238 (.splitEnd 272 (.splitStart 226 (.leaf ⟨220, 224, 263, 266, 142323429931⟩) (.splitEnd 269 (.leaf ⟨227, 228, 257, 258, 150914347299⟩) (.leaf ⟨226, 237, 269, 270, 146635100850⟩))) (.leaf ⟨218, 233, 272, 283, 220152800059⟩)) (.splitEnd 271 (.splitStart 244 (.splitEnd 267 (.splitEnd 265 (.leaf ⟨243, 243, 261, 261, 73586057506⟩) (.leaf ⟨241, 241, 265, 265, 142038082340⟩)) (.leaf ⟨238, 239, 267, 268, 146600505922⟩)) (.splitStart 247 (.splitStart 246 (.leaf ⟨244, 244, 260, 260, 77596791058⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩)) (.splitStart 248 (.residual 247 16) (.residual 248 16)))) (.splitEnd 276 (.splitStart 252 (.leaf ⟨245, 249, 273, 275, 215322141218⟩) (.leaf ⟨252, 255, 271, 272, 77612520209⟩)) (.splitStart 251 (.leaf ⟨244, 250, 276, 278, 215322141202⟩) (.leaf ⟨251, 254, 277, 284, 150897570065⟩))))) (.leaf ⟨217, 254, 285, 308, 142326641442⟩)))) (.leaf ⟨133, 255, 309, 432, 228761814203⟩))

theorem join_11_7_s : Certified 11 7 false :=
  ⟨data_11_7_s, by decide +kernel⟩

private def data_11_8_s : Tree :=
(.splitStart 202 (.leaf ⟨83, 201, 257, 372, 224735347643⟩) (.splitEnd 332 (.splitEnd 293 (.splitStart 228 (.leaf ⟨202, 227, 257, 292, 219633754946⟩) (.splitEnd 276 (.splitStart 243 (.splitEnd 271 (.leaf ⟨228, 230, 258, 268, 78151623203⟩) (.leaf ⟨232, 239, 271, 274, 146601550123⟩)) (.splitEnd 264 (.splitStart 246 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16))) (.splitEnd 268 (.splitStart 249 (.residual 248 16) (.leaf ⟨249, 249, 265, 265, 77864247570⟩)) (.splitEnd 275 (.leaf ⟨250, 250, 268, 268, 73317556754⟩) (.leaf ⟨255, 255, 275, 275, 146585755937⟩))))) (.splitStart 244 (.leaf ⟨229, 243, 276, 292, 288076473122⟩) (.leaf ⟨244, 254, 278, 292, 215321092386⟩)))) (.leaf ⟨202, 255, 293, 331, 288336622387⟩)) (.leaf ⟨202, 255, 332, 422, 361913105339⟩)))

theorem join_11_8_s : Certified 11 8 false :=
  ⟨data_11_8_s, by decide +kernel⟩

private def data_11_9_s : Tree :=
(.splitStart 204 (.leaf ⟨83, 203, 257, 379, 361905802043⟩) (.splitEnd 334 (.splitEnd 294 (.splitStart 228 (.splitEnd 276 (.leaf ⟨206, 227, 257, 272, 151166075458⟩) (.leaf ⟨204, 227, 276, 293, 151703921851⟩)) (.splitEnd 274 (.splitStart 244 (.splitStart 240 (.splitEnd 271 (.leaf ⟨228, 230, 258, 270, 78151623443⟩) (.leaf ⟨229, 239, 271, 273, 150898549291⟩)) (.splitEnd 269 (.splitEnd 268 (.leaf ⟨243, 243, 261, 261, 73586057506⟩) (.leaf ⟨242, 242, 268, 268, 142038082339⟩)) (.leaf ⟨240, 241, 269, 272, 146601485092⟩))) (.splitEnd 265 (.splitStart 247 (.splitStart 246 (.leaf ⟨244, 244, 260, 260, 77596791058⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩)) (.splitStart 248 (.residual 247 16) (.residual 248 16))) (.splitEnd 267 (.splitStart 252 (.leaf ⟨249, 249, 265, 265, 77864247570⟩) (.leaf ⟨252, 252, 266, 266, 73317552417⟩)) (.splitStart 253 (.leaf ⟨250, 250, 270, 270, 142305468946⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩))))) (.splitStart 238 (.leaf ⟨229, 237, 274, 293, 151703921211⟩) (.splitStart 249 (.leaf ⟨238, 245, 280, 292, 421488894514⟩) (.splitEnd 289 (.splitStart 255 (.leaf ⟨252, 252, 284, 284, 163801342754⟩) (.leaf ⟨255, 255, 283, 283, 163497455921⟩)) (.leaf ⟨249, 250, 289, 290, 146605749547⟩)))))) (.leaf ⟨204, 255, 294, 333, 284091961907⟩)) (.leaf ⟨204, 255, 334, 425, 293185764283⟩)))

theorem join_11_9_s : Certified 11 9 false :=
  ⟨data_11_9_s, by decide +kernel⟩

private def data_11_10_s : Tree :=
(.splitStart 204 (.leaf ⟨83, 203, 257, 375, 362173127483⟩) (.splitEnd 331 (.splitEnd 293 (.splitStart 228 (.leaf ⟨204, 227, 257, 292, 220187403074⟩) (.splitEnd 276 (.splitStart 241 (.splitEnd 271 (.splitEnd 269 (.leaf ⟨228, 230, 258, 266, 78151623443⟩) (.leaf ⟨234, 239, 269, 270, 146584773699⟩)) (.leaf ⟨229, 238, 271, 275, 223943467697⟩)) (.splitStart 247 (.splitEnd 262 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 246 (.leaf ⟨241, 241, 267, 267, 146316333637⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩))) (.splitStart 249 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.splitStart 250 (.leaf ⟨249, 249, 265, 265, 77864247570⟩) (.leaf ⟨250, 250, 266, 266, 73317556754⟩))))) (.splitStart 243 (.leaf ⟨228, 242, 276, 292, 146751496772⟩) (.splitStart 250 (.leaf ⟨243, 246, 277, 286, 150896452132⟩) (.leaf ⟨250, 255, 282, 289, 146601484834⟩))))) (.leaf ⟨204, 255, 293, 330, 353567384242⟩)) (.leaf ⟨204, 255, 331, 429, 305786502075⟩)))

theorem join_11_10_s : Certified 11 10 false :=
  ⟨data_11_10_s, by decide +kernel⟩

private def data_11_12_s : Tree :=
(.splitEnd 308 (.splitStart 178 (.leaf ⟨83, 177, 257, 307, 220305537979⟩) (.splitStart 216 (.leaf ⟨178, 215, 257, 307, 151719719995⟩) (.splitEnd 283 (.splitStart 236 (.splitEnd 269 (.leaf ⟨216, 230, 257, 268, 78151619363⟩) (.leaf ⟨217, 233, 269, 281, 215354585915⟩)) (.splitEnd 270 (.splitStart 247 (.splitEnd 262 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitEnd 269 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.leaf ⟨241, 241, 269, 269, 77880959515⟩))) (.splitEnd 265 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.splitEnd 268 (.leaf ⟨249, 249, 265, 265, 77864247570⟩) (.leaf ⟨250, 250, 268, 268, 73317556754⟩)))) (.splitStart 252 (.leaf ⟨236, 245, 270, 275, 77882073906⟩) (.splitEnd 277 (.leaf ⟨252, 253, 271, 272, 142288752930⟩) (.leaf ⟨254, 255, 277, 282, 150879736098⟩))))) (.splitStart 235 (.leaf ⟨216, 233, 285, 307, 288371192763⟩) (.splitEnd 293 (.leaf ⟨235, 249, 283, 292, 284024836667⟩) (.leaf ⟨237, 255, 293, 307, 286441808675⟩)))))) (.leaf ⟨134, 255, 308, 431, 229332239284⟩))

theorem join_11_12_s : Certified 11 12 false :=
  ⟨data_11_12_s, by decide +kernel⟩

private def data_11_12_i : Tree :=
(.splitEnd 177 (.splitStart 48 (.splitEnd 106 (.splitEnd 72 (.splitEnd 53 (.splitEnd 41 (.splitEnd 32 (.splitStart 3 (.splitEnd 23 (.leaf ⟨0, 0, 22, 22, 81907557138⟩) (.leaf ⟨1, 2, 23, 30, 146869981745⟩)) (.splitStart 7 (.leaf ⟨3, 3, 31, 31, 82159149371⟩) (.leaf ⟨7, 10, 26, 27, 73317618193⟩))) (.splitStart 9 (.leaf ⟨4, 6, 32, 34, 142573900315⟩) (.leaf ⟨9, 16, 37, 40, 210741895458⟩))) (.splitStart 17 (.leaf ⟨0, 15, 41, 50, 215371358755⟩) (.splitStart 22 (.leaf ⟨17, 21, 47, 49, 219616125474⟩) (.splitEnd 46 (.leaf ⟨23, 24, 44, 45, 210756637217⟩) (.splitStart 28 (.leaf ⟨22, 22, 46, 46, 73319653906⟩) (.leaf ⟨28, 28, 52, 52, 86724645397⟩)))))) (.splitStart 23 (.leaf ⟨1, 20, 54, 69, 147155266338⟩) (.splitStart 34 (.splitEnd 57 (.leaf ⟨25, 33, 53, 55, 78419005729⟩) (.leaf ⟨23, 31, 57, 69, 146335281685⟩)) (.splitStart 38 (.leaf ⟨34, 36, 60, 63, 142054925073⟩) (.leaf ⟨38, 45, 67, 70, 77898846514⟩))))) (.splitStart 24 (.leaf ⟨0, 23, 72, 105, 352794584251⟩) (.splitEnd 89 (.splitStart 36 (.leaf ⟨24, 35, 74, 88, 353045189179⟩) (.leaf ⟨36, 46, 72, 80, 215070417187⟩)) (.leaf ⟨25, 47, 89, 105, 146618395451⟩)))) (.leaf ⟨0, 47, 106, 176, 215874685883⟩)) (.splitEnd 143 (.splitEnd 120 (.splitEnd 101 (.splitEnd 87 (.splitEnd 82 (.splitEnd 78 (.splitEnd 66 (.leaf ⟨49, 49, 65, 65, 73317622034⟩) (.splitEnd 73 (.leaf ⟨48, 48, 66, 66, 73570324754⟩) (.leaf ⟨51, 51, 73, 73, 154921943569⟩))) (.splitStart 62 (.leaf ⟨56, 56, 78, 78, 73570324787⟩) (.leaf ⟨62, 63, 80, 81, 77596791313⟩))) (.splitStart 60 (.leaf ⟨49, 52, 83, 86, 142308684578⟩) (.splitStart 61 (.leaf ⟨60, 60, 82, 82, 142038143250⟩) (.splitStart 65 (.leaf ⟨61, 61, 85, 85, 283755290898⟩) (.leaf ⟨65, 65, 83, 83, 73854427410⟩))))) (.splitStart 59 (.leaf ⟨53, 58, 88, 98, 215606313506⟩) (.splitStart 64 (.leaf ⟨59, 63, 87, 96, 82194874897⟩) (.splitStart 80 (.splitStart 78 (.leaf ⟨64, 64, 100, 100, 150896521803⟩) (.leaf ⟨78, 78, 94, 94, 77612519698⟩)) (.leaf ⟨80, 81, 95, 96, 142037094673⟩))))) (.splitStart 75 (.leaf ⟨50, 73, 103, 119, 146869989939⟩) (.splitStart 85 (.splitEnd 109 (.splitStart 77 (.leaf ⟨76, 76, 102, 102, 77882003995⟩) (.splitStart 84 (.leaf ⟨77, 77, 101, 101, 142038147362⟩) (.leaf ⟨84, 84, 108, 108, 150879744546⟩))) (.leaf ⟨75, 80, 109, 117, 151165018660⟩)) (.splitStart 90 (.leaf ⟨85, 89, 113, 119, 151180616226⟩) (.splitStart 96 (.leaf ⟨90, 92, 116, 118, 78168265234⟩) (.splitEnd 115 (.leaf ⟨96, 96, 112, 112, 78132621585⟩) (.residual 97 18))))))) (.splitStart 84 (.leaf ⟨48, 83, 120, 141, 155460973371⟩) (.splitStart 104 (.splitEnd 131 (.splitStart 94 (.leaf ⟨84, 93, 121, 128, 150913360162⟩) (.splitEnd 126 (.leaf ⟨94, 94, 120, 120, 211276706065⟩) (.leaf ⟨96, 102, 126, 130, 73602839091⟩))) (.leaf ⟨89, 103, 131, 142, 211026063922⟩)) (.splitEnd 129 (.splitStart 110 (.splitEnd 123 (.leaf ⟨104, 104, 122, 122, 77880959265⟩) (.splitEnd 128 (.leaf ⟨105, 105, 123, 123, 142306513426⟩) (.leaf ⟨108, 108, 128, 128, 73570263585⟩))) (.splitStart 112 (.splitStart 111 (.leaf ⟨110, 110, 124, 124, 73570259473⟩) (.leaf ⟨111, 111, 125, 125, 73317617953⟩)) (.splitStart 113 (.leaf ⟨112, 112, 126, 126, 73301827858⟩) (.leaf ⟨113, 113, 127, 127, 73300775442⟩)))) (.splitStart 118 (.leaf ⟨104, 109, 129, 136, 142021304866⟩) (.splitEnd 141 (.leaf ⟨122, 123, 135, 136, 73301823761⟩) (.leaf ⟨118, 119, 141, 142, 82427580705⟩))))))) (.splitStart 96 (.leaf ⟨48, 95, 143, 176, 357591818939⟩) (.splitStart 119 (.splitEnd 164 (.splitStart 108 (.leaf ⟨96, 107, 145, 160, 292780454451⟩) (.leaf ⟨108, 117, 143, 151, 348498563377⟩)) (.leaf ⟨96, 118, 164, 176, 219885617739⟩)) (.splitStart 134 (.splitEnd 158 (.splitStart 128 (.splitEnd 147 (.residual 126 20) (.splitEnd 157 (.residual 127 20) (.leaf ⟨119, 119, 157, 157, 219635063570⟩))) (.splitEnd 151 (.residual 128 20) (.splitStart 130 (.residual 129 22) (.leaf ⟨130, 130, 152, 152, 210775384851⟩)))) (.splitEnd 168 (.leaf ⟨120, 126, 158, 166, 219885621586⟩) (.leaf ⟨125, 133, 168, 173, 146888864299⟩))) (.splitEnd 166 (.splitEnd 156 (.splitStart 138 (.leaf ⟨137, 137, 153, 153, 81892806930⟩) (.splitStart 139 (.leaf ⟨138, 138, 154, 154, 81892806929⟩) (.residual 139 16))) (.splitEnd 164 (.splitStart 141 (.residual 140 16) (.residual 141 16)) (.leaf ⟨142, 143, 164, 165, 77865300243⟩))) (.splitStart 146 (.leaf ⟨134, 145, 172, 175, 77900030738⟩) (.splitStart 149 (.splitEnd 170 (.leaf ⟨146, 146, 166, 166, 146600502033⟩) (.leaf ⟨148, 148, 170, 170, 81925378595⟩)) (.splitStart 154 (.leaf ⟨149, 149, 171, 171, 81925378594⟩) (.leaf ⟨154, 154, 172, 172, 73838760465⟩)))))))))) (.splitStart 121 (.leaf ⟨2, 120, 177, 256, 288654382267⟩) (.splitStart 163 (.splitEnd 217 (.splitStart 145 (.leaf ⟨121, 144, 179, 216, 150913331763⟩) (.splitEnd 198 (.splitEnd 189 (.splitStart 159 (.leaf ⟨146, 158, 182, 188, 283772064578⟩) (.splitStart 160 (.leaf ⟨159, 159, 179, 179, 146584711473⟩) (.splitStart 161 (.residual 160 18) (.residual 161 16)))) (.leaf ⟨147, 162, 189, 197, 155174707506⟩)) (.leaf ⟨145, 162, 198, 216, 219885019954⟩))) (.leaf ⟨121, 162, 217, 256, 151469175739⟩)) (.splitEnd 231 (.splitEnd 212 (.splitStart 173 (.splitEnd 190 (.splitEnd 186 (.splitStart 166 (.residual 165 16) (.splitStart 167 (.leaf ⟨166, 166, 182, 182, 73301893410⟩) (.leaf ⟨167, 167, 183, 183, 77612523809⟩))) (.splitStart 171 (.leaf ⟨168, 168, 186, 186, 142289736210⟩) (.leaf ⟨171, 172, 188, 189, 73317618194⟩))) (.splitEnd 203 (.splitEnd 193 (.leaf ⟨170, 170, 190, 190, 77612585249⟩) (.leaf ⟨163, 166, 193, 202, 78167286050⟩)) (.leaf ⟨163, 168, 203, 209, 284327748139⟩))) (.splitEnd 204 (.splitEnd 200 (.splitEnd 192 (.leaf ⟨173, 173, 187, 187, 73570259217⟩) (.splitEnd 199 (.leaf ⟨176, 176, 192, 192, 73300840977⟩) (.leaf ⟨177, 177, 199, 199, 151147061809⟩))) (.splitStart 182 (.splitStart 178 (.leaf ⟨175, 175, 201, 201, 150912246546⟩) (.residual 178 22)) (.splitStart 183 (.residual 182 20) (.residual 183 20)))) (.splitStart 186 (.splitStart 179 (.leaf ⟨173, 173, 205, 205, 155192570146⟩) (.leaf ⟨179, 180, 207, 208, 211564052771⟩)) (.splitStart 193 (.splitStart 187 (.residual 186 18) (.residual 187 18)) (.leaf ⟨193, 194, 209, 210, 77864243729⟩))))) (.splitStart 191 (.splitStart 178 (.leaf ⟨167, 177, 212, 225, 288352838434⟩) (.splitEnd 224 (.leaf ⟨188, 190, 212, 216, 73586053683⟩) (.leaf ⟨178, 184, 224, 227, 284308935099⟩))) (.splitStart 199 (.splitEnd 221 (.leaf ⟨191, 198, 217, 220, 73586057761⟩) (.leaf ⟨194, 197, 221, 230, 279744487970⟩)) (.splitStart 206 (.splitEnd 225 (.leaf ⟨199, 199, 219, 219, 73301828130⟩) (.leaf ⟨200, 203, 225, 226, 146583720226⟩)) (.splitStart 210 (.leaf ⟨206, 207, 227, 228, 142023401745⟩) (.splitStart 211 (.leaf ⟨210, 210, 230, 230, 86470890514⟩) (.residual 211 18))))))) (.splitStart 195 (.leaf ⟨163, 194, 231, 256, 216145212484⟩) (.splitStart 213 (.splitEnd 248 (.splitEnd 238 (.splitEnd 232 (.leaf ⟨209, 209, 231, 231, 284022620449⟩) (.leaf ⟨205, 208, 232, 237, 86488912401⟩)) (.leaf ⟨195, 204, 238, 247, 211327586851⟩)) (.leaf ⟨198, 210, 248, 256, 219364340795⟩)) (.splitStart 220 (.splitEnd 246 (.leaf ⟨213, 215, 243, 245, 82429878834⟩) (.leaf ⟨216, 219, 246, 253, 211310228003⟩)) (.splitEnd 248 (.splitEnd 241 (.leaf ⟨222, 222, 240, 240, 142020256034⟩) (.splitEnd 247 (.leaf ⟨223, 223, 241, 241, 142020317473⟩) (.leaf ⟨221, 221, 247, 247, 215571571491⟩))) (.splitStart 230 (.splitEnd 256 (.leaf ⟨220, 220, 248, 248, 146349891867⟩) (.leaf ⟨226, 226, 256, 256, 146349961649⟩)) (.splitStart 231 (.leaf ⟨230, 230, 250, 250, 154906333457⟩) (.leaf ⟨231, 231, 251, 251, 215840076049⟩)))))))))))

theorem join_11_12_i : Certified 11 12 true :=
  ⟨data_11_12_i, by decide +kernel⟩

private def data_11_13_s : Tree :=
(.splitStart 204 (.leaf ⟨83, 203, 257, 372, 293453773627⟩) (.splitEnd 334 (.splitEnd 297 (.splitStart 228 (.leaf ⟨204, 227, 257, 296, 219633758771⟩) (.splitEnd 277 (.splitStart 243 (.splitEnd 272 (.splitEnd 267 (.leaf ⟨228, 228, 258, 258, 146334200099⟩) (.leaf ⟨236, 237, 267, 268, 77882073659⟩)) (.leaf ⟨234, 239, 272, 275, 77882073387⟩)) (.splitEnd 264 (.splitStart 246 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16))) (.splitEnd 269 (.splitStart 249 (.residual 248 16) (.leaf ⟨249, 249, 265, 265, 77864247570⟩)) (.splitEnd 276 (.leaf ⟨255, 255, 269, 269, 73569210641⟩) (.leaf ⟨254, 254, 276, 276, 142289735985⟩))))) (.splitStart 245 (.leaf ⟨228, 244, 277, 294, 219608650291⟩) (.splitEnd 291 (.leaf ⟨245, 255, 283, 289, 219901276691⟩) (.leaf ⟨246, 253, 291, 296, 78167421499⟩))))) (.leaf ⟨205, 254, 297, 333, 284325790795⟩)) (.leaf ⟨204, 255, 334, 428, 288655915963⟩)))

theorem join_11_13_s : Certified 11 13 false :=
  ⟨data_11_13_s, by decide +kernel⟩

private def data_11_14_s : Tree :=
(.splitEnd 308 (.splitStart 175 (.leaf ⟨83, 174, 257, 307, 224726334395⟩) (.splitStart 216 (.leaf ⟨175, 215, 257, 307, 322461446739⟩) (.splitEnd 284 (.splitStart 236 (.splitEnd 269 (.leaf ⟨216, 230, 257, 267, 142342296355⟩) (.leaf ⟨224, 235, 269, 281, 150898692883⟩)) (.splitEnd 268 (.splitStart 247 (.splitEnd 262 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.splitStart 246 (.leaf ⟨241, 241, 267, 267, 146316333637⟩) (.leaf ⟨246, 246, 262, 262, 142038082065⟩))) (.splitStart 249 (.splitStart 248 (.residual 247 16) (.residual 248 16)) (.splitStart 250 (.leaf ⟨249, 249, 265, 265, 77864247570⟩) (.leaf ⟨250, 250, 266, 266, 73317556754⟩)))) (.splitStart 245 (.splitEnd 276 (.splitEnd 273 (.leaf ⟨242, 242, 268, 268, 146316333621⟩) (.leaf ⟨239, 239, 273, 273, 296925344433⟩)) (.leaf ⟨236, 237, 276, 279, 296925340475⟩)) (.splitEnd 282 (.splitEnd 277 (.leaf ⟨251, 251, 269, 269, 73317552418⟩) (.leaf ⟨245, 245, 277, 277, 150896452403⟩)) (.leaf ⟨254, 255, 282, 283, 146618323490⟩))))) (.splitStart 236 (.leaf ⟨216, 235, 284, 307, 284311233723⟩) (.splitEnd 293 (.leaf ⟨242, 253, 284, 291, 146872283683⟩) (.leaf ⟨236, 254, 293, 307, 215589528635⟩)))))) (.leaf ⟨132, 255, 308, 435, 224216237131⟩))

theorem join_11_14_s : Certified 11 14 false :=
  ⟨data_11_14_s, by decide +kernel⟩

private def data_11_15_s : Tree :=
(.splitStart 202 (.leaf ⟨83, 201, 257, 373, 224735217083⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 227 (.leaf ⟨202, 226, 257, 294, 219632771907⟩) (.splitEnd 276 (.splitStart 240 (.splitEnd 269 (.leaf ⟨227, 230, 257, 267, 78151622963⟩) (.leaf ⟨227, 239, 269, 275, 150896521779⟩)) (.splitStart 246 (.splitEnd 265 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.leaf ⟨240, 241, 265, 268, 146601485092⟩)) (.splitStart 248 (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16)) (.splitStart 250 (.residual 248 16) (.leaf ⟨250, 250, 266, 266, 73317556754⟩))))) (.splitStart 242 (.leaf ⟨228, 240, 276, 294, 215874806315⟩) (.leaf ⟨242, 254, 282, 293, 215337804338⟩)))) (.leaf ⟨202, 255, 295, 333, 215338005323⟩)) (.leaf ⟨202, 255, 334, 425, 288655915963⟩)))

theorem join_11_15_s : Certified 11 15 false :=
  ⟨data_11_15_s, by decide +kernel⟩

private def data_11_16_s : Tree :=
(.splitStart 205 (.leaf ⟨83, 204, 257, 379, 293218829387⟩) (.splitEnd 336 (.splitEnd 297 (.splitStart 228 (.leaf ⟨205, 227, 257, 291, 151166133058⟩) (.splitEnd 276 (.splitStart 246 (.splitStart 243 (.splitEnd 270 (.leaf ⟨228, 228, 258, 258, 146334200099⟩) (.leaf ⟨229, 236, 270, 273, 146635104946⟩)) (.splitEnd 271 (.leaf ⟨243, 244, 260, 261, 73586057490⟩) (.leaf ⟨244, 245, 271, 274, 81908601115⟩))) (.splitStart 252 (.splitStart 248 (.splitStart 247 (.leaf ⟨246, 246, 262, 262, 142038082065⟩) (.residual 247 16)) (.splitStart 249 (.residual 248 16) (.leaf ⟨249, 249, 265, 265, 77864247570⟩))) (.splitStart 254 (.splitStart 253 (.leaf ⟨252, 252, 266, 266, 73317552417⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩)) (.leaf ⟨254, 255, 268, 269, 77595808017⟩)))) (.leaf ⟨228, 248, 276, 296, 73872388643⟩))) (.leaf ⟨205, 255, 297, 335, 293169412915⟩)) (.leaf ⟨205, 255, 336, 425, 224233503675⟩)))

theorem join_11_16_s : Certified 11 16 false :=
  ⟨data_11_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (11 : Fin 17) ≠ b) : Certified 11 b false := by
  have hv : b.val ≠ 11 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_11_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_11_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_11_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_11_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_11_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_11_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_11_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_11_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_11_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_11_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_11_10_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_11_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_11_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_11_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_11_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_11_16_s

theorem interior : Certified 11 (nextLetter 11) true := join_11_12_i
end Tangrams.Certificate.Row11
