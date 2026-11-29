import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row4
open Tangrams.Boxes

private def data_4_0_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 378, 224449021371⟩) (.splitEnd 334 (.splitEnd 292 (.splitStart 230 (.leaf ⟨204, 229, 259, 291, 284057289779⟩) (.splitEnd 277 (.splitStart 244 (.splitEnd 266 (.splitStart 242 (.leaf ⟨236, 237, 262, 263, 116250452754⟩) (.leaf ⟨242, 243, 258, 259, 77880955154⟩)) (.splitStart 241 (.leaf ⟨232, 240, 266, 276, 288872337955⟩) (.leaf ⟨241, 242, 267, 274, 215589462307⟩))) (.splitStart 248 (.splitEnd 268 (.leaf ⟨244, 245, 260, 261, 73587036433⟩) (.leaf ⟨246, 247, 268, 269, 142306578977⟩)) (.splitEnd 264 (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩)) (.splitEnd 271 (.leaf ⟨250, 250, 264, 264, 73569210898⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 247 (.leaf ⟨230, 240, 277, 291, 215338926635⟩) (.splitEnd 286 (.splitEnd 284 (.leaf ⟨250, 251, 277, 278, 146903540241⟩) (.leaf ⟨252, 253, 284, 285, 150897635874⟩)) (.leaf ⟨247, 254, 286, 289, 215322071730⟩))))) (.leaf ⟨204, 255, 292, 333, 150931256116⟩)) (.leaf ⟨204, 255, 334, 425, 769375583163⟩)))

theorem join_4_0_s : Certified 4 0 false :=
  ⟨data_4_0_s, by decide +kernel⟩

private def data_4_1_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 377, 224751072443⟩) (.splitEnd 330 (.splitEnd 293 (.splitStart 232 (.splitEnd 274 (.splitStart 218 (.leaf ⟨204, 217, 259, 273, 292899013691⟩) (.leaf ⟨218, 231, 260, 273, 220152869188⟩)) (.leaf ⟨204, 229, 274, 292, 284577477179⟩)) (.splitEnd 274 (.splitStart 244 (.splitEnd 265 (.splitStart 242 (.leaf ⟨236, 237, 262, 263, 116250452754⟩) (.leaf ⟨242, 243, 258, 259, 77880955154⟩)) (.leaf ⟨232, 240, 265, 272, 82448552227⟩)) (.splitStart 250 (.splitStart 248 (.leaf ⟨244, 245, 260, 261, 73587036433⟩) (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩))) (.splitStart 252 (.leaf ⟨250, 251, 264, 265, 73569210897⟩) (.splitStart 253 (.leaf ⟨252, 252, 266, 266, 73317552417⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩))))) (.splitStart 246 (.leaf ⟨233, 243, 280, 292, 155225076002⟩) (.splitEnd 281 (.splitStart 254 (.leaf ⟨247, 248, 279, 280, 142316015909⟩) (.leaf ⟨254, 255, 274, 275, 81891758353⟩)) (.leaf ⟨246, 253, 281, 291, 78404264722⟩))))) (.leaf ⟨204, 255, 293, 329, 157609509412⟩)) (.leaf ⟨204, 255, 330, 431, 292917328827⟩)))

theorem join_4_1_s : Certified 4 1 false :=
  ⟨data_4_1_s, by decide +kernel⟩

private def data_4_2_s : Tree :=
(.splitEnd 308 (.splitStart 178 (.leaf ⟨81, 177, 257, 307, 215901518779⟩) (.splitStart 215 (.leaf ⟨178, 214, 257, 307, 147409093435⟩) (.splitEnd 282 (.splitStart 237 (.leaf ⟨215, 236, 260, 279, 284307825187⟩) (.splitEnd 265 (.splitStart 245 (.splitStart 243 (.splitStart 242 (.leaf ⟨237, 237, 263, 263, 80280101650⟩) (.leaf ⟨242, 242, 258, 258, 146583654689⟩)) (.leaf ⟨243, 244, 259, 260, 73587036434⟩)) (.splitStart 249 (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩)) (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)))) (.splitStart 246 (.leaf ⟨238, 241, 268, 271, 150637449506⟩) (.splitEnd 275 (.splitEnd 274 (.leaf ⟨251, 251, 265, 265, 73569210897⟩) (.leaf ⟨246, 246, 274, 274, 142307168801⟩)) (.leaf ⟨247, 254, 275, 276, 146333180450⟩))))) (.splitStart 237 (.leaf ⟨215, 236, 284, 307, 147155264443⟩) (.leaf ⟨237, 255, 282, 307, 146886767154⟩))))) (.leaf ⟨131, 255, 308, 434, 219919303611⟩))

theorem join_4_2_s : Certified 4 2 false :=
  ⟨data_4_2_s, by decide +kernel⟩

private def data_4_3_s : Tree :=
(.splitEnd 308 (.splitStart 182 (.leaf ⟨81, 181, 257, 306, 224483064763⟩) (.splitStart 218 (.leaf ⟨182, 217, 257, 307, 147407977267⟩) (.splitEnd 283 (.splitStart 239 (.splitEnd 271 (.splitStart 231 (.leaf ⟨218, 230, 260, 270, 146618389554⟩) (.leaf ⟨231, 237, 262, 267, 146583659282⟩)) (.leaf ⟨218, 235, 271, 282, 215322665748⟩)) (.splitEnd 269 (.splitStart 245 (.splitEnd 260 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.splitStart 244 (.leaf ⟨239, 239, 265, 265, 142557192625⟩) (.leaf ⟨244, 244, 260, 260, 73587036434⟩))) (.splitStart 249 (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩)) (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)))) (.splitStart 246 (.leaf ⟨240, 244, 274, 280, 142306517557⟩) (.splitStart 252 (.leaf ⟨246, 251, 271, 276, 146333045027⟩) (.splitStart 255 (.leaf ⟨252, 252, 270, 270, 142305464594⟩) (.leaf ⟨255, 255, 269, 269, 77612519697⟩)))))) (.splitStart 237 (.leaf ⟨219, 236, 284, 306, 155209311163⟩) (.leaf ⟨237, 255, 283, 307, 146636087842⟩))))) (.leaf ⟨130, 255, 308, 435, 310366254427⟩))

theorem join_4_3_s : Certified 4 3 false :=
  ⟨data_4_3_s, by decide +kernel⟩

private def data_4_5_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 375, 222049871035⟩) (.splitEnd 335 (.splitEnd 298 (.splitStart 230 (.splitEnd 275 (.leaf ⟨202, 228, 259, 274, 284090975010⟩) (.leaf ⟨202, 229, 275, 297, 288620753595⟩)) (.splitEnd 276 (.splitStart 243 (.splitEnd 266 (.splitStart 237 (.leaf ⟨233, 236, 262, 265, 146852094739⟩) (.splitStart 242 (.leaf ⟨237, 237, 263, 263, 80280101650⟩) (.leaf ⟨242, 242, 258, 258, 146583654689⟩))) (.leaf ⟨234, 241, 266, 272, 82445537826⟩)) (.splitEnd 263 (.splitStart 245 (.leaf ⟨243, 244, 259, 260, 73587036434⟩) (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩))) (.splitEnd 265 (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)) (.splitEnd 275 (.leaf ⟨251, 251, 265, 265, 73569210897⟩) (.leaf ⟨255, 255, 275, 275, 77595808033⟩))))) (.splitStart 241 (.leaf ⟨230, 240, 278, 292, 215590519339⟩) (.splitEnd 282 (.leaf ⟨243, 254, 276, 281, 146869985570⟩) (.leaf ⟨241, 251, 282, 295, 146887352610⟩))))) (.leaf ⟨202, 255, 298, 334, 151468257851⟩)) (.leaf ⟨202, 255, 335, 431, 219928050619⟩)))

theorem join_4_5_s : Certified 4 5 false :=
  ⟨data_4_5_s, by decide +kernel⟩

private def data_4_5_i : Tree :=
(.splitStart 80 (.splitEnd 139 (.splitEnd 96 (.splitStart 25 (.splitEnd 62 (.splitEnd 45 (.splitStart 11 (.splitEnd 37 (.splitEnd 30 (.residual 1 28) (.splitEnd 34 (.residual 2 28) (.leaf ⟨4, 4, 34, 34, 142558507873⟩))) (.leaf ⟨6, 9, 37, 44, 146349044530⟩)) (.splitStart 17 (.splitEnd 36 (.residual 11 24) (.splitEnd 41 (.residual 12 24) (.leaf ⟨13, 13, 41, 41, 82160202011⟩))) (.splitStart 18 (.leaf ⟨17, 17, 39, 39, 142290784803⟩) (.splitStart 24 (.leaf ⟨18, 18, 38, 38, 142290784802⟩) (.leaf ⟨24, 24, 42, 42, 142289801489⟩))))) (.splitStart 15 (.leaf ⟨0, 10, 45, 61, 211042837579⟩) (.leaf ⟨15, 23, 47, 60, 150629130818⟩))) (.leaf ⟨0, 24, 62, 95, 220438139451⟩)) (.splitEnd 79 (.splitStart 38 (.splitEnd 61 (.splitEnd 55 (.splitEnd 51 (.leaf ⟨25, 25, 43, 43, 77612589329⟩) (.leaf ⟨30, 31, 51, 52, 77629362962⟩)) (.leaf ⟨26, 28, 55, 58, 184986771746⟩)) (.leaf ⟨25, 37, 61, 73, 146886766881⟩)) (.splitStart 46 (.splitEnd 69 (.splitEnd 66 (.leaf ⟨38, 38, 60, 60, 77647196690⟩) (.leaf ⟨40, 41, 66, 67, 142291898674⟩)) (.leaf ⟨38, 44, 69, 77, 150896517938⟩)) (.splitStart 51 (.splitEnd 65 (.leaf ⟨46, 46, 64, 64, 77612589585⟩) (.splitEnd 76 (.leaf ⟨47, 47, 65, 65, 142289736481⟩) (.leaf ⟨48, 48, 76, 76, 73587106075⟩))) (.splitStart 59 (.leaf ⟨51, 54, 73, 78, 77882069538⟩) (.leaf ⟨59, 60, 74, 75, 73569276193⟩))))) (.splitStart 50 (.leaf ⟨25, 43, 79, 95, 146870051371⟩) (.splitStart 57 (.leaf ⟨50, 56, 80, 93, 146869985570⟩) (.splitStart 67 (.splitStart 58 (.leaf ⟨57, 57, 89, 89, 146602601235⟩) (.leaf ⟨58, 63, 83, 84, 150878626338⟩)) (.splitEnd 91 (.leaf ⟨68, 69, 86, 87, 142288691745⟩) (.leaf ⟨67, 73, 91, 95, 146601480481⟩))))))) (.splitStart 40 (.leaf ⟨0, 38, 96, 138, 215859084219⟩) (.splitEnd 117 (.splitStart 60 (.leaf ⟨40, 58, 96, 116, 215337935419⟩) (.splitStart 70 (.leaf ⟨60, 66, 96, 112, 142575608354⟩) (.splitEnd 106 (.leaf ⟨70, 72, 98, 100, 77897740578⟩) (.leaf ⟨73, 79, 106, 113, 215051543314⟩)))) (.leaf ⟨40, 79, 117, 138, 284342624555⟩)))) (.leaf ⟨0, 79, 139, 249, 288621804475⟩)) (.splitStart 129 (.splitEnd 189 (.splitEnd 151 (.splitEnd 132 (.splitStart 92 (.splitEnd 117 (.splitEnd 109 (.splitStart 85 (.leaf ⟨84, 84, 108, 108, 142306578723⟩) (.splitStart 90 (.leaf ⟨85, 85, 107, 107, 77596856610⟩) (.leaf ⟨90, 90, 102, 102, 73300775185⟩))) (.splitStart 83 (.leaf ⟨80, 80, 116, 116, 146618327595⟩) (.splitStart 91 (.leaf ⟨83, 83, 109, 109, 279745532196⟩) (.leaf ⟨91, 91, 113, 113, 146601550353⟩)))) (.leaf ⟨81, 90, 117, 129, 146618327585⟩)) (.splitStart 102 (.splitEnd 123 (.splitStart 93 (.leaf ⟨92, 92, 114, 114, 146601550369⟩) (.splitStart 100 (.leaf ⟨93, 93, 115, 115, 77882073634⟩) (.leaf ⟨100, 100, 122, 122, 77881025042⟩))) (.splitEnd 130 (.leaf ⟨101, 101, 123, 123, 142306517538⟩) (.leaf ⟨98, 99, 130, 131, 78150505035⟩))) (.splitEnd 125 (.splitStart 104 (.residual 102 16) (.splitStart 105 (.leaf ⟨104, 104, 120, 120, 142288752930⟩) (.leaf ⟨105, 105, 121, 121, 142288752914⟩))) (.splitStart 109 (.leaf ⟨107, 108, 125, 126, 142037029905⟩) (.splitStart 110 (.leaf ⟨109, 109, 127, 127, 215035744577⟩) (.leaf ⟨110, 110, 128, 128, 82159210772⟩)))))) (.splitStart 99 (.leaf ⟨80, 98, 132, 148, 219617174594⟩) (.splitStart 114 (.splitEnd 142 (.leaf ⟨103, 111, 135, 141, 150630175283⟩) (.leaf ⟨99, 102, 142, 150, 353029530187⟩)) (.splitEnd 140 (.leaf ⟨114, 116, 132, 134, 142038143265⟩) (.splitEnd 143 (.splitStart 120 (.leaf ⟨118, 118, 142, 142, 146886767138⟩) (.residual 120 20)) (.splitEnd 150 (.leaf ⟨117, 117, 143, 143, 151165018642⟩) (.leaf ⟨122, 122, 150, 150, 77631529522⟩))))))) (.splitStart 105 (.leaf ⟨80, 101, 152, 188, 219904488635⟩) (.splitEnd 163 (.splitStart 115 (.leaf ⟨105, 114, 151, 160, 146636190243⟩) (.splitStart 121 (.leaf ⟨115, 119, 155, 162, 223911097010⟩) (.splitEnd 154 (.splitStart 125 (.leaf ⟨121, 121, 151, 151, 142341251635⟩) (.leaf ⟨125, 125, 153, 153, 77613765682⟩)) (.splitEnd 159 (.leaf ⟨126, 126, 154, 154, 73587233841⟩) (.leaf ⟨123, 123, 159, 159, 142608573499⟩))))) (.leaf ⟨105, 128, 163, 185, 284342494022⟩)))) (.leaf ⟨80, 128, 189, 256, 293186286523⟩)) (.splitEnd 222 (.splitEnd 198 (.splitStart 144 (.splitEnd 174 (.splitEnd 163 (.splitEnd 160 (.splitStart 130 (.residual 129 18) (.splitStart 131 (.residual 130 18) (.leaf ⟨131, 131, 149, 149, 77612527891⟩))) (.leaf ⟨132, 134, 160, 162, 82713915921⟩)) (.splitStart 137 (.leaf ⟨129, 136, 163, 171, 219634868771⟩) (.splitEnd 166 (.leaf ⟨137, 137, 165, 165, 73570325307⟩) (.splitEnd 173 (.leaf ⟨138, 138, 166, 166, 73570325291⟩) (.leaf ⟨143, 143, 173, 173, 86454117419⟩))))) (.leaf ⟨129, 142, 174, 197, 82514687011⟩)) (.splitStart 158 (.splitEnd 183 (.splitEnd 172 (.splitStart 151 (.leaf ⟨147, 147, 171, 171, 73336492308⟩) (.leaf ⟨151, 152, 167, 168, 73317552657⟩)) (.splitStart 146 (.leaf ⟨144, 144, 172, 172, 78150439714⟩) (.splitStart 156 (.leaf ⟨146, 146, 176, 176, 142071697979⟩) (.leaf ⟨156, 156, 180, 180, 142055907620⟩)))) (.leaf ⟨144, 157, 183, 196, 146600445219⟩)) (.splitStart 164 (.splitEnd 184 (.splitEnd 175 (.leaf ⟨162, 162, 174, 174, 73300775185⟩) (.splitEnd 181 (.leaf ⟨161, 161, 175, 175, 73300775185⟩) (.leaf ⟨163, 163, 181, 181, 77595742739⟩))) (.leaf ⟨158, 163, 184, 197, 73603813940⟩)) (.splitEnd 187 (.splitEnd 178 (.leaf ⟨165, 165, 177, 177, 73300775185⟩) (.splitEnd 182 (.leaf ⟨166, 166, 178, 178, 73300775185⟩) (.leaf ⟨164, 164, 182, 182, 77595742738⟩))) (.splitStart 172 (.leaf ⟨169, 171, 187, 189, 73318605073⟩) (.splitStart 181 (.leaf ⟨172, 172, 188, 188, 210740843025⟩) (.leaf ⟨181, 181, 197, 197, 146331996689⟩))))))) (.splitStart 163 (.leaf ⟨130, 162, 198, 221, 146905768261⟩) (.splitStart 183 (.splitEnd 210 (.splitStart 178 (.leaf ⟨166, 169, 200, 209, 215304249643⟩) (.leaf ⟨178, 180, 198, 201, 77865230866⟩)) (.leaf ⟨163, 181, 210, 221, 146619375925⟩)) (.splitEnd 213 (.splitEnd 204 (.splitEnd 202 (.leaf ⟨183, 183, 199, 199, 73586053394⟩) (.leaf ⟨185, 186, 202, 203, 77613568529⟩)) (.splitStart 189 (.splitEnd 210 (.leaf ⟨184, 184, 204, 204, 142305468690⟩) (.leaf ⟨188, 188, 210, 210, 142305468946⟩)) (.leaf ⟨189, 190, 208, 209, 77613572385⟩))) (.splitStart 196 (.leaf ⟨183, 195, 213, 217, 210756571682⟩) (.leaf ⟨196, 199, 215, 219, 73570259474⟩)))))) (.splitStart 182 (.leaf ⟨130, 180, 222, 256, 219936928571⟩) (.splitStart 206 (.splitEnd 239 (.splitStart 195 (.leaf ⟨182, 194, 222, 237, 215355630115⟩) (.splitEnd 235 (.leaf ⟨200, 205, 224, 228, 219330712083⟩) (.leaf ⟨195, 199, 235, 238, 142575087915⟩))) (.leaf ⟨183, 204, 239, 253, 219885580563⟩)) (.splitStart 216 (.splitEnd 246 (.splitEnd 235 (.splitStart 207 (.leaf ⟨206, 206, 226, 226, 81891758610⟩) (.splitStart 212 (.leaf ⟨207, 207, 225, 225, 146316268049⟩) (.leaf ⟨212, 212, 230, 230, 81890779425⟩))) (.splitEnd 237 (.leaf ⟨213, 214, 235, 236, 146317320738⟩) (.splitStart 215 (.leaf ⟨209, 209, 243, 243, 219615925051⟩) (.leaf ⟨215, 215, 237, 237, 146583786034⟩)))) (.leaf ⟨206, 215, 246, 255, 219615998770⟩)) (.splitEnd 248 (.splitEnd 238 (.splitStart 221 (.leaf ⟨220, 220, 232, 232, 73300775185⟩) (.leaf ⟨221, 222, 233, 234, 73300775185⟩)) (.splitStart 218 (.splitEnd 245 (.leaf ⟨216, 216, 238, 238, 142288818707⟩) (.leaf ⟨217, 217, 245, 245, 82192769843⟩)) (.leaf ⟨218, 225, 244, 247, 142054986258⟩))) (.splitStart 230 (.leaf ⟨221, 229, 250, 254, 73602900753⟩) (.splitStart 236 (.leaf ⟨230, 233, 251, 252, 73302876689⟩) (.leaf ⟨236, 237, 248, 249, 73300775185⟩))))))))))

theorem join_4_5_i : Certified 4 5 true :=
  ⟨data_4_5_i, by decide +kernel⟩

private def data_4_6_s : Tree :=
(.splitEnd 307 (.splitStart 183 (.leaf ⟨81, 182, 257, 306, 155479423931⟩) (.splitStart 220 (.leaf ⟨183, 219, 257, 302, 147409089320⟩) (.splitEnd 282 (.splitStart 238 (.leaf ⟨220, 237, 262, 281, 223927669299⟩) (.splitEnd 266 (.splitStart 245 (.splitEnd 260 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.splitStart 244 (.leaf ⟨239, 239, 265, 265, 142557192625⟩) (.leaf ⟨244, 244, 260, 260, 73587036434⟩))) (.splitStart 249 (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩)) (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)))) (.splitStart 249 (.leaf ⟨238, 242, 266, 276, 215321022739⟩) (.splitEnd 271 (.leaf ⟨251, 252, 269, 270, 73587040545⟩) (.splitEnd 279 (.residual 255 16) (.leaf ⟨249, 249, 279, 279, 81908675099⟩)))))) (.splitStart 239 (.leaf ⟨221, 238, 282, 305, 150930145851⟩) (.splitEnd 292 (.leaf ⟨243, 255, 282, 291, 223928853026⟩) (.leaf ⟨239, 251, 292, 303, 215623082795⟩)))))) (.leaf ⟨136, 255, 307, 433, 297497150523⟩))

theorem join_4_6_s : Certified 4 6 false :=
  ⟨data_4_6_s, by decide +kernel⟩

private def data_4_7_s : Tree :=
(.splitEnd 308 (.splitStart 179 (.leaf ⟨81, 178, 257, 307, 215884741563⟩) (.splitStart 218 (.leaf ⟨179, 217, 257, 306, 147409543987⟩) (.splitEnd 280 (.splitStart 237 (.leaf ⟨218, 236, 260, 278, 284040438307⟩) (.splitEnd 265 (.splitStart 245 (.splitStart 243 (.splitStart 242 (.leaf ⟨237, 237, 263, 263, 80280101650⟩) (.leaf ⟨242, 242, 258, 258, 146583654689⟩)) (.leaf ⟨243, 244, 259, 260, 73587036434⟩)) (.splitStart 249 (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩)) (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)))) (.splitStart 244 (.leaf ⟨239, 243, 265, 279, 81908605458⟩) (.splitStart 252 (.leaf ⟨244, 251, 275, 278, 77897863713⟩) (.leaf ⟨252, 255, 271, 272, 77612520209⟩))))) (.splitStart 239 (.leaf ⟨218, 238, 284, 299, 150913295291⟩) (.splitEnd 294 (.leaf ⟨242, 254, 280, 293, 215321031458⟩) (.leaf ⟨239, 251, 294, 305, 223912018747⟩)))))) (.leaf ⟨137, 255, 308, 432, 232804529227⟩))

theorem join_4_7_s : Certified 4 7 false :=
  ⟨data_4_7_s, by decide +kernel⟩

private def data_4_8_s : Tree :=
(.splitStart 203 (.leaf ⟨81, 202, 257, 380, 224214078907⟩) (.splitEnd 334 (.splitEnd 293 (.splitStart 228 (.leaf ⟨204, 227, 259, 292, 150879879986⟩) (.splitEnd 272 (.splitStart 242 (.leaf ⟨228, 241, 262, 271, 155192463650⟩) (.splitStart 248 (.splitStart 244 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.leaf ⟨244, 245, 260, 261, 73587036433⟩)) (.splitStart 250 (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩)) (.leaf ⟨250, 251, 264, 265, 73569210897⟩)))) (.splitStart 246 (.leaf ⟨228, 245, 283, 292, 215338857019⟩) (.splitEnd 283 (.splitStart 254 (.leaf ⟨246, 247, 272, 277, 77612585265⟩) (.leaf ⟨254, 255, 275, 278, 146585755937⟩)) (.leaf ⟨248, 253, 283, 288, 146879357234⟩))))) (.leaf ⟨203, 255, 293, 333, 284326839108⟩)) (.leaf ⟨203, 255, 334, 429, 498826197947⟩)))

theorem join_4_8_s : Certified 4 8 false :=
  ⟨data_4_8_s, by decide +kernel⟩

private def data_4_9_s : Tree :=
(.splitStart 203 (.leaf ⟨81, 202, 257, 371, 254547350347⟩) (.splitEnd 337 (.splitEnd 297 (.splitStart 230 (.splitEnd 279 (.splitStart 216 (.leaf ⟨203, 215, 259, 276, 223644759083⟩) (.leaf ⟨216, 229, 260, 272, 283755353139⟩)) (.leaf ⟨203, 227, 279, 295, 220421371067⟩)) (.splitEnd 272 (.splitStart 244 (.splitStart 237 (.leaf ⟨230, 236, 262, 270, 284827919123⟩) (.splitEnd 263 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.leaf ⟨237, 239, 263, 269, 142355796529⟩))) (.splitStart 250 (.splitStart 248 (.leaf ⟨244, 245, 260, 261, 73587036433⟩) (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩))) (.splitStart 252 (.leaf ⟨250, 251, 264, 265, 73569210897⟩) (.splitStart 253 (.leaf ⟨252, 252, 266, 266, 73317552417⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩))))) (.splitStart 240 (.leaf ⟨230, 239, 272, 292, 352793797154⟩) (.splitEnd 283 (.splitEnd 278 (.leaf ⟨241, 246, 273, 274, 144704611361⟩) (.splitStart 247 (.leaf ⟨240, 240, 278, 278, 155207143979⟩) (.leaf ⟨247, 247, 281, 281, 421529792806⟩))) (.splitStart 251 (.leaf ⟨242, 243, 294, 295, 77882080187⟩) (.splitEnd 284 (.leaf ⟨255, 255, 283, 283, 163497455921⟩) (.leaf ⟨251, 252, 284, 289, 163801342754⟩))))))) (.leaf ⟨203, 255, 297, 336, 215609456180⟩)) (.leaf ⟨203, 255, 337, 425, 363768560571⟩)))

theorem join_4_9_s : Certified 4 9 false :=
  ⟨data_4_9_s, by decide +kernel⟩

private def data_4_10_s : Tree :=
(.splitStart 201 (.leaf ⟨81, 200, 257, 371, 224198473659⟩) (.splitEnd 329 (.splitEnd 293 (.splitStart 231 (.splitEnd 273 (.leaf ⟨201, 228, 259, 272, 284090975010⟩) (.leaf ⟨202, 229, 273, 290, 146903552571⟩)) (.splitEnd 271 (.splitStart 243 (.splitEnd 266 (.splitStart 237 (.leaf ⟨233, 236, 262, 265, 146852094739⟩) (.splitStart 242 (.leaf ⟨237, 237, 263, 263, 80280101650⟩) (.leaf ⟨242, 242, 258, 258, 146583654689⟩))) (.leaf ⟨232, 241, 266, 269, 219616973090⟩)) (.splitEnd 263 (.splitStart 245 (.leaf ⟨243, 244, 259, 260, 73587036434⟩) (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩))) (.splitEnd 265 (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)) (.splitStart 251 (.leaf ⟨246, 246, 270, 270, 77865292561⟩) (.leaf ⟨251, 251, 265, 265, 73569210897⟩))))) (.splitStart 242 (.leaf ⟨231, 240, 274, 286, 146601556771⟩) (.splitEnd 287 (.leaf ⟨244, 248, 271, 286, 77882069555⟩) (.leaf ⟨242, 255, 287, 292, 142576132651⟩))))) (.leaf ⟨201, 255, 293, 328, 159487574612⟩)) (.leaf ⟨202, 255, 329, 426, 499110886331⟩)))

theorem join_4_10_s : Certified 4 10 false :=
  ⟨data_4_10_s, by decide +kernel⟩

private def data_4_11_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 374, 293201982395⟩) (.splitEnd 336 (.splitEnd 298 (.splitStart 232 (.splitEnd 277 (.splitStart 215 (.leaf ⟨203, 214, 259, 275, 215841157691⟩) (.leaf ⟨215, 231, 260, 274, 215840076100⟩)) (.leaf ⟨202, 225, 277, 295, 220439192763⟩)) (.splitEnd 277 (.splitStart 244 (.splitEnd 265 (.splitStart 242 (.leaf ⟨236, 237, 262, 263, 116250452754⟩) (.leaf ⟨242, 243, 258, 259, 77880955154⟩)) (.leaf ⟨235, 241, 265, 275, 82461331746⟩)) (.splitEnd 264 (.splitStart 248 (.leaf ⟨244, 245, 260, 261, 73587036433⟩) (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩))) (.splitEnd 273 (.splitStart 250 (.leaf ⟨246, 246, 268, 268, 142289740065⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)) (.leaf ⟨252, 253, 273, 274, 215052653074⟩)))) (.splitStart 242 (.leaf ⟨232, 241, 280, 295, 211312329531⟩) (.splitEnd 288 (.splitStart 249 (.leaf ⟨242, 243, 286, 287, 146600571579⟩) (.leaf ⟨249, 255, 277, 283, 73854493474⟩)) (.leaf ⟨244, 248, 288, 291, 146601546683⟩))))) (.leaf ⟨202, 255, 298, 335, 284613092171⟩)) (.leaf ⟨202, 255, 336, 429, 322731490235⟩)))

theorem join_4_11_s : Certified 4 11 false :=
  ⟨data_4_11_s, by decide +kernel⟩

private def data_4_12_s : Tree :=
(.splitStart 203 (.leaf ⟨81, 202, 257, 371, 293202146123⟩) (.splitEnd 334 (.splitEnd 291 (.splitStart 229 (.leaf ⟨203, 228, 259, 290, 147121783586⟩) (.splitEnd 271 (.splitStart 243 (.splitEnd 265 (.splitStart 237 (.leaf ⟨236, 236, 262, 262, 116250452755⟩) (.splitStart 242 (.leaf ⟨237, 237, 263, 263, 80280101650⟩) (.leaf ⟨242, 242, 258, 258, 146583654689⟩))) (.leaf ⟨232, 239, 265, 269, 215336686129⟩)) (.splitStart 248 (.leaf ⟨243, 245, 259, 261, 73587036433⟩) (.splitStart 250 (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩)) (.leaf ⟨250, 251, 264, 265, 73569210897⟩)))) (.splitStart 245 (.leaf ⟨229, 244, 271, 290, 146888860434⟩) (.splitEnd 283 (.splitEnd 277 (.leaf ⟨252, 253, 271, 272, 142288752930⟩) (.leaf ⟨254, 255, 277, 282, 150879736098⟩)) (.leaf ⟨245, 249, 283, 287, 151166001947⟩))))) (.leaf ⟨203, 255, 291, 333, 297479254820⟩)) (.leaf ⟨203, 255, 334, 431, 155764636603⟩)))

theorem join_4_12_s : Certified 4 12 false :=
  ⟨data_4_12_s, by decide +kernel⟩

private def data_4_13_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 376, 292951569339⟩) (.splitEnd 331 (.splitEnd 295 (.splitStart 228 (.leaf ⟨202, 227, 259, 293, 284090975026⟩) (.splitEnd 275 (.splitStart 244 (.splitStart 237 (.leaf ⟨228, 236, 262, 266, 146852094739⟩) (.splitEnd 263 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.leaf ⟨237, 241, 263, 273, 215321088290⟩))) (.splitEnd 264 (.splitStart 248 (.leaf ⟨244, 245, 260, 261, 73587036433⟩) (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩))) (.splitEnd 269 (.leaf ⟨250, 251, 264, 265, 73569210897⟩) (.splitStart 255 (.leaf ⟨246, 246, 274, 274, 78133731761⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩))))) (.splitStart 242 (.leaf ⟨228, 240, 278, 293, 288336593451⟩) (.splitEnd 286 (.splitStart 252 (.leaf ⟨242, 247, 275, 280, 211027108387⟩) (.splitEnd 284 (.leaf ⟨254, 254, 276, 276, 142289735985⟩) (.leaf ⟨252, 252, 284, 284, 215322073889⟩))) (.leaf ⟨243, 255, 286, 292, 215322080051⟩))))) (.leaf ⟨202, 254, 295, 330, 228493312596⟩)) (.leaf ⟨202, 255, 331, 428, 288640187323⟩)))

theorem join_4_13_s : Certified 4 13 false :=
  ⟨data_4_13_s, by decide +kernel⟩

private def data_4_14_s : Tree :=
(.splitEnd 309 (.splitStart 181 (.leaf ⟨81, 180, 257, 308, 361639951291⟩) (.splitStart 220 (.leaf ⟨181, 219, 257, 308, 430090429267⟩) (.splitEnd 284 (.splitStart 239 (.leaf ⟨220, 237, 262, 282, 151450096179⟩) (.splitEnd 265 (.splitStart 245 (.splitStart 243 (.leaf ⟨242, 242, 258, 258, 146583654689⟩) (.leaf ⟨243, 244, 259, 260, 73587036434⟩)) (.splitStart 249 (.splitStart 248 (.leaf ⟨245, 245, 261, 261, 73570259217⟩) (.leaf ⟨248, 248, 262, 262, 142020317713⟩)) (.splitStart 250 (.leaf ⟨249, 249, 263, 263, 77595746593⟩) (.leaf ⟨250, 250, 264, 264, 73569210898⟩)))) (.splitEnd 274 (.splitStart 241 (.leaf ⟨239, 240, 267, 272, 81917972771⟩) (.splitStart 251 (.leaf ⟨241, 241, 273, 273, 417437127346⟩) (.leaf ⟨251, 251, 265, 265, 73569210897⟩))) (.splitStart 254 (.leaf ⟨246, 247, 274, 275, 417436144945⟩) (.leaf ⟨254, 255, 282, 283, 146618323490⟩))))) (.leaf ⟨220, 254, 284, 308, 284042666548⟩)))) (.leaf ⟨137, 255, 309, 435, 164068865467⟩))

theorem join_4_14_s : Certified 4 14 false :=
  ⟨data_4_14_s, by decide +kernel⟩

private def data_4_15_s : Tree :=
(.splitStart 202 (.leaf ⟨81, 201, 257, 379, 292917818555⟩) (.splitEnd 335 (.splitEnd 294 (.splitStart 229 (.leaf ⟨202, 228, 259, 293, 284090975010⟩) (.splitEnd 277 (.splitStart 242 (.leaf ⟨232, 241, 262, 270, 223910891810⟩) (.splitEnd 262 (.splitStart 244 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.leaf ⟨244, 245, 260, 261, 73587036433⟩)) (.splitEnd 264 (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩)) (.splitEnd 276 (.leaf ⟨250, 250, 264, 264, 73569210898⟩) (.leaf ⟨242, 242, 276, 276, 146332131627⟩))))) (.splitStart 246 (.leaf ⟨229, 245, 277, 293, 146869985969⟩) (.leaf ⟨246, 254, 279, 290, 215354577458⟩)))) (.leaf ⟨202, 255, 294, 334, 146887815755⟩)) (.leaf ⟨202, 255, 335, 425, 220179708859⟩)))

theorem join_4_15_s : Certified 4 15 false :=
  ⟨data_4_15_s, by decide +kernel⟩

private def data_4_16_s : Tree :=
(.splitStart 204 (.leaf ⟨81, 203, 257, 375, 293203031227⟩) (.splitEnd 335 (.splitEnd 294 (.splitStart 233 (.splitEnd 273 (.splitStart 217 (.leaf ⟨204, 215, 259, 271, 760817590827⟩) (.leaf ⟨217, 230, 260, 272, 421194306610⟩)) (.leaf ⟨204, 228, 273, 293, 421516223051⟩)) (.splitEnd 272 (.splitStart 248 (.splitEnd 262 (.splitStart 244 (.leaf ⟨242, 243, 258, 259, 77880955154⟩) (.leaf ⟨244, 245, 260, 261, 73587036433⟩)) (.leaf ⟨233, 237, 262, 271, 220940280594⟩)) (.splitStart 252 (.splitStart 250 (.splitStart 249 (.leaf ⟨248, 248, 262, 262, 142020317713⟩) (.leaf ⟨249, 249, 263, 263, 77595746593⟩)) (.leaf ⟨250, 251, 264, 265, 73569210897⟩)) (.splitStart 254 (.splitStart 253 (.leaf ⟨252, 252, 266, 266, 73317552417⟩) (.leaf ⟨253, 253, 267, 267, 142021300498⟩)) (.leaf ⟨254, 255, 268, 269, 77595808017⟩)))) (.splitEnd 287 (.splitStart 243 (.leaf ⟨234, 242, 272, 284, 163799507219⟩) (.splitEnd 276 (.leaf ⟨243, 244, 274, 275, 421209989650⟩) (.splitEnd 286 (.leaf ⟨246, 246, 276, 276, 143381308961⟩) (.leaf ⟨250, 250, 286, 286, 151163843371⟩)))) (.leaf ⟨235, 249, 287, 293, 146619377451⟩)))) (.leaf ⟨204, 255, 294, 334, 146670762788⟩)) (.leaf ⟨204, 255, 335, 425, 224233503675⟩)))

theorem join_4_16_s : Certified 4 16 false :=
  ⟨data_4_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (4 : Fin 17) ≠ b) : Certified 4 b false := by
  have hv : b.val ≠ 4 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_4_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_4_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_4_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_4_3_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_4_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_4_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_4_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_4_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_4_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_4_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_4_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_4_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_4_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_4_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_4_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_4_16_s

theorem interior : Certified 4 (nextLetter 4) true := join_4_5_i
end Tangrams.Certificate.Row4
