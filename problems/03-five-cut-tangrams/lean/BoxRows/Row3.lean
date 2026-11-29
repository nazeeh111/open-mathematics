import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row3
open Tangrams.Boxes

private def data_3_0_s : Tree :=
(.splitStart 204 (.leaf ⟨87, 203, 257, 379, 293453706427⟩) (.splitEnd 336 (.splitEnd 293 (.splitStart 231 (.splitEnd 275 (.leaf ⟨204, 230, 258, 274, 150947902002⟩) (.leaf ⟨205, 228, 275, 292, 219886597435⟩)) (.splitEnd 277 (.splitStart 241 (.splitEnd 266 (.leaf ⟨234, 239, 257, 265, 73301889571⟩) (.leaf ⟨231, 240, 266, 276, 215052657970⟩)) (.splitEnd 267 (.splitStart 252 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)) (.splitStart 250 (.leaf ⟨241, 242, 267, 268, 760495612194⟩) (.splitStart 255 (.leaf ⟨250, 250, 276, 276, 253690515730⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 246 (.leaf ⟨232, 244, 277, 286, 357340160819⟩) (.splitEnd 284 (.leaf ⟨249, 253, 277, 283, 215339901457⟩) (.leaf ⟨246, 254, 284, 291, 146618397490⟩))))) (.leaf ⟨204, 255, 293, 335, 215609586499⟩)) (.leaf ⟨204, 255, 336, 425, 219938536379⟩)))

theorem join_3_0_s : Certified 3 0 false :=
  ⟨data_3_0_s, by decide +kernel⟩

private def data_3_1_s : Tree :=
(.splitEnd 310 (.splitStart 181 (.leaf ⟨87, 180, 257, 309, 219920710587⟩) (.splitStart 221 (.leaf ⟨181, 218, 258, 309, 219617305403⟩) (.splitEnd 283 (.splitStart 237 (.splitEnd 270 (.leaf ⟨221, 235, 259, 267, 219599147570⟩) (.leaf ⟨224, 236, 270, 282, 219599221547⟩)) (.splitEnd 270 (.splitStart 248 (.splitEnd 262 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨244, 246, 262, 268, 73318601249⟩)) (.splitEnd 266 (.leaf ⟨251, 252, 264, 265, 73300775185⟩) (.leaf ⟨248, 249, 266, 269, 77595812114⟩))) (.splitStart 252 (.splitStart 246 (.leaf ⟨239, 240, 272, 273, 150895469099⟩) (.leaf ⟨246, 250, 270, 280, 210756571922⟩)) (.leaf ⟨252, 255, 273, 282, 211276665361⟩)))) (.leaf ⟨221, 255, 283, 309, 352777871650⟩)))) (.leaf ⟨133, 255, 310, 430, 288915407707⟩))

theorem join_3_1_s : Certified 3 1 false :=
  ⟨data_3_1_s, by decide +kernel⟩

private def data_3_2_s : Tree :=
(.splitEnd 310 (.splitStart 178 (.leaf ⟨87, 177, 257, 309, 219911273403⟩) (.splitStart 217 (.leaf ⟨178, 216, 258, 309, 219903435579⟩) (.splitEnd 285 (.splitStart 237 (.splitEnd 267 (.splitStart 225 (.leaf ⟨217, 224, 259, 262, 219347559211⟩) (.leaf ⟨225, 236, 263, 266, 142306120241⟩)) (.leaf ⟨218, 232, 267, 284, 215590513443⟩)) (.splitEnd 272 (.splitStart 246 (.splitEnd 269 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨240, 241, 269, 270, 146584768795⟩)) (.splitStart 251 (.splitStart 250 (.leaf ⟨246, 246, 262, 262, 77595746577⟩) (.leaf ⟨250, 250, 266, 266, 73300775185⟩)) (.leaf ⟨251, 252, 264, 265, 73300775185⟩))) (.splitStart 243 (.leaf ⟨237, 242, 274, 281, 146868936987⟩) (.leaf ⟨243, 254, 272, 277, 77881020961⟩)))) (.leaf ⟨217, 255, 285, 309, 219901211156⟩)))) (.leaf ⟨138, 255, 310, 434, 224483754939⟩))

theorem join_3_2_s : Certified 3 2 false :=
  ⟨data_3_2_s, by decide +kernel⟩

private def data_3_4_s : Tree :=
(.splitEnd 309 (.splitStart 180 (.leaf ⟨87, 179, 257, 308, 220188097467⟩) (.splitStart 217 (.leaf ⟨180, 216, 258, 308, 219633890107⟩) (.splitEnd 283 (.splitStart 237 (.splitEnd 271 (.splitStart 225 (.leaf ⟨217, 224, 259, 262, 219347559211⟩) (.leaf ⟨225, 236, 263, 269, 142315950641⟩)) (.leaf ⟨218, 233, 271, 282, 142307631659⟩)) (.splitEnd 270 (.splitStart 249 (.splitStart 245 (.splitEnd 266 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨244, 244, 266, 266, 73569215250⟩)) (.leaf ⟨245, 246, 261, 262, 77595746577⟩)) (.splitEnd 268 (.splitStart 252 (.leaf ⟨249, 249, 267, 267, 142020321554⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.leaf ⟨250, 251, 268, 269, 142288688145⟩))) (.splitStart 247 (.leaf ⟨239, 243, 273, 276, 219866575137⟩) (.splitEnd 273 (.splitStart 254 (.leaf ⟨248, 248, 270, 270, 142020448530⟩) (.leaf ⟨254, 254, 272, 272, 146853138707⟩)) (.splitEnd 281 (.leaf ⟨253, 253, 273, 273, 146853138708⟩) (.leaf ⟨247, 247, 281, 281, 423877489427⟩)))))) (.splitStart 239 (.leaf ⟨217, 237, 283, 306, 164200854059⟩) (.splitEnd 297 (.splitStart 250 (.leaf ⟨239, 249, 287, 295, 150965265202⟩) (.splitEnd 295 (.splitEnd 292 (.leaf ⟨255, 255, 283, 283, 78973899282⟩) (.leaf ⟨250, 250, 292, 292, 146348852155⟩)) (.leaf ⟨252, 253, 295, 296, 146585756859⟩))) (.leaf ⟨241, 254, 297, 307, 142574962107⟩)))))) (.leaf ⟨137, 255, 309, 426, 297211872443⟩))

theorem join_3_4_s : Certified 3 4 false :=
  ⟨data_3_4_s, by decide +kernel⟩

private def data_3_4_i : Tree :=
(.splitStart 81 (.splitEnd 136 (.splitEnd 94 (.splitStart 22 (.splitEnd 61 (.splitEnd 40 (.splitEnd 34 (.splitEnd 27 (.splitEnd 22 (.leaf ⟨1, 1, 17, 17, 142037094673⟩) (.leaf ⟨2, 4, 22, 24, 142289805601⟩)) (.splitEnd 28 (.leaf ⟨7, 7, 27, 27, 210739798321⟩) (.splitStart 8 (.leaf ⟨3, 3, 33, 33, 77613703723⟩) (.leaf ⟨8, 8, 28, 28, 150610190867⟩)))) (.splitStart 12 (.leaf ⟨0, 11, 35, 39, 77597975090⟩) (.leaf ⟨12, 17, 34, 38, 73317626401⟩))) (.splitStart 9 (.leaf ⟨2, 8, 42, 57, 150896489251⟩) (.splitEnd 51 (.leaf ⟨10, 16, 40, 50, 146333311521⟩) (.leaf ⟨9, 21, 51, 58, 361350963794⟩)))) (.leaf ⟨0, 21, 61, 93, 352810906194⟩)) (.splitStart 39 (.splitEnd 70 (.splitEnd 57 (.splitEnd 49 (.leaf ⟨26, 28, 42, 45, 142037029393⟩) (.splitStart 23 (.leaf ⟨22, 22, 56, 56, 77666067227⟩) (.splitStart 29 (.leaf ⟨23, 23, 49, 49, 73837711636⟩) (.leaf ⟨29, 29, 53, 53, 220152926497⟩)))) (.splitEnd 61 (.leaf ⟨31, 33, 57, 60, 142324539953⟩) (.leaf ⟨29, 37, 61, 69, 146584843298⟩))) (.splitEnd 80 (.leaf ⟨22, 38, 70, 79, 219632768338⟩) (.leaf ⟨30, 38, 80, 90, 151182975531⟩))) (.splitStart 56 (.splitEnd 75 (.splitStart 51 (.splitStart 41 (.leaf ⟨40, 40, 66, 66, 77613633819⟩) (.splitStart 50 (.leaf ⟨41, 41, 71, 71, 142289805595⟩) (.leaf ⟨50, 50, 64, 64, 73569276177⟩))) (.splitEnd 68 (.leaf ⟨51, 51, 65, 65, 73317556497⟩) (.leaf ⟨52, 53, 68, 69, 77612585249⟩))) (.splitEnd 83 (.splitStart 49 (.leaf ⟨46, 46, 82, 82, 215588479291⟩) (.leaf ⟨49, 55, 75, 77, 150896513554⟩)) (.leaf ⟨39, 50, 83, 93, 86740546082⟩))) (.splitStart 63 (.splitEnd 80 (.splitEnd 78 (.leaf ⟨56, 56, 76, 76, 146601550097⟩) (.splitStart 58 (.leaf ⟨57, 57, 79, 79, 280012988945⟩) (.residual 58 20))) (.splitEnd 89 (.leaf ⟨59, 60, 80, 81, 74108244769⟩) (.leaf ⟨58, 61, 89, 92, 73572365106⟩))) (.splitStart 70 (.leaf ⟨63, 67, 86, 91, 142021312818⟩) (.splitEnd 90 (.leaf ⟨71, 72, 83, 84, 73300775185⟩) (.splitStart 78 (.leaf ⟨70, 70, 90, 90, 142021301010⟩) (.leaf ⟨78, 78, 92, 92, 77595808018⟩)))))))) (.splitStart 37 (.leaf ⟨0, 36, 94, 134, 155209382843⟩) (.splitStart 57 (.leaf ⟨37, 56, 96, 134, 284578492987⟩) (.splitEnd 113 (.splitStart 67 (.leaf ⟨59, 65, 103, 112, 146601484987⟩) (.splitEnd 108 (.leaf ⟨72, 74, 94, 100, 77630345762⟩) (.leaf ⟨67, 80, 108, 112, 146600502050⟩))) (.leaf ⟨57, 79, 113, 134, 150913295163⟩))))) (.leaf ⟨0, 80, 136, 253, 147433137083⟩)) (.splitStart 128 (.splitEnd 185 (.splitEnd 153 (.splitEnd 132 (.splitEnd 123 (.splitEnd 109 (.splitEnd 103 (.splitStart 85 (.leaf ⟨84, 84, 100, 100, 73569276178⟩) (.splitStart 88 (.leaf ⟨85, 85, 101, 101, 73317556753⟩) (.leaf ⟨88, 88, 102, 102, 73300840737⟩))) (.splitStart 87 (.leaf ⟨86, 86, 106, 106, 73301824033⟩) (.leaf ⟨87, 89, 103, 105, 77595746578⟩))) (.splitStart 94 (.splitStart 90 (.leaf ⟨81, 81, 111, 111, 211027104299⟩) (.leaf ⟨90, 91, 109, 110, 77897732641⟩)) (.splitEnd 120 (.splitStart 95 (.residual 94 20) (.residual 95 18)) (.leaf ⟨97, 98, 120, 121, 77882077489⟩)))) (.splitStart 93 (.leaf ⟨82, 87, 124, 129, 284041556763⟩) (.splitStart 101 (.leaf ⟨93, 100, 123, 131, 73588285746⟩) (.leaf ⟨101, 106, 127, 130, 150610256450⟩)))) (.splitStart 106 (.splitStart 94 (.leaf ⟨82, 93, 138, 147, 146620428987⟩) (.splitEnd 144 (.leaf ⟨96, 101, 132, 143, 288066053170⟩) (.leaf ⟨94, 105, 144, 152, 155192542011⟩))) (.splitStart 118 (.splitEnd 144 (.splitStart 107 (.leaf ⟨106, 106, 142, 142, 86473065259⟩) (.splitStart 116 (.leaf ⟨107, 107, 141, 141, 146602607387⟩) (.leaf ⟨116, 116, 134, 134, 146316333842⟩))) (.leaf ⟨108, 115, 144, 148, 146602607394⟩)) (.splitEnd 140 (.splitStart 123 (.splitStart 121 (.leaf ⟨118, 118, 136, 136, 150895399217⟩) (.leaf ⟨121, 121, 137, 137, 77596856594⟩)) (.leaf ⟨123, 124, 138, 139, 73569276177⟩)) (.splitEnd 149 (.splitStart 127 (.leaf ⟨122, 122, 140, 140, 73569280274⟩) (.leaf ⟨127, 127, 143, 143, 73300840737⟩)) (.leaf ⟨118, 119, 149, 150, 146333045307⟩)))))) (.splitStart 103 (.leaf ⟨81, 102, 153, 181, 288607053243⟩) (.splitEnd 169 (.splitStart 110 (.leaf ⟨103, 109, 161, 167, 142308682683⟩) (.leaf ⟨110, 127, 153, 160, 288335471153⟩)) (.leaf ⟨103, 127, 169, 184, 215321158699⟩)))) (.leaf ⟨81, 127, 185, 256, 289183835067⟩)) (.splitEnd 221 (.splitEnd 197 (.splitEnd 182 (.splitStart 142 (.splitEnd 154 (.splitEnd 151 (.splitStart 129 (.leaf ⟨128, 128, 142, 142, 73300779282⟩) (.splitStart 136 (.leaf ⟨129, 129, 147, 147, 77595742738⟩) (.leaf ⟨136, 136, 150, 150, 73301827857⟩))) (.leaf ⟨132, 137, 151, 153, 73300840977⟩)) (.splitEnd 164 (.splitEnd 162 (.leaf ⟨138, 138, 154, 154, 142020252193⟩) (.leaf ⟨130, 131, 162, 163, 146349826603⟩)) (.leaf ⟨128, 141, 164, 177, 150628081954⟩))) (.splitStart 148 (.splitEnd 174 (.splitEnd 164 (.leaf ⟨143, 143, 157, 157, 142020256017⟩) (.leaf ⟨142, 143, 164, 173, 81908535841⟩)) (.leaf ⟨144, 147, 174, 178, 211278701074⟩)) (.splitStart 157 (.splitStart 155 (.leaf ⟨148, 148, 166, 166, 81907491345⟩) (.splitStart 156 (.residual 155 16) (.leaf ⟨156, 156, 172, 172, 210773283090⟩))) (.splitStart 161 (.splitEnd 180 (.leaf ⟨157, 157, 173, 173, 146348773649⟩) (.leaf ⟨160, 160, 180, 180, 81909657873⟩)) (.splitStart 169 (.residual 161 18) (.leaf ⟨169, 169, 181, 181, 73300775185⟩)))))) (.splitStart 158 (.splitStart 148 (.leaf ⟨130, 144, 183, 194, 215339049531⟩) (.leaf ⟨148, 157, 183, 194, 219348611363⟩)) (.splitStart 170 (.splitEnd 188 (.splitStart 165 (.leaf ⟨162, 162, 184, 184, 77629370929⟩) (.leaf ⟨165, 166, 186, 187, 146585755938⟩)) (.splitStart 160 (.leaf ⟨158, 159, 188, 189, 77865357851⟩) (.leaf ⟨160, 169, 195, 196, 146601554723⟩))) (.splitEnd 192 (.splitEnd 190 (.leaf ⟨170, 170, 182, 182, 73300775185⟩) (.splitStart 173 (.leaf ⟨172, 172, 190, 190, 142038209041⟩) (.residual 173 18))) (.splitStart 180 (.splitStart 174 (.leaf ⟨171, 171, 193, 193, 146601611794⟩) (.residual 174 18)) (.leaf ⟨180, 181, 195, 196, 142037029393⟩)))))) (.splitStart 165 (.splitStart 144 (.leaf ⟨128, 143, 199, 220, 284327816123⟩) (.leaf ⟨144, 164, 197, 218, 284325721922⟩)) (.splitStart 179 (.splitEnd 211 (.splitStart 170 (.leaf ⟨165, 167, 203, 206, 155191484971⟩) (.splitEnd 200 (.leaf ⟨177, 178, 198, 199, 77597847842⟩) (.leaf ⟨170, 176, 200, 210, 146601550370⟩))) (.leaf ⟨171, 177, 211, 217, 146333114923⟩)) (.splitStart 191 (.splitEnd 206 (.splitStart 187 (.leaf ⟨179, 179, 197, 197, 73569214753⟩) (.leaf ⟨187, 188, 203, 204, 73317556498⟩)) (.splitStart 186 (.leaf ⟨182, 183, 209, 210, 73602896419⟩) (.splitEnd 212 (.leaf ⟨186, 186, 206, 206, 73569276194⟩) (.leaf ⟨190, 190, 212, 212, 142021300785⟩)))) (.splitStart 199 (.leaf ⟨191, 193, 211, 214, 146315284769⟩) (.splitEnd 219 (.leaf ⟨199, 200, 216, 217, 146583724305⟩) (.splitStart 202 (.leaf ⟨201, 201, 219, 219, 146600436241⟩) (.leaf ⟨202, 202, 220, 220, 146601480737⟩)))))))) (.splitStart 177 (.leaf ⟨128, 176, 221, 256, 422016394571⟩) (.splitStart 199 (.splitEnd 235 (.splitStart 185 (.leaf ⟨178, 184, 224, 234, 215337804603⟩) (.splitStart 189 (.leaf ⟨185, 187, 221, 223, 215321027131⟩) (.leaf ⟨189, 198, 225, 229, 151165018659⟩))) (.leaf ⟨177, 195, 235, 256, 224181494331⟩)) (.splitStart 214 (.splitEnd 243 (.splitEnd 233 (.splitEnd 222 (.leaf ⟨203, 203, 221, 221, 77882069282⟩) (.splitEnd 227 (.leaf ⟨206, 206, 222, 222, 73570263314⟩) (.leaf ⟨205, 205, 227, 227, 215052587570⟩))) (.leaf ⟨209, 213, 233, 241, 82428695074⟩)) (.leaf ⟨199, 211, 243, 253, 151148176306⟩)) (.splitStart 231 (.splitStart 218 (.leaf ⟨214, 217, 240, 245, 215070351890⟩) (.splitStart 223 (.leaf ⟨218, 219, 242, 243, 219616056081⟩) (.leaf ⟨223, 224, 246, 247, 142591726129⟩))) (.splitStart 235 (.leaf ⟨231, 234, 252, 255, 77595742738⟩) (.splitEnd 253 (.leaf ⟨235, 236, 250, 251, 142288687393⟩) (.leaf ⟨238, 239, 253, 256, 142289735953⟩))))))))))

theorem join_3_4_i : Certified 3 4 true :=
  ⟨data_3_4_i, by decide +kernel⟩

private def data_3_5_s : Tree :=
(.splitEnd 308 (.splitStart 180 (.leaf ⟨87, 179, 257, 307, 220188097467⟩) (.splitStart 215 (.leaf ⟨180, 214, 258, 307, 219651650619⟩) (.splitEnd 283 (.splitStart 234 (.splitEnd 273 (.leaf ⟨217, 228, 259, 268, 215589528354⟩) (.leaf ⟨219, 233, 273, 281, 146601554747⟩)) (.splitEnd 271 (.splitStart 245 (.splitEnd 265 (.leaf ⟨234, 237, 257, 264, 73586053426⟩) (.leaf ⟨235, 241, 265, 269, 146316337938⟩)) (.splitStart 251 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.leaf ⟨251, 252, 264, 265, 73300775185⟩))) (.splitStart 248 (.leaf ⟨239, 247, 271, 279, 150628082227⟩) (.splitStart 254 (.leaf ⟨248, 253, 271, 278, 146316333346⟩) (.leaf ⟨254, 255, 275, 276, 77595808033⟩))))) (.splitStart 236 (.leaf ⟨215, 235, 285, 307, 185257370299⟩) (.splitEnd 293 (.leaf ⟨236, 251, 283, 292, 219617108786⟩) (.leaf ⟨239, 254, 293, 307, 219637031602⟩)))))) (.leaf ⟨128, 255, 308, 429, 185828987707⟩))

theorem join_3_5_s : Certified 3 5 false :=
  ⟨data_3_5_s, by decide +kernel⟩

private def data_3_6_s : Tree :=
(.splitEnd 308 (.splitStart 179 (.leaf ⟨87, 178, 257, 307, 254262623163⟩) (.splitStart 215 (.leaf ⟨179, 214, 258, 305, 220188525371⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 266 (.splitStart 222 (.leaf ⟨215, 221, 259, 265, 219617047099⟩) (.leaf ⟨222, 234, 260, 264, 219599147571⟩)) (.leaf ⟨223, 231, 266, 281, 146602607147⟩)) (.splitEnd 270 (.splitStart 246 (.splitEnd 268 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨235, 236, 268, 269, 77864178219⟩)) (.splitEnd 268 (.splitStart 252 (.leaf ⟨246, 246, 262, 262, 77595746577⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.leaf ⟨250, 251, 268, 269, 73301823761⟩))) (.splitStart 248 (.leaf ⟨239, 247, 275, 281, 288336515363⟩) (.splitEnd 277 (.splitStart 255 (.leaf ⟨248, 248, 270, 270, 73317552402⟩) (.residual 255 16)) (.leaf ⟨248, 253, 277, 282, 146886697505⟩))))) (.leaf ⟨215, 255, 283, 307, 151451279907⟩)))) (.leaf ⟨132, 255, 308, 431, 284864824507⟩))

theorem join_3_6_s : Certified 3 6 false :=
  ⟨data_3_6_s, by decide +kernel⟩

private def data_3_7_s : Tree :=
(.splitEnd 310 (.splitStart 181 (.leaf ⟨87, 180, 257, 309, 293186812859⟩) (.splitStart 217 (.leaf ⟨181, 216, 258, 309, 146879427131⟩) (.splitEnd 284 (.splitStart 236 (.splitEnd 271 (.splitStart 224 (.leaf ⟨217, 222, 259, 261, 211026063915⟩) (.leaf ⟨224, 234, 262, 269, 146886890035⟩)) (.leaf ⟨219, 235, 271, 283, 357071790635⟩)) (.splitEnd 272 (.splitStart 245 (.splitEnd 267 (.leaf ⟨237, 240, 257, 266, 73318605074⟩) (.leaf ⟨238, 241, 267, 270, 77865292059⟩)) (.splitStart 252 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.splitEnd 271 (.leaf ⟨252, 252, 264, 264, 73300775185⟩) (.leaf ⟨255, 255, 271, 271, 142288687633⟩)))) (.splitStart 248 (.leaf ⟨236, 247, 273, 283, 159755932195⟩) (.leaf ⟨248, 251, 272, 277, 146585817361⟩)))) (.splitStart 236 (.leaf ⟨217, 235, 284, 309, 151184942011⟩) (.leaf ⟨236, 254, 284, 308, 151184941857⟩))))) (.leaf ⟨136, 255, 310, 432, 228777539003⟩))

theorem join_3_7_s : Certified 3 7 false :=
  ⟨data_3_7_s, by decide +kernel⟩

private def data_3_8_s : Tree :=
(.splitStart 202 (.leaf ⟨87, 201, 257, 372, 224734167995⟩) (.splitEnd 333 (.splitEnd 293 (.splitStart 229 (.splitEnd 273 (.leaf ⟨203, 228, 258, 272, 219617047107⟩) (.leaf ⟨202, 227, 273, 291, 219901277115⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 269 (.leaf ⟨234, 237, 257, 268, 73319715122⟩) (.leaf ⟨231, 241, 269, 275, 146603651602⟩)) (.splitEnd 268 (.splitStart 251 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.leaf ⟨251, 252, 264, 265, 73300775185⟩)) (.splitStart 250 (.leaf ⟨242, 243, 272, 273, 146853208603⟩) (.splitEnd 275 (.leaf ⟨250, 250, 268, 268, 73317552401⟩) (.leaf ⟨255, 255, 275, 275, 146585755937⟩))))) (.splitStart 244 (.leaf ⟨229, 239, 276, 292, 215606178603⟩) (.leaf ⟨244, 254, 278, 292, 146585887025⟩)))) (.leaf ⟨202, 255, 293, 332, 292648270627⟩)) (.leaf ⟨203, 255, 333, 423, 494799666107⟩)))

theorem join_3_8_s : Certified 3 8 false :=
  ⟨data_3_8_s, by decide +kernel⟩

private def data_3_9_s : Tree :=
(.splitEnd 309 (.splitStart 181 (.leaf ⟨87, 180, 257, 308, 220172368827⟩) (.splitStart 217 (.leaf ⟨181, 216, 258, 308, 150915527739⟩) (.splitEnd 284 (.splitStart 237 (.splitEnd 270 (.leaf ⟨217, 235, 259, 267, 150896517682⟩) (.leaf ⟨218, 236, 270, 283, 254244168243⟩)) (.splitEnd 273 (.splitStart 248 (.splitEnd 262 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨244, 246, 262, 268, 73318601249⟩)) (.splitEnd 266 (.leaf ⟨251, 252, 264, 265, 73300775185⟩) (.leaf ⟨248, 250, 266, 270, 81890779409⟩))) (.splitStart 242 (.leaf ⟨237, 241, 273, 279, 147422587666⟩) (.splitStart 253 (.leaf ⟨242, 243, 274, 275, 146617209131⟩) (.splitEnd 283 (.leaf ⟨253, 253, 279, 279, 147422515474⟩) (.leaf ⟨255, 255, 283, 283, 163497455921⟩)))))) (.splitStart 235 (.leaf ⟨217, 234, 285, 307, 216144425915⟩) (.splitEnd 298 (.leaf ⟨235, 251, 284, 297, 159774872355⟩) (.leaf ⟨235, 254, 298, 306, 159754888123⟩)))))) (.leaf ⟨137, 255, 309, 427, 219920151739⟩))

theorem join_3_9_s : Certified 3 9 false :=
  ⟨data_3_9_s, by decide +kernel⟩

private def data_3_10_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨87, 178, 257, 308, 185543146427⟩) (.splitStart 217 (.leaf ⟨179, 216, 258, 306, 146870088251⟩) (.splitEnd 284 (.splitStart 236 (.leaf ⟨217, 235, 259, 279, 146869985842⟩) (.splitEnd 269 (.splitStart 246 (.splitEnd 266 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨236, 240, 266, 268, 146325709074⟩)) (.splitStart 251 (.splitStart 250 (.leaf ⟨246, 246, 262, 262, 77595746577⟩) (.leaf ⟨250, 250, 266, 266, 73300775185⟩)) (.leaf ⟨251, 252, 264, 265, 73300775185⟩))) (.splitStart 243 (.leaf ⟨236, 242, 269, 282, 146601550114⟩) (.leaf ⟨243, 250, 277, 283, 146584773155⟩)))) (.leaf ⟨220, 255, 284, 308, 284577440578⟩)))) (.leaf ⟨134, 255, 309, 429, 155780862907⟩))

theorem join_3_10_s : Certified 3 10 false :=
  ⟨data_3_10_s, by decide +kernel⟩

private def data_3_11_s : Tree :=
(.splitEnd 310 (.splitStart 179 (.leaf ⟨87, 178, 257, 309, 185543146427⟩) (.splitStart 216 (.leaf ⟨179, 215, 258, 309, 215625114443⟩) (.splitEnd 282 (.splitStart 236 (.splitEnd 269 (.leaf ⟨217, 234, 259, 268, 150896517683⟩) (.leaf ⟨216, 233, 269, 281, 150897566251⟩)) (.splitEnd 272 (.splitStart 245 (.splitEnd 268 (.leaf ⟨237, 241, 257, 267, 73301889554⟩) (.leaf ⟨242, 243, 268, 269, 146583654939⟩)) (.splitEnd 264 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.splitEnd 271 (.leaf ⟨252, 252, 264, 264, 73300775185⟩) (.leaf ⟨249, 249, 271, 271, 73300840738⟩)))) (.splitStart 247 (.leaf ⟨236, 244, 272, 280, 142456529442⟩) (.splitStart 250 (.leaf ⟨247, 248, 274, 275, 146852155938⟩) (.leaf ⟨250, 255, 277, 280, 77865296674⟩))))) (.splitStart 235 (.leaf ⟨216, 234, 282, 309, 151183831995⟩) (.leaf ⟨235, 255, 289, 307, 146602607171⟩))))) (.leaf ⟨141, 255, 310, 429, 297481356219⟩))

theorem join_3_11_s : Certified 3 11 false :=
  ⟨data_3_11_s, by decide +kernel⟩

private def data_3_12_s : Tree :=
(.splitEnd 309 (.splitStart 181 (.leaf ⟨87, 180, 257, 308, 220172368827⟩) (.splitStart 217 (.leaf ⟨181, 216, 258, 308, 288354477131⟩) (.splitEnd 282 (.splitStart 236 (.splitEnd 267 (.leaf ⟨217, 235, 259, 266, 150896517682⟩) (.leaf ⟨219, 233, 267, 279, 215052661547⟩)) (.splitEnd 272 (.splitStart 246 (.splitEnd 268 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨236, 244, 268, 270, 142573900338⟩)) (.splitStart 251 (.leaf ⟨246, 250, 262, 268, 73301823761⟩) (.leaf ⟨251, 252, 264, 265, 73300775185⟩))) (.splitStart 247 (.leaf ⟨238, 243, 276, 281, 150913290811⟩) (.splitEnd 277 (.leaf ⟨247, 248, 272, 273, 142020383010⟩) (.leaf ⟨253, 255, 277, 281, 150896447778⟩))))) (.splitStart 237 (.leaf ⟨217, 235, 282, 307, 288370140091⟩) (.splitEnd 297 (.leaf ⟨244, 254, 282, 296, 284026937892⟩) (.leaf ⟨237, 255, 297, 308, 91305030251⟩)))))) (.leaf ⟨139, 255, 309, 431, 224333620148⟩))

theorem join_3_12_s : Certified 3 12 false :=
  ⟨data_3_12_s, by decide +kernel⟩

private def data_3_13_s : Tree :=
(.splitEnd 309 (.splitStart 177 (.leaf ⟨87, 176, 257, 308, 361654631355⟩) (.splitStart 214 (.leaf ⟨177, 213, 258, 305, 288639566667⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 268 (.leaf ⟨217, 234, 259, 267, 150896517683⟩) (.leaf ⟨214, 232, 268, 282, 215037002283⟩)) (.splitEnd 271 (.splitStart 246 (.splitEnd 265 (.splitStart 245 (.leaf ⟨237, 237, 257, 257, 146331996434⟩) (.leaf ⟨245, 245, 261, 261, 77595746578⟩)) (.leaf ⟨235, 238, 265, 270, 146333049131⟩)) (.splitStart 252 (.splitStart 251 (.leaf ⟨246, 246, 262, 262, 77595746577⟩) (.leaf ⟨251, 251, 265, 265, 73300775185⟩)) (.splitEnd 269 (.leaf ⟨252, 252, 264, 264, 73300775185⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩)))) (.splitStart 242 (.leaf ⟨237, 241, 271, 279, 146600440107⟩) (.leaf ⟨242, 254, 271, 277, 146584703281⟩)))) (.splitStart 233 (.leaf ⟨215, 232, 283, 308, 284594295995⟩) (.splitEnd 292 (.leaf ⟨235, 255, 283, 291, 219901272611⟩) (.leaf ⟨233, 254, 292, 308, 215606374955⟩)))))) (.leaf ⟨133, 255, 309, 429, 357341344955⟩))

theorem join_3_13_s : Certified 3 13 false :=
  ⟨data_3_13_s, by decide +kernel⟩

private def data_3_14_s : Tree :=
(.splitEnd 309 (.splitStart 182 (.leaf ⟨87, 181, 257, 308, 357610273723⟩) (.splitStart 220 (.leaf ⟨182, 219, 258, 308, 147172111410⟩) (.splitEnd 283 (.splitStart 239 (.splitEnd 266 (.splitStart 225 (.leaf ⟨221, 224, 259, 262, 215051477803⟩) (.splitStart 235 (.leaf ⟨225, 234, 263, 264, 142306120243⟩) (.leaf ⟨235, 237, 257, 265, 73586053426⟩))) (.leaf ⟨220, 238, 266, 282, 146920251938⟩)) (.splitEnd 271 (.splitStart 249 (.leaf ⟨244, 246, 261, 268, 73317552673⟩) (.splitEnd 266 (.leaf ⟨251, 252, 264, 265, 73300775185⟩) (.leaf ⟨249, 250, 266, 269, 73569214994⟩))) (.splitStart 243 (.leaf ⟨239, 242, 272, 281, 146601550379⟩) (.splitStart 253 (.leaf ⟨243, 247, 271, 277, 146333114946⟩) (.leaf ⟨253, 254, 281, 282, 146601484818⟩))))) (.splitStart 236 (.leaf ⟨221, 235, 283, 308, 284594152123⟩) (.splitEnd 300 (.leaf ⟨244, 255, 283, 291, 86474105379⟩) (.leaf ⟨236, 254, 300, 308, 146621604539⟩)))))) (.leaf ⟨142, 255, 309, 435, 224198474571⟩))

theorem join_3_14_s : Certified 3 14 false :=
  ⟨data_3_14_s, by decide +kernel⟩

private def data_3_15_s : Tree :=
(.splitStart 202 (.leaf ⟨87, 201, 257, 378, 297497019323⟩) (.splitEnd 336 (.splitEnd 297 (.splitStart 228 (.leaf ⟨203, 227, 258, 296, 150897705510⟩) (.splitEnd 281 (.splitStart 240 (.splitEnd 273 (.splitEnd 266 (.leaf ⟨234, 237, 257, 264, 73586053426⟩) (.leaf ⟨236, 239, 266, 271, 146333045035⟩)) (.leaf ⟨229, 238, 273, 278, 150895469611⟩)) (.splitEnd 269 (.splitStart 250 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.leaf ⟨250, 252, 264, 266, 73300775185⟩)) (.splitStart 242 (.leaf ⟨240, 241, 269, 270, 283755286811⟩) (.splitStart 253 (.leaf ⟨242, 242, 280, 280, 146879422747⟩) (.leaf ⟨253, 253, 271, 271, 73300775185⟩))))) (.leaf ⟨228, 254, 281, 296, 215606235681⟩))) (.leaf ⟨202, 255, 297, 334, 219953640011⟩)) (.leaf ⟨202, 255, 336, 425, 220179708859⟩)))

theorem join_3_15_s : Certified 3 15 false :=
  ⟨data_3_15_s, by decide +kernel⟩

private def data_3_16_s : Tree :=
(.splitEnd 308 (.splitStart 180 (.leaf ⟨87, 179, 257, 307, 219906030523⟩) (.splitStart 215 (.leaf ⟨180, 214, 258, 307, 219902456651⟩) (.splitEnd 280 (.splitStart 232 (.leaf ⟨217, 231, 259, 278, 215321027364⟩) (.splitStart 245 (.splitEnd 268 (.leaf ⟨233, 237, 257, 267, 73586053426⟩) (.leaf ⟨232, 243, 268, 279, 146602598945⟩)) (.splitStart 251 (.splitEnd 266 (.leaf ⟨245, 246, 261, 262, 77595746577⟩) (.leaf ⟨247, 248, 266, 271, 77864247826⟩)) (.splitEnd 268 (.leaf ⟨251, 252, 264, 265, 73300775185⟩) (.leaf ⟨254, 255, 268, 269, 77595808017⟩))))) (.leaf ⟨215, 253, 280, 307, 219632837426⟩)))) (.leaf ⟨132, 255, 308, 429, 288622855355⟩))

theorem join_3_16_s : Certified 3 16 false :=
  ⟨data_3_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (3 : Fin 17) ≠ b) : Certified 3 b false := by
  have hv : b.val ≠ 3 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_3_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_3_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_3_2_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_3_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_3_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_3_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_3_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_3_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_3_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_3_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_3_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_3_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_3_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_3_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_3_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_3_16_s

theorem interior : Certified 3 (nextLetter 3) true := join_3_4_i
end Tangrams.Certificate.Row3
