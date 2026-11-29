import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row2
open Tangrams.Boxes

private def data_2_0_s : Tree :=
(.splitStart 202 (.leaf ⟨84, 201, 257, 375, 293738005435⟩) (.splitEnd 329 (.splitEnd 293 (.splitStart 228 (.splitEnd 273 (.splitStart 214 (.leaf ⟨203, 213, 257, 269, 147173159979⟩) (.leaf ⟨214, 226, 258, 272, 146351006772⟩)) (.leaf ⟨203, 227, 273, 292, 147156312763⟩)) (.splitEnd 273 (.splitStart 243 (.splitEnd 267 (.splitEnd 258 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.splitEnd 266 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨240, 240, 266, 266, 142306517554⟩))) (.leaf ⟨228, 239, 267, 272, 78167286323⟩)) (.splitStart 248 (.splitEnd 268 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨244, 245, 268, 269, 73335447842⟩)) (.splitEnd 270 (.leaf ⟨248, 249, 263, 264, 73569276193⟩) (.splitStart 255 (.leaf ⟨252, 252, 270, 270, 215034700321⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 245 (.leaf ⟨231, 242, 273, 284, 146610987555⟩) (.splitEnd 288 (.splitStart 248 (.leaf ⟨245, 247, 285, 287, 146618331979⟩) (.splitStart 254 (.leaf ⟨248, 248, 278, 278, 150897603089⟩) (.leaf ⟨254, 254, 284, 284, 150897635873⟩))) (.leaf ⟨246, 253, 288, 291, 215322075691⟩))))) (.leaf ⟨202, 255, 293, 328, 357072847939⟩)) (.leaf ⟨202, 255, 329, 426, 219904981947⟩)))

theorem join_2_0_s : Certified 2 0 false :=
  ⟨data_2_0_s, by decide +kernel⟩

private def data_2_1_s : Tree :=
(.splitStart 203 (.leaf ⟨84, 202, 257, 371, 293202052539⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 231 (.splitEnd 275 (.splitStart 218 (.leaf ⟨206, 215, 257, 272, 284076229451⟩) (.leaf ⟨218, 226, 260, 271, 284074124340⟩)) (.leaf ⟨203, 230, 275, 295, 765095715899⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 266 (.splitEnd 258 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.splitEnd 265 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨231, 231, 265, 265, 146366669355⟩))) (.leaf ⟨232, 241, 266, 272, 77867393571⟩)) (.splitEnd 266 (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨248, 249, 263, 264, 73569276193⟩)) (.splitStart 254 (.leaf ⟨242, 247, 267, 268, 82160198179⟩) (.splitEnd 275 (.leaf ⟨254, 254, 266, 266, 73300775185⟩) (.leaf ⟨255, 255, 275, 275, 81891758353⟩))))) (.splitStart 245 (.leaf ⟨231, 244, 283, 295, 155191484971⟩) (.leaf ⟨245, 252, 276, 292, 155192529698⟩)))) (.leaf ⟨203, 255, 296, 333, 215608534075⟩)) (.leaf ⟨203, 255, 334, 428, 292917328827⟩)))

theorem join_2_1_s : Certified 2 1 false :=
  ⟨data_2_1_s, by decide +kernel⟩

private def data_2_3_s : Tree :=
(.splitEnd 309 (.splitStart 182 (.leaf ⟨84, 181, 257, 308, 288638090171⟩) (.splitStart 220 (.leaf ⟨182, 219, 257, 308, 151468065859⟩) (.splitEnd 283 (.splitStart 236 (.splitEnd 267 (.splitStart 223 (.leaf ⟨220, 222, 264, 266, 146618324155⟩) (.splitStart 226 (.leaf ⟨223, 225, 261, 263, 82176123947⟩) (.splitStart 235 (.leaf ⟨226, 226, 260, 260, 82176123691⟩) (.leaf ⟨235, 235, 257, 257, 279745471266⟩)))) (.leaf ⟨226, 235, 267, 281, 77629501739⟩)) (.splitEnd 270 (.splitStart 246 (.splitEnd 265 (.splitStart 243 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨243, 243, 261, 261, 77880955409⟩)) (.leaf ⟨241, 242, 265, 266, 142306517522⟩)) (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitStart 255 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨255, 255, 269, 269, 77612519697⟩)))) (.splitStart 244 (.leaf ⟨236, 240, 274, 279, 146333111083⟩) (.splitEnd 281 (.splitStart 254 (.leaf ⟨244, 244, 276, 276, 146600501803⟩) (.leaf ⟨254, 254, 270, 270, 142288687377⟩)) (.leaf ⟨250, 253, 281, 282, 146600501809⟩))))) (.splitStart 237 (.leaf ⟨220, 235, 283, 307, 215338988475⟩) (.leaf ⟨237, 255, 283, 308, 146619310626⟩))))) (.leaf ⟨139, 255, 309, 435, 290770400347⟩))

theorem join_2_3_s : Certified 2 3 false :=
  ⟨data_2_3_s, by decide +kernel⟩

private def data_2_3_i : Tree :=
(.splitStart 79 (.splitEnd 130 (.splitEnd 92 (.splitStart 23 (.splitEnd 56 (.splitEnd 42 (.splitEnd 36 (.splitStart 3 (.leaf ⟨0, 2, 24, 26, 219599151906⟩) (.splitStart 4 (.leaf ⟨3, 3, 27, 27, 215035749153⟩) (.splitStart 11 (.leaf ⟨4, 4, 28, 28, 284576322098⟩) (.leaf ⟨11, 11, 35, 35, 146902430513⟩)))) (.splitStart 10 (.leaf ⟨0, 9, 39, 41, 146903610130⟩) (.splitStart 12 (.leaf ⟨10, 10, 38, 38, 77900952370⟩) (.splitStart 15 (.leaf ⟨12, 12, 36, 36, 77900878643⟩) (.leaf ⟨15, 15, 37, 37, 73570394419⟩))))) (.splitStart 14 (.leaf ⟨0, 13, 45, 54, 146871165491⟩) (.splitEnd 50 (.leaf ⟨14, 17, 42, 44, 77865296932⟩) (.leaf ⟨18, 21, 50, 53, 760781873698⟩)))) (.leaf ⟨0, 22, 56, 85, 150897570356⟩)) (.splitEnd 76 (.splitEnd 62 (.splitEnd 56 (.splitStart 25 (.splitEnd 54 (.leaf ⟨24, 24, 40, 40, 73300844818⟩) (.leaf ⟨23, 24, 54, 55, 150880788779⟩)) (.splitStart 36 (.leaf ⟨25, 25, 41, 41, 73301827857⟩) (.splitEnd 54 (.leaf ⟨36, 36, 48, 48, 73300775185⟩) (.leaf ⟨40, 40, 54, 54, 77612519697⟩)))) (.splitStart 37 (.leaf ⟨25, 35, 56, 61, 146869002770⟩) (.leaf ⟨37, 42, 57, 60, 142021304849⟩))) (.splitStart 44 (.leaf ⟨23, 39, 62, 73, 77882073634⟩) (.splitStart 47 (.leaf ⟨44, 46, 64, 68, 146316337682⟩) (.splitEnd 73 (.leaf ⟨47, 48, 65, 66, 77864247841⟩) (.leaf ⟨53, 55, 73, 75, 77612593425⟩))))) (.splitStart 42 (.leaf ⟨23, 41, 76, 91, 219348607922⟩) (.splitStart 57 (.splitEnd 80 (.splitStart 54 (.leaf ⟨49, 49, 79, 79, 82444423467⟩) (.leaf ⟨54, 56, 76, 78, 215051538994⟩)) (.leaf ⟨42, 55, 80, 91, 78166233651⟩)) (.splitStart 63 (.splitEnd 81 (.leaf ⟨57, 58, 77, 80, 82175926563⟩) (.leaf ⟨59, 62, 81, 84, 73603813905⟩)) (.splitStart 67 (.splitEnd 89 (.leaf ⟨66, 66, 82, 82, 146316398865⟩) (.leaf ⟨63, 63, 89, 89, 77865882129⟩)) (.splitEnd 91 (.leaf ⟨67, 67, 83, 83, 77864251665⟩) (.leaf ⟨73, 73, 91, 91, 142288757266⟩)))))))) (.splitStart 41 (.leaf ⟨0, 40, 92, 129, 495065379771⟩) (.splitStart 58 (.leaf ⟨41, 57, 93, 127, 142323430187⟩) (.splitEnd 115 (.splitEnd 101 (.splitStart 70 (.leaf ⟨58, 69, 95, 98, 142289871140⟩) (.splitStart 75 (.splitStart 74 (.leaf ⟨70, 70, 94, 94, 142305599779⟩) (.leaf ⟨74, 74, 92, 92, 77613572386⟩)) (.splitEnd 100 (.leaf ⟨75, 75, 93, 93, 142289805857⟩) (.leaf ⟨78, 78, 100, 100, 73871204883⟩)))) (.leaf ⟨61, 77, 101, 114, 215606174228⟩)) (.leaf ⟨58, 78, 115, 129, 284041554723⟩))))) (.leaf ⟨0, 78, 130, 243, 292935771723⟩)) (.splitEnd 208 (.splitEnd 173 (.splitStart 101 (.splitEnd 140 (.splitEnd 120 (.splitEnd 113 (.splitEnd 103 (.splitStart 80 (.leaf ⟨79, 79, 99, 99, 81924268562⟩) (.splitStart 84 (.residual 80 18) (.leaf ⟨84, 84, 102, 102, 73571316001⟩))) (.splitEnd 110 (.leaf ⟨83, 83, 103, 103, 142290792738⟩) (.leaf ⟨85, 86, 110, 111, 150628143889⟩))) (.splitStart 96 (.leaf ⟨79, 82, 115, 119, 215321129250⟩) (.splitEnd 114 (.leaf ⟨97, 97, 113, 113, 210756505875⟩) (.splitEnd 119 (.leaf ⟨96, 96, 114, 114, 210756506146⟩) (.leaf ⟨99, 99, 119, 119, 77595808034⟩))))) (.splitStart 93 (.splitEnd 131 (.splitStart 91 (.leaf ⟨80, 80, 120, 120, 357055017547⟩) (.leaf ⟨91, 92, 125, 126, 82178155051⟩)) (.leaf ⟨87, 89, 131, 136, 82462843451⟩)) (.splitEnd 128 (.splitStart 98 (.leaf ⟨93, 93, 121, 121, 211294499618⟩) (.leaf ⟨98, 100, 120, 124, 211008164371⟩)) (.leaf ⟨93, 96, 128, 139, 185004597810⟩)))) (.leaf ⟨79, 100, 140, 171, 220170891828⟩)) (.splitStart 119 (.splitEnd 153 (.splitEnd 138 (.splitEnd 132 (.splitStart 108 (.leaf ⟨101, 101, 117, 117, 73569214738⟩) (.leaf ⟨108, 109, 122, 123, 73301823777⟩)) (.splitStart 107 (.leaf ⟨104, 104, 132, 132, 82428236051⟩) (.splitStart 114 (.leaf ⟨107, 107, 137, 137, 219617079569⟩) (.residual 114 20)))) (.splitEnd 143 (.splitStart 110 (.leaf ⟨108, 108, 138, 138, 146887811857⟩) (.leaf ⟨110, 113, 141, 142, 219884499491⟩)) (.leaf ⟨104, 109, 143, 152, 219365454627⟩))) (.leaf ⟨102, 118, 153, 172, 151182849044⟩)) (.splitStart 128 (.splitEnd 147 (.splitEnd 143 (.splitStart 121 (.leaf ⟨120, 120, 140, 140, 142054920499⟩) (.splitStart 122 (.residual 121 18) (.leaf ⟨122, 122, 138, 138, 73586053425⟩))) (.splitStart 124 (.leaf ⟨119, 123, 143, 145, 142291898899⟩) (.leaf ⟨124, 126, 144, 146, 77596795169⟩))) (.splitEnd 163 (.leaf ⟨120, 125, 147, 161, 142306652450⟩) (.leaf ⟨119, 127, 163, 171, 215606235691⟩))) (.splitStart 141 (.splitEnd 160 (.splitEnd 152 (.leaf ⟨133, 133, 151, 151, 146316271890⟩) (.leaf ⟨132, 134, 152, 158, 215303197202⟩)) (.leaf ⟨128, 140, 160, 167, 81926430994⟩)) (.splitStart 145 (.splitEnd 169 (.leaf ⟨141, 141, 157, 157, 77596795154⟩) (.leaf ⟨143, 144, 169, 170, 211041727265⟩)) (.splitStart 154 (.splitStart 153 (.leaf ⟨145, 145, 171, 171, 219348538162⟩) (.leaf ⟨153, 153, 165, 165, 73300775185⟩)) (.splitEnd 172 (.leaf ⟨154, 154, 166, 166, 73300775185⟩) (.leaf ⟨156, 156, 172, 172, 142020317713⟩)))))))) (.splitStart 131 (.leaf ⟨79, 130, 173, 207, 215606342187⟩) (.splitStart 155 (.splitEnd 191 (.splitStart 146 (.leaf ⟨132, 142, 175, 184, 146869989659⟩) (.leaf ⟨146, 153, 174, 186, 211042837265⟩)) (.leaf ⟨131, 154, 191, 207, 219618095795⟩)) (.splitEnd 195 (.splitStart 163 (.splitEnd 181 (.splitEnd 177 (.leaf ⟨155, 155, 173, 173, 77612585490⟩) (.leaf ⟨157, 158, 177, 180, 77596795426⟩)) (.splitEnd 193 (.leaf ⟨159, 162, 181, 190, 146584707618⟩) (.leaf ⟨156, 157, 193, 194, 146333114923⟩))) (.splitStart 172 (.leaf ⟨163, 165, 182, 187, 142021300513⟩) (.splitStart 178 (.leaf ⟨172, 177, 193, 194, 73318600978⟩) (.leaf ⟨178, 179, 191, 192, 73317552401⟩)))) (.splitStart 171 (.leaf ⟨155, 170, 196, 203, 146584773154⟩) (.splitStart 175 (.leaf ⟨171, 174, 195, 204, 77613638161⟩) (.splitEnd 198 (.splitStart 183 (.leaf ⟨182, 182, 196, 196, 73569214737⟩) (.leaf ⟨183, 183, 197, 197, 142037029153⟩)) (.splitEnd 205 (.leaf ⟨180, 180, 198, 198, 77595746578⟩) (.leaf ⟨175, 175, 205, 205, 284191494673⟩))))))))) (.splitStart 152 (.leaf ⟨79, 151, 208, 256, 220187540411⟩) (.splitStart 188 (.splitEnd 232 (.splitStart 172 (.leaf ⟨152, 168, 208, 231, 185256256043⟩) (.splitEnd 218 (.splitStart 185 (.splitEnd 216 (.leaf ⟨184, 184, 208, 208, 155208258066⟩) (.leaf ⟨177, 178, 216, 217, 150612290347⟩)) (.splitEnd 214 (.residual 187 22) (.leaf ⟨185, 186, 214, 215, 210774372897⟩))) (.leaf ⟨172, 184, 218, 231, 146871034923⟩))) (.leaf ⟨153, 187, 232, 256, 219884434363⟩)) (.splitEnd 239 (.splitStart 201 (.splitEnd 227 (.splitEnd 218 (.splitEnd 216 (.residual 188 22) (.splitStart 193 (.leaf ⟨192, 192, 216, 216, 150612354098⟩) (.leaf ⟨193, 193, 217, 217, 150612283972⟩))) (.splitStart 191 (.leaf ⟨188, 189, 221, 224, 146617217595⟩) (.leaf ⟨191, 198, 218, 219, 73602773539⟩))) (.leaf ⟨188, 198, 227, 238, 142306583323⟩)) (.splitStart 213 (.splitEnd 225 (.splitStart 206 (.leaf ⟨201, 201, 223, 223, 73302872881⟩) (.splitStart 210 (.leaf ⟨206, 206, 220, 220, 73300840722⟩) (.leaf ⟨210, 210, 224, 224, 73301823761⟩))) (.splitEnd 237 (.leaf ⟨207, 208, 225, 226, 142037029138⟩) (.leaf ⟨209, 210, 237, 238, 146601480731⟩))) (.splitStart 217 (.leaf ⟨213, 216, 234, 236, 146583724306⟩) (.splitEnd 233 (.leaf ⟨217, 218, 229, 232, 73300775185⟩) (.splitStart 224 (.leaf ⟨219, 219, 233, 233, 73300775201⟩) (.leaf ⟨224, 224, 238, 238, 73318601233⟩)))))) (.splitStart 211 (.leaf ⟨189, 207, 241, 255, 224212886043⟩) (.splitStart 223 (.splitEnd 242 (.leaf ⟨211, 221, 239, 241, 77882069281⟩) (.leaf ⟨217, 222, 242, 255, 146870112529⟩)) (.splitEnd 253 (.splitEnd 249 (.leaf ⟨225, 225, 243, 243, 142038143265⟩) (.splitStart 228 (.leaf ⟨223, 223, 249, 249, 283788853521⟩) (.leaf ⟨228, 228, 252, 252, 77898854946⟩))) (.splitStart 230 (.leaf ⟨227, 229, 253, 255, 77898854930⟩) (.leaf ⟨230, 232, 254, 256, 77865300530⟩))))))))))

theorem join_2_3_i : Certified 2 3 true :=
  ⟨data_2_3_i, by decide +kernel⟩

private def data_2_4_s : Tree :=
(.splitEnd 310 (.splitStart 179 (.leaf ⟨84, 178, 257, 309, 293186812859⟩) (.splitStart 217 (.leaf ⟨179, 216, 257, 309, 220187605778⟩) (.splitEnd 283 (.splitStart 240 (.splitEnd 266 (.splitStart 225 (.leaf ⟨221, 223, 263, 265, 146618323899⟩) (.splitStart 235 (.leaf ⟨225, 226, 260, 261, 82176123691⟩) (.leaf ⟨235, 236, 257, 258, 279745471265⟩))) (.leaf ⟨218, 233, 266, 282, 146902623012⟩)) (.splitEnd 271 (.splitStart 246 (.leaf ⟨241, 243, 261, 266, 142306517521⟩) (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitEnd 270 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨254, 254, 270, 270, 77612519713⟩)))) (.splitStart 250 (.leaf ⟨240, 247, 271, 277, 215840076338⟩) (.splitStart 252 (.leaf ⟨250, 251, 279, 280, 215655518994⟩) (.splitStart 253 (.leaf ⟨252, 252, 282, 282, 155609862929⟩) (.leaf ⟨253, 253, 281, 281, 426108850481⟩)))))) (.splitStart 237 (.leaf ⟨217, 236, 283, 308, 426093261643⟩) (.splitEnd 299 (.splitStart 241 (.leaf ⟨237, 240, 287, 294, 224474047291⟩) (.splitEnd 296 (.splitStart 255 (.leaf ⟨241, 241, 293, 293, 146618922171⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩)) (.leaf ⟨248, 250, 296, 298, 146602738619⟩))) (.leaf ⟨239, 253, 299, 309, 82445550779⟩)))))) (.leaf ⟨137, 255, 310, 431, 374521152699⟩))

theorem join_2_4_s : Certified 2 4 false :=
  ⟨data_2_4_s, by decide +kernel⟩

private def data_2_5_s : Tree :=
(.splitEnd 310 (.splitStart 176 (.leaf ⟨84, 175, 257, 309, 293194152891⟩) (.splitStart 214 (.leaf ⟨176, 213, 257, 309, 215892636475⟩) (.splitEnd 280 (.splitStart 235 (.splitEnd 268 (.splitStart 223 (.leaf ⟨214, 222, 258, 264, 215306351179⟩) (.leaf ⟨223, 231, 260, 265, 86474109506⟩)) (.leaf ⟨216, 234, 268, 279, 150896648763⟩)) (.splitEnd 267 (.splitStart 246 (.splitStart 236 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.splitStart 243 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨243, 243, 261, 261, 77880955409⟩))) (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitEnd 266 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨250, 250, 266, 266, 73317556498⟩)))) (.splitStart 247 (.leaf ⟨237, 240, 267, 272, 77915693346⟩) (.splitStart 254 (.leaf ⟨247, 253, 277, 279, 146602598945⟩) (.leaf ⟨254, 255, 275, 278, 146583724321⟩))))) (.splitStart 236 (.leaf ⟨214, 235, 280, 307, 185256387115⟩) (.splitEnd 295 (.leaf ⟨236, 252, 280, 294, 219616059940⟩) (.leaf ⟨239, 252, 295, 308, 146870061867⟩)))))) (.leaf ⟨134, 255, 310, 433, 224734296891⟩))

theorem join_2_5_s : Certified 2 5 false :=
  ⟨data_2_5_s, by decide +kernel⟩

private def data_2_6_s : Tree :=
(.splitEnd 308 (.splitStart 180 (.leaf ⟨84, 178, 257, 307, 293186812859⟩) (.splitStart 221 (.leaf ⟨180, 218, 257, 307, 220155552306⟩) (.splitEnd 282 (.splitStart 237 (.splitEnd 266 (.splitStart 225 (.leaf ⟨221, 223, 263, 265, 146618323899⟩) (.splitStart 235 (.leaf ⟨225, 226, 260, 261, 82176123691⟩) (.leaf ⟨235, 236, 257, 258, 279745471265⟩))) (.leaf ⟨223, 236, 266, 281, 146635113026⟩)) (.splitEnd 271 (.splitStart 246 (.splitStart 241 (.leaf ⟨237, 238, 266, 267, 146869985572⟩) (.leaf ⟨241, 243, 261, 265, 142306517521⟩)) (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitEnd 270 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨254, 254, 270, 270, 73585988113⟩)))) (.splitStart 251 (.leaf ⟨239, 250, 275, 280, 219883381282⟩) (.splitEnd 273 (.splitStart 255 (.leaf ⟨252, 252, 272, 272, 73586057490⟩) (.residual 255 16)) (.splitEnd 281 (.leaf ⟨251, 251, 273, 273, 73586057491⟩) (.leaf ⟨253, 253, 281, 281, 78133668642⟩)))))) (.leaf ⟨221, 255, 282, 307, 154940940835⟩)))) (.leaf ⟨133, 255, 308, 432, 292633130043⟩))

theorem join_2_6_s : Certified 2 6 false :=
  ⟨data_2_6_s, by decide +kernel⟩

private def data_2_7_s : Tree :=
(.splitEnd 310 (.splitStart 178 (.leaf ⟨84, 177, 257, 309, 290754116539⟩) (.splitStart 216 (.leaf ⟨178, 215, 257, 309, 219651720011⟩) (.splitEnd 282 (.splitStart 235 (.splitEnd 271 (.leaf ⟨221, 230, 260, 270, 215306351171⟩) (.leaf ⟨217, 233, 271, 278, 150914408779⟩)) (.splitEnd 267 (.splitStart 243 (.splitEnd 265 (.leaf ⟨235, 236, 257, 258, 279745471265⟩) (.leaf ⟨240, 241, 265, 266, 142021303058⟩)) (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨248, 249, 263, 264, 73569276193⟩))) (.splitStart 251 (.splitStart 239 (.leaf ⟨235, 236, 280, 281, 219331891899⟩) (.splitStart 250 (.leaf ⟨239, 239, 267, 267, 142021304875⟩) (.leaf ⟨250, 250, 274, 274, 146315350562⟩))) (.splitStart 254 (.leaf ⟨251, 253, 269, 273, 146315350289⟩) (.leaf ⟨254, 255, 271, 272, 77612520209⟩))))) (.splitStart 237 (.leaf ⟨216, 236, 282, 306, 151216399035⟩) (.leaf ⟨237, 254, 285, 309, 151216398882⟩))))) (.leaf ⟨134, 255, 310, 431, 297615504699⟩))

theorem join_2_7_s : Certified 2 7 false :=
  ⟨data_2_7_s, by decide +kernel⟩

private def data_2_8_s : Tree :=
(.splitEnd 309 (.splitStart 175 (.leaf ⟨84, 174, 257, 308, 293210930107⟩) (.splitStart 215 (.leaf ⟨175, 214, 257, 308, 215625188427⟩) (.splitEnd 284 (.splitStart 236 (.splitEnd 269 (.splitStart 225 (.leaf ⟨215, 223, 259, 264, 215306351163⟩) (.splitStart 231 (.leaf ⟨225, 226, 260, 261, 82176123691⟩) (.splitEnd 265 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.leaf ⟨231, 231, 265, 265, 146366669355⟩)))) (.leaf ⟨216, 235, 269, 283, 150896583347⟩)) (.splitEnd 270 (.splitStart 246 (.splitEnd 261 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.splitStart 243 (.leaf ⟨237, 237, 267, 267, 210740789803⟩) (.leaf ⟨243, 243, 261, 261, 77880955409⟩))) (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitEnd 266 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨250, 250, 266, 266, 73317556498⟩)))) (.splitStart 249 (.leaf ⟨239, 245, 270, 277, 82177040946⟩) (.leaf ⟨249, 255, 275, 283, 146600567329⟩)))) (.leaf ⟨216, 253, 284, 308, 215857906211⟩)))) (.leaf ⟨139, 255, 309, 429, 224484602555⟩))

theorem join_2_8_s : Certified 2 8 false :=
  ⟨data_2_8_s, by decide +kernel⟩

private def data_2_9_s : Tree :=
(.splitStart 205 (.leaf ⟨84, 204, 257, 376, 293202053947⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 231 (.splitEnd 273 (.splitStart 218 (.leaf ⟨206, 215, 257, 272, 284076229451⟩) (.leaf ⟨218, 226, 260, 272, 284074124340⟩)) (.leaf ⟨205, 230, 273, 294, 228207117371⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 269 (.splitEnd 265 (.leaf ⟨235, 236, 257, 258, 279745471265⟩) (.leaf ⟨231, 232, 265, 266, 146366669339⟩)) (.leaf ⟨237, 241, 269, 273, 146853141266⟩)) (.splitEnd 266 (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨248, 249, 263, 264, 73569276193⟩)) (.splitStart 247 (.leaf ⟨242, 244, 268, 274, 211009282849⟩) (.splitStart 254 (.leaf ⟨247, 247, 267, 267, 73569276195⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩))))) (.splitStart 241 (.leaf ⟨231, 240, 276, 294, 228207116836⟩) (.splitStart 252 (.splitStart 250 (.leaf ⟨241, 245, 281, 291, 220437091139⟩) (.leaf ⟨250, 251, 286, 287, 146651821234⟩)) (.leaf ⟨252, 255, 282, 285, 159470924081⟩))))) (.leaf ⟨205, 255, 295, 332, 765128299299⟩)) (.leaf ⟨205, 255, 333, 427, 219919662011⟩)))

theorem join_2_9_s : Certified 2 9 false :=
  ⟨data_2_9_s, by decide +kernel⟩

private def data_2_10_s : Tree :=
(.splitStart 205 (.leaf ⟨84, 204, 257, 384, 288639575227⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 229 (.splitEnd 277 (.splitStart 214 (.leaf ⟨207, 213, 257, 276, 147173159979⟩) (.splitEnd 263 (.leaf ⟨214, 226, 258, 261, 146366735412⟩) (.leaf ⟨221, 224, 263, 276, 147138560811⟩))) (.leaf ⟨205, 227, 277, 292, 215606305467⟩)) (.splitEnd 276 (.splitStart 243 (.splitEnd 267 (.splitEnd 258 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.splitEnd 265 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨231, 231, 265, 265, 146366669355⟩))) (.leaf ⟨237, 241, 267, 275, 142291903266⟩)) (.splitEnd 270 (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨248, 249, 263, 264, 73569276193⟩)) (.leaf ⟨244, 251, 270, 274, 142573965842⟩))) (.splitStart 242 (.leaf ⟨229, 241, 276, 292, 142323556683⟩) (.splitEnd 287 (.leaf ⟨242, 253, 277, 286, 146869985811⟩) (.leaf ⟨247, 255, 287, 294, 151164953131⟩))))) (.leaf ⟨205, 255, 295, 332, 219768169267⟩)) (.leaf ⟨205, 255, 333, 421, 301508311995⟩)))

theorem join_2_10_s : Certified 2 10 false :=
  ⟨data_2_10_s, by decide +kernel⟩

private def data_2_11_s : Tree :=
(.splitEnd 309 (.splitStart 184 (.leaf ⟨84, 183, 257, 308, 292918377403⟩) (.splitStart 219 (.leaf ⟨184, 218, 257, 308, 215625184178⟩) (.splitEnd 281 (.splitStart 235 (.splitEnd 271 (.splitStart 224 (.leaf ⟨221, 223, 263, 265, 146618323899⟩) (.splitStart 226 (.leaf ⟨224, 225, 261, 266, 150895600683⟩) (.splitEnd 270 (.leaf ⟨226, 226, 260, 260, 82176123691⟩) (.leaf ⟨234, 234, 270, 270, 142038278955⟩)))) (.leaf ⟨219, 233, 271, 278, 146601616203⟩)) (.splitEnd 267 (.splitStart 243 (.splitEnd 265 (.leaf ⟨235, 236, 257, 258, 279745471265⟩) (.leaf ⟨238, 241, 265, 266, 147137372434⟩)) (.splitStart 248 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩)) (.leaf ⟨248, 249, 263, 264, 73569276193⟩))) (.splitStart 247 (.leaf ⟨235, 244, 267, 279, 146601616177⟩) (.splitStart 253 (.splitStart 252 (.leaf ⟨247, 247, 273, 273, 215321027364⟩) (.leaf ⟨252, 252, 276, 276, 73587167793⟩)) (.leaf ⟨253, 255, 274, 277, 210757628193⟩))))) (.splitStart 237 (.leaf ⟨219, 236, 282, 307, 215338984635⟩) (.splitEnd 293 (.leaf ⟨237, 251, 281, 291, 150913303090⟩) (.leaf ⟨239, 255, 293, 308, 159771669051⟩)))))) (.leaf ⟨131, 255, 309, 433, 228777608123⟩))

theorem join_2_11_s : Certified 2 11 false :=
  ⟨data_2_11_s, by decide +kernel⟩

private def data_2_12_s : Tree :=
(.splitEnd 308 (.splitStart 177 (.leaf ⟨84, 176, 257, 307, 292925717435⟩) (.splitStart 217 (.leaf ⟨177, 216, 257, 307, 219651719995⟩) (.splitEnd 280 (.splitStart 235 (.splitEnd 272 (.leaf ⟨220, 231, 260, 270, 155193586242⟩) (.leaf ⟨217, 234, 272, 278, 150896648763⟩)) (.splitStart 248 (.splitEnd 267 (.splitStart 243 (.leaf ⟨235, 236, 257, 258, 279745471265⟩) (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩))) (.splitStart 242 (.leaf ⟨237, 241, 267, 269, 81891826450⟩) (.leaf ⟨242, 247, 270, 271, 81891828259⟩))) (.splitEnd 273 (.splitEnd 266 (.leaf ⟨248, 249, 263, 264, 73569276193⟩) (.splitEnd 272 (.leaf ⟨250, 250, 266, 266, 73317556498⟩) (.leaf ⟨254, 254, 272, 272, 77595742497⟩))) (.leaf ⟨251, 255, 273, 277, 142306513186⟩)))) (.splitStart 236 (.leaf ⟨217, 235, 285, 302, 228777468859⟩) (.splitEnd 293 (.leaf ⟨237, 250, 280, 292, 288604889666⟩) (.leaf ⟨236, 255, 293, 307, 220457021987⟩)))))) (.leaf ⟨134, 255, 308, 431, 220491695467⟩))

theorem join_2_12_s : Certified 2 12 false :=
  ⟨data_2_12_s, by decide +kernel⟩

private def data_2_13_s : Tree :=
(.splitStart 204 (.leaf ⟨84, 203, 257, 382, 292917765563⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 230 (.splitEnd 279 (.splitStart 215 (.leaf ⟨204, 214, 257, 278, 147173159723⟩) (.leaf ⟨215, 229, 259, 269, 284057412642⟩)) (.leaf ⟨206, 229, 279, 294, 151184880315⟩)) (.splitEnd 279 (.splitStart 245 (.splitEnd 270 (.splitStart 236 (.splitEnd 265 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.leaf ⟨231, 231, 265, 265, 146366669355⟩)) (.splitStart 243 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨243, 243, 261, 261, 77880955409⟩))) (.leaf ⟨230, 244, 270, 278, 146333245986⟩)) (.splitEnd 267 (.splitStart 249 (.leaf ⟨246, 248, 262, 264, 73570259473⟩) (.splitEnd 266 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨250, 250, 266, 266, 73317556498⟩))) (.splitStart 252 (.splitEnd 275 (.leaf ⟨251, 251, 267, 267, 73301823778⟩) (.leaf ⟨245, 245, 275, 275, 146869916187⟩)) (.splitStart 255 (.leaf ⟨252, 252, 268, 268, 73300775217⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩))))) (.splitStart 241 (.leaf ⟨230, 237, 279, 291, 146618397371⟩) (.splitStart 250 (.leaf ⟨241, 248, 292, 295, 146619445947⟩) (.leaf ⟨250, 255, 282, 289, 146618396963⟩))))) (.leaf ⟨204, 254, 296, 333, 284326839115⟩)) (.leaf ⟨204, 255, 335, 427, 357375392699⟩)))

theorem join_2_13_s : Certified 2 13 false :=
  ⟨data_2_13_s, by decide +kernel⟩

private def data_2_14_s : Tree :=
(.splitEnd 311 (.splitStart 180 (.leaf ⟨84, 179, 257, 310, 293185764283⟩) (.splitStart 219 (.leaf ⟨180, 218, 257, 310, 224466780723⟩) (.splitEnd 284 (.splitStart 236 (.splitEnd 268 (.splitStart 225 (.leaf ⟨221, 223, 263, 267, 155193586235⟩) (.splitStart 231 (.leaf ⟨225, 226, 260, 261, 82176123691⟩) (.splitEnd 265 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.leaf ⟨231, 231, 265, 265, 146366669355⟩)))) (.leaf ⟨219, 234, 268, 283, 150896620323⟩)) (.splitEnd 273 (.splitEnd 264 (.splitStart 246 (.splitStart 243 (.leaf ⟨236, 236, 258, 258, 279745471265⟩) (.leaf ⟨243, 243, 261, 261, 77880955409⟩)) (.splitStart 249 (.leaf ⟨246, 246, 262, 262, 77612523794⟩) (.leaf ⟨249, 249, 263, 263, 73569276193⟩))) (.splitStart 242 (.leaf ⟨240, 241, 267, 272, 81908538130⟩) (.splitStart 248 (.leaf ⟨242, 242, 268, 268, 73854488875⟩) (.leaf ⟨248, 248, 264, 264, 77596791313⟩)))) (.splitStart 251 (.leaf ⟨239, 250, 273, 278, 78133727778⟩) (.leaf ⟨251, 255, 276, 283, 146618323490⟩)))) (.splitStart 241 (.leaf ⟨220, 240, 284, 309, 147156251451⟩) (.leaf ⟨241, 254, 284, 309, 284075106851⟩))))) (.leaf ⟨136, 255, 311, 435, 288891419467⟩))

theorem join_2_14_s : Certified 2 14 false :=
  ⟨data_2_14_s, by decide +kernel⟩

private def data_2_15_s : Tree :=
(.splitStart 205 (.leaf ⟨84, 204, 257, 376, 288637629243⟩) (.splitEnd 335 (.splitEnd 295 (.splitStart 230 (.splitEnd 275 (.splitStart 214 (.leaf ⟨207, 213, 257, 270, 151468127275⟩) (.leaf ⟨214, 226, 258, 268, 284074124340⟩)) (.leaf ⟨205, 228, 275, 294, 150913372859⟩)) (.splitEnd 278 (.splitStart 239 (.splitEnd 268 (.splitEnd 258 (.leaf ⟨235, 235, 257, 257, 279745471266⟩) (.leaf ⟨236, 237, 258, 267, 82177036850⟩)) (.leaf ⟨230, 238, 268, 276, 77596865067⟩)) (.splitStart 246 (.leaf ⟨239, 243, 261, 270, 77630415377⟩) (.splitEnd 264 (.splitStart 249 (.leaf ⟨246, 246, 262, 262, 77612523794⟩) (.leaf ⟨249, 249, 263, 263, 73569276193⟩)) (.splitEnd 273 (.leaf ⟨248, 248, 264, 264, 77596791313⟩) (.leaf ⟨251, 251, 273, 273, 142021366034⟩))))) (.leaf ⟨230, 254, 278, 294, 215338848803⟩))) (.leaf ⟨205, 255, 295, 332, 253992645411⟩)) (.leaf ⟨205, 255, 335, 425, 288655915963⟩)))

theorem join_2_15_s : Certified 2 15 false :=
  ⟨data_2_15_s, by decide +kernel⟩

private def data_2_16_s : Tree :=
(.splitEnd 312 (.splitStart 180 (.leaf ⟨84, 178, 257, 311, 293186812859⟩) (.splitStart 216 (.leaf ⟨180, 215, 257, 311, 215892511523⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 269 (.leaf ⟨218, 232, 260, 266, 155193586226⟩) (.leaf ⟨216, 234, 269, 280, 150913425979⟩)) (.splitEnd 269 (.splitStart 247 (.splitStart 243 (.leaf ⟨235, 236, 257, 258, 279745471265⟩) (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 77880955409⟩) (.leaf ⟨246, 246, 262, 262, 77612523794⟩))) (.splitStart 249 (.leaf ⟨247, 248, 264, 267, 73569276194⟩) (.splitStart 254 (.leaf ⟨249, 249, 263, 263, 73569276193⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩)))) (.splitStart 250 (.leaf ⟨235, 244, 273, 282, 150913426209⟩) (.splitEnd 271 (.leaf ⟨252, 255, 269, 270, 73300840721⟩) (.splitEnd 272 (.leaf ⟨253, 253, 271, 271, 73301823762⟩) (.splitEnd 281 (.leaf ⟨250, 250, 272, 272, 73301824274⟩) (.leaf ⟨251, 251, 281, 281, 219868705090⟩))))))) (.leaf ⟨220, 253, 283, 308, 219885482804⟩)))) (.leaf ⟨141, 255, 312, 431, 765096834491⟩))

theorem join_2_16_s : Certified 2 16 false :=
  ⟨data_2_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (2 : Fin 17) ≠ b) : Certified 2 b false := by
  have hv : b.val ≠ 2 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_2_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_2_1_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_2_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_2_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_2_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_2_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_2_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_2_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_2_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_2_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_2_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_2_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_2_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_2_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_2_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_2_16_s

theorem interior : Certified 2 (nextLetter 2) true := join_2_3_i
end Tangrams.Certificate.Row2
