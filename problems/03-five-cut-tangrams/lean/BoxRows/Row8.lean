import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row8
open Tangrams.Boxes

private def data_8_0_s : Tree :=
(.splitEnd 307 (.splitStart 179 (.leaf ⟨84, 178, 257, 306, 220188097467⟩) (.splitStart 217 (.leaf ⟨179, 216, 258, 306, 219632972347⟩) (.splitEnd 282 (.splitStart 235 (.splitEnd 272 (.leaf ⟨217, 233, 257, 267, 142591865378⟩) (.leaf ⟨217, 234, 272, 280, 223927677739⟩)) (.splitEnd 267 (.splitStart 247 (.splitStart 243 (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩)) (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨246, 246, 262, 262, 77595808033⟩))) (.splitStart 252 (.leaf ⟨247, 248, 263, 264, 73317552658⟩) (.leaf ⟨252, 253, 265, 266, 77595742481⟩))) (.splitStart 251 (.splitStart 238 (.leaf ⟨236, 237, 268, 269, 142038078251⟩) (.leaf ⟨238, 248, 270, 278, 223625744690⟩)) (.splitEnd 279 (.splitStart 255 (.leaf ⟨251, 251, 267, 267, 77595808033⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩)) (.leaf ⟨252, 253, 279, 280, 78300389905⟩))))) (.splitStart 238 (.leaf ⟨217, 237, 283, 305, 155493511979⟩) (.leaf ⟨238, 255, 282, 306, 147155268386⟩))))) (.leaf ⟨132, 255, 307, 430, 297230811979⟩))

theorem join_8_0_s : Certified 8 0 false :=
  ⟨data_8_0_s, by decide +kernel⟩

private def data_8_1_s : Tree :=
(.splitStart 202 (.leaf ⟨84, 201, 257, 377, 215741707195⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 229 (.leaf ⟨202, 228, 257, 293, 219633885730⟩) (.splitEnd 272 (.splitStart 242 (.splitEnd 266 (.leaf ⟨229, 235, 257, 265, 142575080226⟩) (.leaf ⟨230, 241, 266, 271, 146853274162⟩)) (.splitEnd 264 (.splitStart 246 (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩)) (.leaf ⟨246, 247, 262, 263, 73569214738⟩)) (.splitEnd 268 (.leaf ⟨245, 248, 264, 267, 142021304850⟩) (.leaf ⟨244, 249, 268, 271, 215305232913⟩)))) (.splitStart 246 (.leaf ⟨229, 245, 272, 294, 146601620274⟩) (.splitEnd 280 (.leaf ⟨252, 255, 272, 275, 81891758353⟩) (.leaf ⟨246, 251, 280, 291, 150644855602⟩))))) (.leaf ⟨202, 255, 295, 331, 219921130418⟩)) (.leaf ⟨202, 255, 332, 427, 292917328827⟩)))

theorem join_8_1_s : Certified 8 1 false :=
  ⟨data_8_1_s, by decide +kernel⟩

private def data_8_2_s : Tree :=
(.splitEnd 310 (.splitStart 178 (.leaf ⟨84, 177, 257, 309, 220037102523⟩) (.splitStart 217 (.leaf ⟨178, 216, 258, 309, 224231895611⟩) (.splitEnd 284 (.splitStart 233 (.splitEnd 268 (.leaf ⟨217, 230, 257, 267, 82446590754⟩) (.leaf ⟨217, 232, 268, 282, 215337742939⟩)) (.splitEnd 270 (.splitStart 246 (.splitStart 242 (.leaf ⟨233, 235, 257, 259, 82178093329⟩) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩))) (.splitEnd 264 (.leaf ⟨246, 247, 262, 263, 73569214738⟩) (.splitEnd 268 (.leaf ⟨248, 248, 264, 264, 73317556498⟩) (.leaf ⟨250, 251, 268, 269, 142288752929⟩)))) (.splitStart 244 (.leaf ⟨233, 237, 274, 283, 142315950891⟩) (.splitStart 252 (.leaf ⟨244, 249, 271, 272, 146585751842⟩) (.splitEnd 276 (.leaf ⟨252, 252, 270, 270, 146332000530⟩) (.leaf ⟨253, 254, 276, 277, 142305530641⟩)))))) (.splitStart 237 (.leaf ⟨217, 236, 284, 306, 357608727227⟩) (.splitEnd 300 (.splitStart 249 (.leaf ⟨238, 242, 284, 289, 361634664731⟩) (.leaf ⟨249, 255, 287, 298, 151180685874⟩)) (.leaf ⟨237, 254, 300, 309, 146602673083⟩)))))) (.leaf ⟨130, 255, 310, 434, 224499419979⟩))

theorem join_8_2_s : Certified 8 2 false :=
  ⟨data_8_2_s, by decide +kernel⟩

private def data_8_3_s : Tree :=
(.splitEnd 308 (.splitStart 178 (.leaf ⟨84, 177, 257, 307, 219911273403⟩) (.splitStart 217 (.leaf ⟨178, 216, 258, 307, 219902325307⟩) (.splitEnd 281 (.splitStart 233 (.splitEnd 271 (.leaf ⟨217, 231, 257, 268, 151166067234⟩) (.leaf ⟨217, 232, 271, 280, 215589524283⟩)) (.splitEnd 267 (.splitStart 244 (.splitStart 242 (.leaf ⟨233, 235, 257, 259, 82178093329⟩) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩))) (.splitStart 247 (.splitEnd 266 (.leaf ⟨246, 246, 262, 262, 77595808033⟩) (.leaf ⟨244, 244, 266, 266, 73837777187⟩)) (.leaf ⟨247, 249, 263, 265, 73317552657⟩))) (.splitStart 241 (.leaf ⟨233, 240, 268, 276, 146602537746⟩) (.splitStart 251 (.leaf ⟨241, 242, 267, 280, 146603578161⟩) (.splitEnd 274 (.leaf ⟨255, 255, 269, 269, 77612519697⟩) (.splitEnd 277 (.leaf ⟨252, 252, 274, 274, 142558236963⟩) (.leaf ⟨251, 251, 277, 277, 146586870308⟩))))))) (.splitStart 238 (.leaf ⟨217, 237, 282, 307, 223911551787⟩) (.leaf ⟨238, 255, 281, 307, 215337935394⟩))))) (.leaf ⟨135, 255, 308, 435, 226361619547⟩))

theorem join_8_3_s : Certified 8 3 false :=
  ⟨data_8_3_s, by decide +kernel⟩

private def data_8_4_s : Tree :=
(.splitStart 202 (.leaf ⟨84, 201, 257, 375, 370512442299⟩) (.splitEnd 332 (.splitEnd 293 (.splitStart 229 (.splitEnd 278 (.leaf ⟨202, 227, 257, 277, 219633885731⟩) (.leaf ⟨204, 228, 278, 291, 220421890875⟩)) (.splitEnd 272 (.splitStart 242 (.splitEnd 267 (.leaf ⟨231, 235, 257, 265, 142559355666⟩) (.splitStart 240 (.leaf ⟨229, 230, 268, 269, 146636092203⟩) (.leaf ⟨240, 241, 267, 270, 73653105425⟩))) (.splitEnd 264 (.splitStart 246 (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩)) (.leaf ⟨246, 247, 262, 263, 73569214738⟩)) (.splitEnd 266 (.leaf ⟨248, 249, 264, 265, 73317552657⟩) (.splitEnd 271 (.leaf ⟨244, 244, 266, 266, 73837777187⟩) (.leaf ⟨245, 245, 271, 271, 421194502434⟩))))) (.splitStart 241 (.leaf ⟨230, 239, 274, 292, 253994545939⟩) (.splitEnd 287 (.splitEnd 274 (.leaf ⟨253, 254, 272, 273, 146853138707⟩) (.splitEnd 283 (.leaf ⟨252, 252, 274, 274, 78670532885⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩))) (.splitStart 250 (.leaf ⟨241, 242, 290, 291, 147142718027⟩) (.leaf ⟨250, 251, 287, 288, 86507196950⟩)))))) (.leaf ⟨202, 255, 293, 330, 284581716786⟩)) (.leaf ⟨202, 255, 332, 423, 220172368827⟩)))

theorem join_8_4_s : Certified 8 4 false :=
  ⟨data_8_4_s, by decide +kernel⟩

private def data_8_5_s : Tree :=
(.splitStart 203 (.leaf ⟨84, 202, 257, 371, 637085627499⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 229 (.splitEnd 272 (.leaf ⟨203, 228, 257, 271, 151166071332⟩) (.leaf ⟨206, 228, 272, 292, 151433978683⟩)) (.splitEnd 276 (.splitStart 246 (.splitEnd 261 (.splitStart 235 (.leaf ⟨233, 233, 257, 257, 73334984978⟩) (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩))) (.splitStart 234 (.leaf ⟨229, 232, 265, 272, 146869002811⟩) (.splitEnd 274 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨234, 234, 274, 274, 146869918507⟩)))) (.splitEnd 269 (.splitEnd 264 (.leaf ⟨246, 247, 262, 263, 73569214738⟩) (.leaf ⟨248, 250, 264, 268, 142021300513⟩)) (.leaf ⟨251, 255, 269, 275, 77595808033⟩))) (.splitStart 239 (.leaf ⟨229, 238, 280, 294, 288336585595⟩) (.splitEnd 289 (.splitStart 245 (.leaf ⟨239, 240, 278, 279, 215354585419⟩) (.leaf ⟨245, 254, 276, 277, 146333045265⟩)) (.leaf ⟨241, 252, 289, 292, 769640313396⟩))))) (.leaf ⟨203, 255, 295, 331, 234933666339⟩)) (.leaf ⟨203, 255, 332, 420, 288889748411⟩)))

theorem join_8_5_s : Certified 8 5 false :=
  ⟨data_8_5_s, by decide +kernel⟩

private def data_8_6_s : Tree :=
(.splitStart 201 (.leaf ⟨84, 200, 257, 377, 293462033483⟩) (.splitEnd 332 (.splitEnd 293 (.splitStart 229 (.splitEnd 275 (.leaf ⟨203, 227, 257, 274, 151169212963⟩) (.leaf ⟨201, 228, 275, 292, 223928861291⟩)) (.splitEnd 276 (.splitStart 243 (.splitEnd 268 (.splitStart 235 (.leaf ⟨231, 233, 257, 265, 81926435106⟩) (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩))) (.splitStart 238 (.leaf ⟨229, 230, 268, 269, 146869006923⟩) (.leaf ⟨238, 240, 270, 272, 73837654821⟩))) (.splitEnd 265 (.splitStart 247 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨246, 246, 262, 262, 77595808033⟩)) (.leaf ⟨247, 248, 263, 264, 73317552658⟩)) (.splitEnd 271 (.leaf ⟨249, 250, 265, 266, 142021300513⟩) (.splitStart 255 (.leaf ⟨251, 251, 275, 275, 73585992211⟩) (.residual 255 16))))) (.splitStart 240 (.leaf ⟨229, 239, 276, 292, 232501949478⟩) (.splitStart 252 (.leaf ⟨240, 248, 279, 285, 146886767155⟩) (.splitEnd 286 (.leaf ⟨252, 253, 276, 277, 211024945681⟩) (.leaf ⟨254, 255, 286, 289, 142305600315⟩)))))) (.leaf ⟨201, 255, 293, 331, 219635012403⟩)) (.leaf ⟨201, 255, 332, 427, 224466287547⟩)))

theorem join_8_6_s : Certified 8 6 false :=
  ⟨data_8_6_s, by decide +kernel⟩

private def data_8_7_s : Tree :=
(.splitEnd 309 (.splitStart 181 (.leaf ⟨84, 180, 257, 308, 219953216443⟩) (.splitStart 218 (.leaf ⟨181, 217, 257, 308, 151184912948⟩) (.splitEnd 282 (.splitStart 233 (.splitEnd 269 (.leaf ⟨220, 232, 258, 268, 142591865634⟩) (.leaf ⟨219, 230, 269, 280, 215590515499⟩)) (.splitEnd 266 (.splitStart 246 (.splitStart 242 (.leaf ⟨233, 235, 257, 259, 82178093329⟩) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩))) (.leaf ⟨246, 249, 262, 265, 73317552657⟩)) (.splitStart 241 (.leaf ⟨233, 240, 272, 281, 151163965755⟩) (.splitStart 251 (.leaf ⟨241, 242, 277, 278, 761032544539⟩) (.splitEnd 267 (.leaf ⟨252, 252, 266, 266, 77595742482⟩) (.splitStart 255 (.leaf ⟨251, 251, 267, 267, 142020251922⟩) (.leaf ⟨255, 255, 271, 271, 142288687633⟩))))))) (.leaf ⟨218, 254, 282, 308, 142326641202⟩)))) (.leaf ⟨136, 255, 309, 432, 254279955771⟩))

theorem join_8_7_s : Certified 8 7 false :=
  ⟨data_8_7_s, by decide +kernel⟩

private def data_8_9_s : Tree :=
(.splitStart 202 (.leaf ⟨84, 201, 257, 377, 297480270923⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 229 (.leaf ⟨202, 228, 257, 293, 219633885730⟩) (.splitEnd 274 (.splitStart 244 (.splitStart 235 (.leaf ⟨229, 233, 257, 270, 78150570803⟩) (.splitStart 242 (.splitEnd 266 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨240, 240, 266, 266, 215051543314⟩)) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩)))) (.splitEnd 268 (.splitEnd 264 (.leaf ⟨246, 247, 262, 263, 73569214738⟩) (.leaf ⟨245, 248, 264, 267, 142021304850⟩)) (.splitStart 250 (.leaf ⟨244, 249, 268, 269, 142559224337⟩) (.leaf ⟨250, 251, 272, 273, 146852090161⟩)))) (.splitStart 238 (.leaf ⟨229, 237, 274, 291, 228206912299⟩) (.splitStart 250 (.leaf ⟨238, 249, 282, 291, 163505582387⟩) (.splitEnd 283 (.leaf ⟨252, 253, 278, 279, 147422515474⟩) (.leaf ⟨250, 255, 283, 292, 163497455921⟩)))))) (.leaf ⟨202, 255, 294, 332, 223962420003⟩)) (.leaf ⟨202, 255, 333, 425, 568063671227⟩)))

theorem join_8_9_s : Certified 8 9 false :=
  ⟨data_8_9_s, by decide +kernel⟩

private def data_8_9_i : Tree :=
(.splitEnd 177 (.splitEnd 126 (.splitEnd 93 (.splitEnd 68 (.splitEnd 52 (.splitEnd 39 (.splitEnd 34 (.splitEnd 28 (.splitEnd 24 (.leaf ⟨1, 1, 13, 13, 73300775185⟩) (.splitStart 7 (.leaf ⟨0, 0, 24, 24, 146600563218⟩) (.residual 7 20))) (.leaf ⟨5, 8, 28, 32, 73603887394⟩)) (.splitStart 11 (.leaf ⟨0, 9, 34, 38, 73603883538⟩) (.splitStart 12 (.leaf ⟨11, 11, 35, 35, 142039196433⟩) (.splitStart 24 (.leaf ⟨12, 12, 36, 36, 146316403249⟩) (.leaf ⟨24, 24, 38, 38, 73317552401⟩))))) (.splitStart 21 (.leaf ⟨5, 17, 40, 51, 146601484594⟩) (.splitStart 29 (.splitEnd 44 (.leaf ⟨23, 23, 39, 39, 73569210641⟩) (.leaf ⟨21, 26, 44, 45, 146332066066⟩)) (.splitStart 31 (.leaf ⟨29, 30, 49, 50, 77596795170⟩) (.splitStart 32 (.leaf ⟨31, 31, 47, 47, 142021366049⟩) (.leaf ⟨32, 32, 48, 48, 142288757010⟩)))))) (.splitStart 19 (.leaf ⟨0, 18, 52, 66, 146637333298⟩) (.splitStart 34 (.splitEnd 59 (.splitStart 24 (.leaf ⟨19, 19, 53, 53, 146603184674⟩) (.leaf ⟨24, 25, 54, 57, 352760181793⟩)) (.splitStart 27 (.leaf ⟨19, 19, 67, 67, 146638250939⟩) (.leaf ⟨27, 28, 59, 60, 296925336884⟩))) (.splitStart 37 (.leaf ⟨34, 36, 62, 64, 86522339604⟩) (.splitStart 52 (.splitEnd 61 (.leaf ⟨38, 38, 54, 54, 146316271890⟩) (.leaf ⟨37, 37, 61, 61, 86773997843⟩)) (.leaf ⟨52, 53, 66, 67, 73569210657⟩)))))) (.splitStart 31 (.leaf ⟨0, 30, 68, 92, 292949271618⟩) (.splitStart 48 (.splitEnd 76 (.splitStart 44 (.splitEnd 69 (.leaf ⟨38, 38, 68, 68, 73569870866⟩) (.splitEnd 75 (.leaf ⟨39, 39, 69, 69, 279476023874⟩) (.leaf ⟨43, 43, 75, 75, 146334159539⟩))) (.splitEnd 71 (.leaf ⟨44, 44, 70, 70, 77595808434⟩) (.leaf ⟨45, 46, 71, 74, 142323307074⟩))) (.splitStart 40 (.leaf ⟨31, 33, 80, 89, 253961061163⟩) (.splitEnd 83 (.leaf ⟨42, 47, 76, 81, 150914339893⟩) (.leaf ⟨40, 41, 83, 84, 301238195259⟩)))) (.splitStart 56 (.splitEnd 80 (.splitEnd 73 (.leaf ⟨54, 54, 68, 68, 73317552402⟩) (.leaf ⟨49, 51, 73, 79, 142323298834⟩)) (.splitEnd 85 (.leaf ⟨48, 50, 80, 82, 760798589474⟩) (.leaf ⟨53, 55, 85, 91, 293703139619⟩))) (.splitStart 59 (.splitStart 57 (.leaf ⟨56, 56, 86, 86, 293703139633⟩) (.leaf ⟨57, 58, 87, 88, 155795399698⟩)) (.splitEnd 91 (.splitStart 60 (.residual 59 18) (.residual 60 18)) (.splitStart 72 (.residual 67 24) (.residual 72 20)))))))) (.splitStart 48 (.leaf ⟨0, 47, 93, 125, 215674995525⟩) (.splitStart 76 (.splitEnd 109 (.splitStart 67 (.splitEnd 103 (.leaf ⟨54, 62, 94, 96, 146603799075⟩) (.leaf ⟨53, 57, 103, 107, 215321028027⟩)) (.splitEnd 101 (.splitEnd 94 (.residual 69 24) (.leaf ⟨68, 74, 94, 100, 73317557554⟩)) (.leaf ⟨67, 72, 101, 108, 215320957467⟩))) (.leaf ⟨48, 75, 109, 125, 292898939762⟩)) (.splitStart 90 (.splitEnd 111 (.splitEnd 103 (.leaf ⟨76, 83, 97, 99, 73300840737⟩) (.splitStart 86 (.leaf ⟨78, 78, 110, 110, 142306579227⟩) (.leaf ⟨86, 87, 103, 104, 77596856609⟩))) (.leaf ⟨76, 89, 111, 123, 146584773155⟩)) (.splitStart 97 (.splitEnd 113 (.splitStart 92 (.splitStart 91 (.leaf ⟨90, 90, 106, 106, 146583659025⟩) (.leaf ⟨91, 91, 107, 107, 77880955425⟩)) (.leaf ⟨92, 93, 108, 109, 73587036449⟩)) (.splitEnd 122 (.splitStart 96 (.leaf ⟨95, 95, 113, 113, 146584707617⟩) (.leaf ⟨96, 96, 114, 114, 77881020962⟩)) (.leaf ⟨90, 93, 122, 125, 73602831147⟩))) (.splitStart 102 (.splitStart 100 (.leaf ⟨97, 98, 115, 116, 73587040546⟩) (.leaf ⟨100, 101, 118, 119, 73569276433⟩)) (.splitStart 106 (.leaf ⟨102, 103, 123, 124, 146316268065⟩) (.splitStart 109 (.leaf ⟨106, 106, 122, 122, 73317556498⟩) (.leaf ⟨109, 109, 125, 125, 142021366289⟩))))))))) (.splitStart 67 (.leaf ⟨0, 66, 126, 176, 150915599291⟩) (.splitStart 105 (.splitEnd 153 (.leaf ⟨67, 101, 126, 152, 215322145314⟩) (.leaf ⟨68, 104, 153, 174, 223912022971⟩)) (.splitStart 123 (.splitEnd 150 (.splitEnd 139 (.splitStart 112 (.splitStart 110 (.leaf ⟨105, 105, 131, 131, 78149390769⟩) (.splitStart 111 (.residual 110 16) (.residual 111 16))) (.splitEnd 135 (.leaf ⟨112, 112, 128, 128, 82159145745⟩) (.splitStart 120 (.leaf ⟨115, 115, 135, 135, 77865226514⟩) (.leaf ⟨120, 120, 138, 138, 77881086241⟩)))) (.splitStart 108 (.leaf ⟨105, 107, 143, 147, 78402228779⟩) (.splitStart 121 (.leaf ⟨108, 119, 139, 140, 142339093009⟩) (.leaf ⟨121, 122, 144, 145, 73587040785⟩)))) (.leaf ⟨108, 118, 150, 174, 284074193699⟩)) (.splitStart 133 (.splitEnd 167 (.splitEnd 153 (.splitStart 131 (.leaf ⟨130, 130, 146, 146, 211276599570⟩) (.splitStart 132 (.leaf ⟨131, 131, 147, 147, 211024941329⟩) (.residual 132 16))) (.leaf ⟨125, 129, 153, 157, 73871278626⟩)) (.leaf ⟨123, 130, 167, 176, 147157236515⟩)) (.splitEnd 166 (.splitStart 135 (.splitEnd 152 (.residual 133 16) (.splitEnd 165 (.residual 134 18) (.leaf ⟨133, 133, 165, 165, 73871401905⟩))) (.splitStart 142 (.splitEnd 164 (.residual 135 20) (.leaf ⟨136, 136, 164, 164, 211277787427⟩)) (.splitStart 149 (.residual 142 20) (.leaf ⟨149, 149, 165, 165, 77595746577⟩)))) (.splitStart 152 (.splitStart 146 (.leaf ⟨134, 140, 166, 168, 146885850145⟩) (.leaf ⟨146, 151, 169, 176, 146332062497⟩)) (.splitEnd 174 (.splitStart 153 (.leaf ⟨152, 152, 168, 168, 142289735954⟩) (.leaf ⟨153, 153, 167, 167, 142020317458⟩)) (.leaf ⟨156, 157, 174, 175, 77613572385⟩))))))))) (.splitStart 120 (.leaf ⟨3, 119, 177, 254, 288873984955⟩) (.splitStart 160 (.splitEnd 216 (.splitStart 141 (.leaf ⟨120, 139, 177, 215, 146903675570⟩) (.splitEnd 196 (.splitEnd 184 (.leaf ⟨144, 155, 177, 183, 77882069555⟩) (.leaf ⟨142, 158, 184, 195, 146601615907⟩)) (.leaf ⟨141, 159, 196, 214, 82260927019⟩))) (.leaf ⟨120, 159, 216, 256, 224062023355⟩)) (.splitEnd 232 (.splitEnd 213 (.splitStart 171 (.splitEnd 189 (.splitStart 163 (.leaf ⟨160, 162, 186, 188, 146601546274⟩) (.splitStart 165 (.leaf ⟨163, 163, 185, 185, 146601550113⟩) (.splitStart 168 (.leaf ⟨165, 165, 181, 181, 142021304849⟩) (.leaf ⟨168, 168, 182, 182, 73569214753⟩)))) (.splitEnd 204 (.splitEnd 191 (.leaf ⟨167, 167, 189, 189, 73855541794⟩) (.splitEnd 203 (.leaf ⟨169, 169, 191, 191, 73837716002⟩) (.leaf ⟨167, 167, 203, 203, 142037230379⟩))) (.leaf ⟨160, 170, 204, 210, 223641514530⟩))) (.splitStart 178 (.splitEnd 197 (.leaf ⟨174, 177, 192, 195, 73837777169⟩) (.leaf ⟨171, 174, 197, 212, 73300865570⟩)) (.splitEnd 209 (.splitStart 188 (.leaf ⟨178, 178, 196, 196, 73334337809⟩) (.leaf ⟨188, 189, 203, 204, 73837646097⟩)) (.splitStart 191 (.leaf ⟨182, 183, 210, 211, 80280097060⟩) (.splitEnd 212 (.leaf ⟨191, 191, 209, 209, 78403211537⟩) (.leaf ⟨192, 192, 212, 212, 73619677457⟩)))))) (.splitStart 185 (.leaf ⟨160, 181, 213, 231, 142391648806⟩) (.splitStart 197 (.splitEnd 222 (.splitStart 193 (.leaf ⟨188, 188, 220, 220, 73586058283⟩) (.leaf ⟨193, 194, 214, 215, 142038274849⟩)) (.leaf ⟨185, 196, 222, 230, 146600501812⟩)) (.splitEnd 220 (.leaf ⟨197, 200, 216, 219, 77595808289⟩) (.splitEnd 225 (.splitStart 205 (.leaf ⟨204, 204, 220, 220, 142038081809⟩) (.leaf ⟨205, 205, 221, 221, 146316333585⟩)) (.leaf ⟨201, 206, 225, 228, 146601550113⟩)))))) (.splitStart 197 (.leaf ⟨160, 194, 234, 256, 151184876331⟩) (.splitStart 213 (.splitEnd 242 (.splitStart 202 (.leaf ⟨197, 200, 232, 241, 150629134635⟩) (.leaf ⟨202, 211, 236, 240, 81908540178⟩)) (.leaf ⟨200, 212, 242, 254, 146617283122⟩)) (.splitEnd 250 (.splitEnd 241 (.splitStart 217 (.residual 216 16) (.splitStart 218 (.residual 217 16) (.leaf ⟨218, 218, 234, 234, 73571315985⟩))) (.splitStart 227 (.leaf ⟨219, 220, 241, 242, 142021374257⟩) (.splitStart 231 (.residual 227 20) (.leaf ⟨231, 231, 249, 249, 211276599825⟩)))) (.splitStart 216 (.leaf ⟨213, 215, 253, 256, 151181730347⟩) (.splitStart 226 (.leaf ⟨216, 225, 251, 252, 215607288355⟩) (.splitStart 232 (.leaf ⟨226, 226, 250, 250, 82461200930⟩) (.leaf ⟨232, 232, 252, 252, 150628012321⟩)))))))))))

theorem join_8_9_i : Certified 8 9 true :=
  ⟨data_8_9_i, by decide +kernel⟩

private def data_8_10_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨84, 178, 257, 308, 228513790907⟩) (.splitStart 218 (.leaf ⟨179, 217, 257, 308, 228222907058⟩) (.splitEnd 282 (.splitStart 235 (.splitEnd 269 (.splitStart 230 (.leaf ⟨220, 229, 258, 265, 82446594595⟩) (.splitEnd 267 (.leaf ⟨230, 233, 257, 266, 142575080228⟩) (.leaf ⟨231, 232, 267, 268, 146869002811⟩))) (.leaf ⟨221, 232, 269, 281, 146601615931⟩)) (.splitEnd 269 (.splitStart 247 (.splitStart 243 (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩)) (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨246, 246, 262, 262, 77595808033⟩))) (.splitStart 249 (.leaf ⟨247, 248, 263, 264, 73317552658⟩) (.leaf ⟨249, 252, 267, 268, 73569210642⟩))) (.splitStart 249 (.leaf ⟨236, 244, 270, 278, 146584773427⟩) (.splitEnd 280 (.leaf ⟨250, 251, 269, 276, 146316272177⟩) (.leaf ⟨249, 252, 280, 281, 77866344987⟩))))) (.splitStart 234 (.leaf ⟨218, 233, 282, 308, 150899737275⟩) (.leaf ⟨234, 255, 283, 305, 211042849602⟩))))) (.leaf ⟨134, 255, 309, 432, 224870417227⟩))

theorem join_8_10_s : Certified 8 10 false :=
  ⟨data_8_10_s, by decide +kernel⟩

private def data_8_11_s : Tree :=
(.splitEnd 309 (.splitStart 178 (.leaf ⟨84, 177, 257, 308, 147433700283⟩) (.splitStart 218 (.leaf ⟨178, 217, 257, 308, 155209380651⟩) (.splitEnd 282 (.splitStart 238 (.splitEnd 267 (.splitStart 227 (.leaf ⟨220, 226, 258, 266, 142592385570⟩) (.splitStart 233 (.leaf ⟨227, 231, 263, 265, 150880729890⟩) (.leaf ⟨233, 235, 257, 259, 82178093329⟩))) (.leaf ⟨218, 236, 267, 281, 219599348531⟩)) (.splitStart 245 (.splitEnd 272 (.splitEnd 261 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.splitEnd 271 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨241, 241, 271, 271, 155173720363⟩))) (.leaf ⟨238, 244, 272, 276, 159770546755⟩)) (.splitEnd 266 (.leaf ⟨246, 249, 262, 265, 73317552657⟩) (.splitEnd 273 (.leaf ⟨250, 251, 266, 267, 146315284754⟩) (.splitStart 255 (.leaf ⟨245, 245, 273, 273, 356785394242⟩) (.leaf ⟨255, 255, 277, 277, 211009286433⟩)))))) (.splitStart 234 (.leaf ⟨218, 233, 282, 308, 150914548667⟩) (.splitEnd 294 (.leaf ⟨235, 251, 282, 293, 146886765330⟩) (.leaf ⟨234, 255, 294, 306, 292630442539⟩)))))) (.leaf ⟨143, 255, 309, 429, 357618107451⟩))

theorem join_8_11_s : Certified 8 11 false :=
  ⟨data_8_11_s, by decide +kernel⟩

private def data_8_12_s : Tree :=
(.splitEnd 309 (.splitStart 180 (.leaf ⟨84, 179, 257, 308, 220171320251⟩) (.splitStart 215 (.leaf ⟨180, 214, 258, 308, 224734159419⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 268 (.splitStart 227 (.leaf ⟨217, 222, 257, 267, 142591865659⟩) (.splitEnd 265 (.leaf ⟨227, 233, 257, 263, 142591865378⟩) (.leaf ⟨228, 229, 265, 266, 150880858667⟩))) (.leaf ⟨215, 234, 268, 281, 219364340786⟩)) (.splitEnd 271 (.splitStart 246 (.splitEnd 261 (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩)) (.splitEnd 270 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨244, 244, 270, 270, 142054859059⟩))) (.leaf ⟨246, 249, 262, 269, 73317552657⟩)) (.splitStart 252 (.leaf ⟨238, 245, 271, 274, 352474829618⟩) (.leaf ⟨252, 255, 277, 282, 150879736098⟩)))) (.splitStart 237 (.leaf ⟨215, 234, 284, 305, 288371188667⟩) (.splitEnd 295 (.leaf ⟨237, 248, 283, 294, 284041687323⟩) (.leaf ⟨240, 255, 295, 308, 151450305331⟩)))))) (.leaf ⟨141, 255, 309, 431, 298051716020⟩))

theorem join_8_12_s : Certified 8 12 false :=
  ⟨data_8_12_s, by decide +kernel⟩

private def data_8_13_s : Tree :=
(.splitEnd 310 (.splitStart 181 (.leaf ⟨84, 180, 257, 309, 361905241019⟩) (.splitStart 218 (.leaf ⟨181, 217, 257, 309, 490484736562⟩) (.splitEnd 285 (.splitStart 236 (.splitEnd 267 (.splitStart 228 (.leaf ⟨220, 227, 258, 263, 219633885731⟩) (.splitEnd 265 (.leaf ⟨233, 235, 257, 259, 82178093329⟩) (.leaf ⟨228, 229, 265, 266, 150880858667⟩))) (.leaf ⟨221, 233, 267, 282, 215305302843⟩)) (.splitEnd 271 (.splitStart 246 (.splitEnd 261 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.splitEnd 268 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨238, 238, 268, 268, 142053806635⟩))) (.splitStart 248 (.leaf ⟨246, 247, 262, 263, 73569214738⟩) (.splitStart 255 (.leaf ⟨248, 248, 264, 264, 73317556498⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩)))) (.splitStart 251 (.leaf ⟨236, 240, 274, 284, 215605121867⟩) (.leaf ⟨251, 254, 271, 278, 142289735985⟩)))) (.leaf ⟨218, 255, 285, 308, 215624061764⟩)))) (.leaf ⟨137, 255, 310, 430, 357342524603⟩))

theorem join_8_13_s : Certified 8 13 false :=
  ⟨data_8_13_s, by decide +kernel⟩

private def data_8_14_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨84, 178, 257, 308, 224468384699⟩) (.splitStart 216 (.leaf ⟨179, 215, 258, 308, 219902329643⟩) (.splitEnd 281 (.splitStart 234 (.splitEnd 267 (.splitStart 227 (.leaf ⟨217, 222, 257, 260, 82446590507⟩) (.splitEnd 265 (.leaf ⟨227, 233, 257, 263, 142591865378⟩) (.leaf ⟨229, 230, 265, 266, 150880789291⟩))) (.leaf ⟨216, 232, 267, 279, 765345342259⟩)) (.splitStart 243 (.splitEnd 274 (.splitEnd 269 (.splitStart 242 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨242, 242, 260, 260, 210740785457⟩)) (.leaf ⟨234, 241, 269, 270, 142558306866⟩)) (.leaf ⟨236, 239, 274, 277, 146601550395⟩)) (.splitEnd 267 (.splitStart 247 (.splitStart 246 (.leaf ⟨243, 243, 261, 261, 81890775827⟩) (.leaf ⟨246, 246, 262, 262, 77595808033⟩)) (.leaf ⟨247, 248, 263, 264, 73317552658⟩)) (.splitStart 251 (.leaf ⟨244, 249, 267, 268, 146585817617⟩) (.leaf ⟨251, 252, 272, 273, 146333045026⟩))))) (.splitStart 240 (.leaf ⟨216, 239, 285, 305, 284310061755⟩) (.leaf ⟨240, 255, 281, 308, 146603713075⟩))))) (.leaf ⟨133, 255, 309, 435, 293454165067⟩))

theorem join_8_14_s : Certified 8 14 false :=
  ⟨data_8_14_s, by decide +kernel⟩

private def data_8_15_s : Tree :=
(.splitEnd 309 (.splitStart 178 (.leaf ⟨84, 177, 257, 308, 219928050619⟩) (.splitStart 217 (.leaf ⟨178, 216, 258, 308, 219944268580⟩) (.splitEnd 282 (.splitStart 233 (.splitEnd 268 (.leaf ⟨217, 231, 257, 267, 82446590498⟩) (.leaf ⟨217, 232, 268, 276, 146868998971⟩)) (.splitEnd 268 (.splitStart 246 (.splitStart 242 (.leaf ⟨233, 235, 257, 259, 82178093329⟩) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩))) (.leaf ⟨246, 249, 262, 265, 73317552657⟩)) (.splitStart 238 (.leaf ⟨233, 237, 275, 280, 764808336171⟩) (.splitStart 251 (.leaf ⟨238, 250, 268, 278, 146583724307⟩) (.leaf ⟨251, 253, 269, 271, 146315219217⟩))))) (.splitStart 238 (.leaf ⟨217, 237, 285, 307, 146956034747⟩) (.leaf ⟨238, 255, 282, 308, 147960504866⟩))))) (.leaf ⟨139, 255, 309, 432, 220725663563⟩))

theorem join_8_15_s : Certified 8 15 false :=
  ⟨data_8_15_s, by decide +kernel⟩

private def data_8_16_s : Tree :=
(.splitEnd 310 (.splitStart 182 (.leaf ⟨84, 181, 257, 309, 224197852091⟩) (.splitStart 218 (.leaf ⟨182, 217, 257, 309, 151182849083⟩) (.splitEnd 284 (.splitStart 235 (.splitEnd 274 (.splitEnd 263 (.leaf ⟨220, 233, 257, 260, 142591865378⟩) (.leaf ⟨221, 229, 263, 273, 146602664747⟩)) (.leaf ⟨218, 234, 274, 283, 219633824555⟩)) (.splitEnd 268 (.splitStart 245 (.splitStart 242 (.splitEnd 266 (.leaf ⟨235, 235, 259, 259, 219363225873⟩) (.leaf ⟨240, 240, 266, 266, 215051543314⟩)) (.splitStart 243 (.leaf ⟨242, 242, 260, 260, 210740785457⟩) (.leaf ⟨243, 243, 261, 261, 81890775827⟩))) (.splitEnd 264 (.leaf ⟨246, 247, 262, 263, 73569214738⟩) (.leaf ⟨245, 248, 264, 267, 142021304850⟩))) (.splitStart 242 (.leaf ⟨235, 239, 270, 276, 146601550395⟩) (.splitEnd 274 (.leaf ⟨254, 255, 268, 269, 77595808017⟩) (.leaf ⟨242, 251, 274, 283, 142559294242⟩))))) (.leaf ⟨220, 253, 284, 309, 219617108786⟩)))) (.leaf ⟨135, 255, 310, 429, 219922252987⟩))

theorem join_8_16_s : Certified 8 16 false :=
  ⟨data_8_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (8 : Fin 17) ≠ b) : Certified 8 b false := by
  have hv : b.val ≠ 8 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_8_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_8_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_8_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_8_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_8_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_8_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_8_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_8_7_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_8_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_8_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_8_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_8_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_8_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_8_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_8_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_8_16_s

theorem interior : Certified 8 (nextLetter 8) true := join_8_9_i
end Tangrams.Certificate.Row8
