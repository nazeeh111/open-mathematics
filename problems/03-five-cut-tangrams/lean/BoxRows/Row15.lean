import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row15
open Tangrams.Boxes

private def data_15_0_s : Tree :=
(.splitStart 205 (.leaf ⟨77, 204, 257, 373, 292949284027⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 230 (.splitEnd 277 (.splitStart 218 (.leaf ⟨206, 217, 259, 271, 284596254011⟩) (.splitEnd 267 (.leaf ⟨220, 229, 259, 266, 154939826755⟩) (.leaf ⟨218, 227, 267, 276, 224449997618⟩))) (.leaf ⟨205, 228, 277, 296, 288622914347⟩)) (.splitEnd 280 (.splitStart 241 (.splitEnd 263 (.splitStart 234 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨234, 235, 261, 262, 78435656225⟩)) (.splitEnd 270 (.splitStart 239 (.leaf ⟨233, 233, 263, 263, 78435656227⟩) (.leaf ⟨239, 239, 269, 269, 215069364779⟩)) (.splitStart 240 (.leaf ⟨230, 230, 274, 274, 211061719883⟩) (.leaf ⟨240, 240, 270, 270, 215069364763⟩)))) (.splitEnd 271 (.splitEnd 266 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨244, 245, 266, 267, 86454190353⟩)) (.splitStart 248 (.leaf ⟨241, 243, 271, 273, 765060190482⟩) (.splitStart 250 (.leaf ⟨248, 248, 276, 276, 73873367332⟩) (.leaf ⟨250, 255, 271, 272, 73837646370⟩))))) (.splitStart 244 (.leaf ⟨233, 239, 282, 293, 146636221227⟩) (.leaf ⟨244, 254, 280, 296, 146870055730⟩)))) (.leaf ⟨205, 255, 297, 334, 223912019035⟩)) (.leaf ⟨205, 255, 335, 425, 220173417403⟩)))

theorem join_15_0_s : Certified 15 0 false :=
  ⟨data_15_0_s, by decide +kernel⟩

private def data_15_1_s : Tree :=
(.splitStart 204 (.leaf ⟨77, 203, 257, 378, 292648334779⟩) (.splitEnd 336 (.splitEnd 296 (.splitStart 230 (.splitEnd 277 (.leaf ⟨204, 229, 259, 276, 284310053699⟩) (.leaf ⟨205, 229, 277, 294, 151181873851⟩)) (.splitEnd 275 (.splitStart 243 (.splitEnd 263 (.splitStart 234 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨234, 235, 261, 262, 78435656225⟩)) (.leaf ⟨233, 238, 263, 274, 288069194274⟩)) (.splitEnd 270 (.splitEnd 267 (.splitStart 254 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨254, 254, 266, 266, 73300775185⟩)) (.leaf ⟨249, 253, 267, 269, 73334329617⟩)) (.splitStart 248 (.leaf ⟨244, 247, 271, 272, 211545035314⟩) (.leaf ⟨248, 252, 270, 274, 81893855506⟩)))) (.splitStart 241 (.leaf ⟨230, 240, 276, 291, 146870977835⟩) (.splitEnd 285 (.splitStart 253 (.leaf ⟨241, 242, 275, 284, 82192835115⟩) (.leaf ⟨253, 255, 275, 281, 211276665361⟩)) (.leaf ⟨243, 249, 285, 295, 228206981419⟩))))) (.leaf ⟨204, 255, 296, 335, 220187488835⟩)) (.leaf ⟨204, 255, 336, 431, 359489321915⟩)))

theorem join_15_1_s : Certified 15 1 false :=
  ⟨data_15_1_s, by decide +kernel⟩

private def data_15_2_s : Tree :=
(.splitStart 200 (.leaf ⟨77, 199, 257, 375, 293201949627⟩) (.splitEnd 336 (.splitEnd 294 (.splitStart 228 (.leaf ⟨200, 227, 259, 293, 284596253746⟩) (.splitEnd 276 (.splitStart 239 (.splitEnd 261 (.leaf ⟨228, 230, 258, 260, 78133731906⟩) (.leaf ⟨233, 236, 261, 272, 146636149282⟩)) (.splitEnd 270 (.splitEnd 268 (.splitEnd 266 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.residual 248 18)) (.leaf ⟨245, 246, 268, 269, 146366599746⟩)) (.splitStart 247 (.leaf ⟨239, 244, 270, 275, 146366669858⟩) (.leaf ⟨247, 251, 271, 273, 77881156129⟩)))) (.splitStart 242 (.leaf ⟨228, 241, 276, 288, 215322082083⟩) (.splitEnd 286 (.splitStart 249 (.leaf ⟨242, 243, 280, 281, 146601620267⟩) (.leaf ⟨249, 252, 276, 285, 146333180962⟩)) (.leaf ⟨246, 255, 286, 293, 150913298994⟩))))) (.leaf ⟨200, 253, 294, 335, 219919041355⟩)) (.leaf ⟨200, 255, 336, 431, 288899185595⟩)))

theorem join_15_2_s : Certified 15 2 false :=
  ⟨data_15_2_s, by decide +kernel⟩

private def data_15_3_s : Tree :=
(.splitStart 204 (.leaf ⟨77, 203, 257, 373, 220187538875⟩) (.splitEnd 336 (.splitEnd 296 (.splitStart 229 (.leaf ⟨204, 228, 259, 294, 284310053715⟩) (.splitEnd 275 (.splitStart 243 (.splitStart 234 (.splitEnd 259 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨229, 233, 259, 263, 284593103395⟩)) (.splitEnd 266 (.leaf ⟨234, 235, 261, 262, 78435656225⟩) (.leaf ⟨236, 241, 266, 269, 82176000802⟩))) (.splitEnd 269 (.splitEnd 267 (.splitEnd 265 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨247, 247, 265, 265, 74106081857⟩)) (.leaf ⟨249, 250, 267, 268, 73837646114⟩)) (.splitStart 248 (.leaf ⟨243, 244, 273, 274, 146600444203⟩) (.splitStart 254 (.leaf ⟨248, 248, 272, 272, 146583851812⟩) (.leaf ⟨254, 255, 269, 270, 77612519697⟩))))) (.splitStart 243 (.leaf ⟨229, 242, 278, 293, 146600567899⟩) (.splitEnd 291 (.leaf ⟨245, 252, 275, 290, 146585825842⟩) (.leaf ⟨243, 255, 291, 295, 151181730347⟩))))) (.leaf ⟨204, 255, 296, 335, 215339905851⟩)) (.leaf ⟨204, 255, 336, 435, 288647527355⟩)))

theorem join_15_3_s : Certified 15 3 false :=
  ⟨data_15_3_s, by decide +kernel⟩

private def data_15_4_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 374, 765363172539⟩) (.splitEnd 334 (.splitEnd 297 (.splitStart 228 (.leaf ⟨202, 227, 259, 296, 150914348082⟩) (.splitEnd 275 (.splitStart 238 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 266 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨236, 237, 266, 271, 73855472307⟩))) (.splitEnd 270 (.splitEnd 267 (.splitEnd 265 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨247, 247, 265, 265, 74106081857⟩)) (.leaf ⟨248, 249, 267, 268, 142070583587⟩)) (.splitStart 252 (.leaf ⟨238, 244, 272, 274, 146852225457⟩) (.splitStart 253 (.leaf ⟨252, 252, 272, 272, 150628012562⟩) (.leaf ⟨253, 254, 270, 271, 150626963745⟩))))) (.splitStart 244 (.splitStart 239 (.leaf ⟨228, 232, 278, 290, 289176437547⟩) (.leaf ⟨239, 243, 277, 285, 228475417122⟩)) (.splitEnd 288 (.splitEnd 284 (.splitEnd 283 (.leaf ⟨251, 251, 275, 275, 219347489569⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩)) (.leaf ⟨245, 250, 284, 287, 160043373346⟩)) (.leaf ⟨244, 249, 288, 294, 215373523747⟩))))) (.leaf ⟨202, 255, 297, 332, 228746081603⟩)) (.leaf ⟨202, 255, 334, 426, 220204874683⟩)))

theorem join_15_4_s : Certified 15 4 false :=
  ⟨data_15_4_s, by decide +kernel⟩

private def data_15_5_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 371, 769658139835⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 228 (.leaf ⟨202, 227, 259, 294, 357341213491⟩) (.splitEnd 276 (.splitStart 241 (.splitEnd 261 (.leaf ⟨228, 230, 258, 260, 78133731906⟩) (.splitEnd 263 (.leaf ⟨234, 235, 261, 262, 78435656225⟩) (.leaf ⟨232, 233, 263, 270, 292665041699⟩))) (.splitEnd 273 (.splitEnd 269 (.splitEnd 268 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨246, 246, 268, 268, 142825558594⟩)) (.leaf ⟨244, 245, 269, 272, 142842340385⟩)) (.splitStart 251 (.leaf ⟨241, 250, 274, 275, 146586804514⟩) (.leaf ⟨251, 255, 273, 275, 146583724321⟩)))) (.splitStart 243 (.leaf ⟨229, 242, 276, 290, 151165055282⟩) (.splitEnd 288 (.leaf ⟨243, 254, 276, 283, 146618335761⟩) (.leaf ⟨244, 251, 288, 293, 146619380267⟩))))) (.leaf ⟨202, 255, 295, 331, 215590773563⟩)) (.leaf ⟨202, 255, 332, 431, 254244797371⟩)))

theorem join_15_5_s : Certified 15 5 false :=
  ⟨data_15_5_s, by decide +kernel⟩

private def data_15_6_s : Tree :=
(.splitStart 204 (.leaf ⟨77, 203, 257, 374, 220187538875⟩) (.splitEnd 334 (.splitEnd 293 (.splitStart 227 (.leaf ⟨204, 226, 259, 292, 284596253747⟩) (.splitEnd 274 (.splitStart 240 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 267 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨227, 231, 267, 273, 142877143339⟩))) (.splitStart 247 (.splitEnd 271 (.splitEnd 266 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨246, 246, 266, 266, 74122863633⟩)) (.leaf ⟨240, 241, 271, 272, 146585821483⟩)) (.splitStart 254 (.splitEnd 268 (.leaf ⟨247, 247, 265, 265, 74106081857⟩) (.leaf ⟨248, 248, 268, 268, 77598953764⟩)) (.splitStart 255 (.leaf ⟨254, 254, 270, 270, 73585988113⟩) (.residual 255 16))))) (.splitStart 241 (.leaf ⟨229, 240, 274, 291, 219618223157⟩) (.splitEnd 286 (.leaf ⟨244, 254, 275, 285, 77898854945⟩) (.leaf ⟨241, 255, 286, 290, 147156247330⟩))))) (.leaf ⟨205, 255, 293, 333, 288344912451⟩)) (.leaf ⟨204, 255, 334, 433, 224466287547⟩)))

theorem join_15_6_s : Certified 15 6 false :=
  ⟨data_15_6_s, by decide +kernel⟩

private def data_15_7_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 380, 224197292987⟩) (.splitEnd 331 (.splitEnd 294 (.splitStart 228 (.leaf ⟨203, 227, 259, 293, 284595270706⟩) (.splitEnd 277 (.splitStart 241 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 268 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨231, 232, 268, 269, 280291844660⟩))) (.splitEnd 270 (.splitEnd 266 (.splitEnd 265 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨247, 247, 265, 265, 74106081857⟩)) (.leaf ⟨244, 245, 266, 267, 86185681938⟩)) (.splitStart 248 (.leaf ⟨241, 242, 270, 271, 82176000291⟩) (.splitStart 254 (.leaf ⟨248, 248, 276, 276, 78151487780⟩) (.leaf ⟨254, 255, 271, 272, 77612520209⟩))))) (.splitStart 239 (.leaf ⟨228, 238, 278, 293, 146871173691⟩) (.splitStart 250 (.leaf ⟨239, 249, 277, 292, 146871165475⟩) (.leaf ⟨250, 254, 282, 288, 150611370530⟩))))) (.leaf ⟨203, 255, 294, 330, 292648403779⟩)) (.leaf ⟨203, 255, 331, 432, 219902884795⟩)))

theorem join_15_7_s : Certified 15 7 false :=
  ⟨data_15_7_s, by decide +kernel⟩

private def data_15_8_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 374, 224484603067⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 228 (.leaf ⟨202, 227, 259, 296, 150913365042⟩) (.splitEnd 277 (.splitStart 243 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 275 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨240, 241, 275, 276, 146350940459⟩))) (.splitEnd 271 (.splitEnd 269 (.splitEnd 268 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨248, 248, 268, 268, 73303986468⟩)) (.leaf ⟨243, 244, 269, 270, 142842340386⟩)) (.splitStart 251 (.leaf ⟨245, 250, 271, 274, 146351984930⟩) (.leaf ⟨251, 255, 273, 275, 146585755937⟩)))) (.splitStart 238 (.leaf ⟨228, 237, 281, 290, 215337808827⟩) (.splitEnd 285 (.leaf ⟨238, 252, 277, 280, 146585887250⟩) (.leaf ⟨242, 253, 285, 296, 146869985835⟩))))) (.leaf ⟨205, 255, 297, 334, 224214004523⟩)) (.leaf ⟨202, 255, 335, 425, 494799666107⟩)))

theorem join_15_8_s : Certified 15 8 false :=
  ⟨data_15_8_s, by decide +kernel⟩

private def data_15_9_s : Tree :=
(.splitStart 201 (.leaf ⟨77, 200, 257, 376, 289160778683⟩) (.splitEnd 330 (.splitEnd 294 (.splitStart 226 (.leaf ⟨201, 225, 259, 292, 150914348084⟩) (.splitEnd 275 (.splitStart 236 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.leaf ⟨226, 234, 262, 271, 284593103394⟩)) (.splitStart 246 (.splitEnd 268 (.splitEnd 267 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨237, 237, 267, 267, 211294429619⟩)) (.splitStart 245 (.leaf ⟨236, 236, 268, 268, 211294429995⟩) (.leaf ⟨245, 245, 273, 273, 142456464177⟩))) (.splitStart 248 (.leaf ⟨246, 247, 269, 272, 211545035314⟩) (.splitStart 253 (.leaf ⟨248, 248, 270, 270, 73351106852⟩) (.leaf ⟨253, 254, 266, 267, 73300775185⟩))))) (.splitStart 243 (.leaf ⟨226, 242, 280, 293, 357392720947⟩) (.splitEnd 283 (.leaf ⟨243, 251, 275, 278, 215373386273⟩) (.splitStart 248 (.leaf ⟨246, 247, 291, 292, 146601751227⟩) (.splitStart 254 (.leaf ⟨248, 248, 290, 290, 146601747131⟩) (.leaf ⟨254, 255, 283, 284, 159470924081⟩))))))) (.splitStart 230 (.leaf ⟨201, 229, 295, 329, 357645399227⟩) (.leaf ⟨230, 255, 294, 329, 215861114435⟩))) (.leaf ⟨201, 255, 330, 425, 220473310139⟩)))

theorem join_15_9_s : Certified 15 9 false :=
  ⟨data_15_9_s, by decide +kernel⟩

private def data_15_10_s : Tree :=
(.splitStart 200 (.leaf ⟨77, 199, 257, 378, 293184162747⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 229 (.leaf ⟨200, 228, 259, 295, 284310053715⟩) (.splitEnd 279 (.splitEnd 268 (.splitStart 235 (.splitStart 233 (.leaf ⟨229, 230, 258, 259, 142558241346⟩) (.leaf ⟨233, 234, 262, 263, 78435656226⟩)) (.splitStart 247 (.splitStart 243 (.leaf ⟨235, 235, 261, 261, 78167220769⟩) (.leaf ⟨243, 243, 257, 257, 77612519697⟩)) (.splitStart 248 (.leaf ⟨247, 247, 267, 267, 74106081857⟩) (.residual 248 18)))) (.splitStart 239 (.leaf ⟨231, 236, 272, 278, 215323255595⟩) (.leaf ⟨239, 246, 268, 276, 146349888066⟩))) (.leaf ⟨230, 255, 279, 293, 146585821763⟩))) (.leaf ⟨200, 255, 296, 333, 223930032715⟩)) (.leaf ⟨200, 255, 334, 431, 301508311995⟩)))

theorem join_15_10_s : Certified 15 10 false :=
  ⟨data_15_10_s, by decide +kernel⟩

private def data_15_11_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 377, 224197358523⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 230 (.splitEnd 276 (.leaf ⟨203, 229, 259, 275, 284310053699⟩) (.leaf ⟨207, 229, 276, 295, 215590052923⟩)) (.splitEnd 277 (.splitStart 245 (.splitEnd 263 (.splitStart 235 (.splitStart 234 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨234, 234, 262, 262, 78435656226⟩)) (.splitStart 243 (.leaf ⟨235, 235, 261, 261, 78167220769⟩) (.leaf ⟨243, 243, 257, 257, 77612519697⟩))) (.splitEnd 273 (.leaf ⟨233, 236, 263, 272, 146636149282⟩) (.leaf ⟨237, 240, 273, 276, 146603647515⟩))) (.splitStart 250 (.splitEnd 267 (.splitStart 247 (.leaf ⟨246, 246, 266, 266, 74122863633⟩) (.leaf ⟨247, 247, 265, 265, 74106081857⟩)) (.splitStart 249 (.leaf ⟨245, 245, 267, 267, 86454190353⟩) (.leaf ⟨249, 249, 271, 271, 77883056675⟩))) (.splitEnd 273 (.leaf ⟨250, 251, 269, 270, 146584707617⟩) (.splitStart 254 (.leaf ⟨253, 253, 273, 273, 142306644498⟩) (.leaf ⟨254, 254, 274, 274, 210757628194⟩))))) (.splitStart 242 (.leaf ⟨230, 241, 277, 292, 215321129282⟩) (.splitEnd 282 (.splitStart 248 (.leaf ⟨242, 243, 278, 279, 288335479339⟩) (.leaf ⟨248, 255, 277, 280, 77865296674⟩)) (.leaf ⟨244, 247, 282, 295, 151165019057⟩))))) (.leaf ⟨203, 255, 296, 334, 228759614019⟩)) (.leaf ⟨203, 255, 335, 429, 361654631355⟩)))

theorem join_15_11_s : Certified 15 11 false :=
  ⟨data_15_11_s, by decide +kernel⟩

private def data_15_12_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 381, 220187612347⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 228 (.splitEnd 274 (.leaf ⟨203, 227, 259, 273, 284596253746⟩) (.leaf ⟨202, 227, 274, 292, 147172046139⟩)) (.splitEnd 277 (.splitStart 237 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 270 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨231, 236, 270, 275, 211596555570⟩))) (.splitEnd 271 (.splitEnd 268 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.splitStart 248 (.leaf ⟨247, 247, 269, 269, 77647123009⟩) (.leaf ⟨248, 248, 268, 268, 73303986468⟩))) (.splitStart 242 (.leaf ⟨237, 240, 271, 274, 150644855323⟩) (.splitStart 253 (.leaf ⟨242, 242, 276, 276, 284040634907⟩) (.leaf ⟨253, 254, 271, 272, 77595742497⟩))))) (.splitStart 239 (.leaf ⟨228, 238, 282, 294, 220421440059⟩) (.splitEnd 280 (.splitStart 251 (.leaf ⟨241, 250, 277, 278, 284040634914⟩) (.leaf ⟨251, 255, 277, 279, 81908601378⟩)) (.splitEnd 283 (.leaf ⟨244, 252, 280, 282, 146869994018⟩) (.leaf ⟨239, 253, 283, 295, 288402580273⟩)))))) (.leaf ⟨202, 255, 296, 333, 361903825475⟩)) (.leaf ⟨202, 255, 334, 431, 215347870651⟩)))

theorem join_15_12_s : Certified 15 12 false :=
  ⟨data_15_12_s, by decide +kernel⟩

private def data_15_13_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 375, 232789324731⟩) (.splitEnd 332 (.splitEnd 294 (.splitStart 228 (.leaf ⟨203, 227, 259, 293, 150914348082⟩) (.splitEnd 276 (.splitStart 235 (.splitEnd 262 (.leaf ⟨228, 230, 258, 260, 78133731906⟩) (.splitEnd 267 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨231, 232, 267, 272, 292664058660⟩))) (.splitStart 242 (.splitEnd 269 (.splitEnd 268 (.leaf ⟨235, 235, 261, 261, 78167220769⟩) (.leaf ⟨240, 240, 268, 268, 146349826587⟩)) (.leaf ⟨239, 241, 269, 275, 150879748658⟩)) (.splitEnd 270 (.splitStart 255 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨255, 255, 269, 269, 73569210641⟩)) (.leaf ⟨242, 245, 270, 273, 215588414497⟩)))) (.splitStart 244 (.leaf ⟨228, 243, 276, 290, 215591691299⟩) (.splitEnd 285 (.splitStart 252 (.leaf ⟨244, 251, 277, 278, 146601681441⟩) (.splitEnd 284 (.leaf ⟨252, 252, 276, 276, 146584769058⟩) (.leaf ⟨254, 254, 284, 284, 215330394402⟩))) (.leaf ⟨247, 255, 285, 293, 215322079811⟩))))) (.leaf ⟨203, 254, 294, 331, 219886596948⟩)) (.leaf ⟨203, 255, 332, 431, 288907574203⟩)))

theorem join_15_13_s : Certified 15 13 false :=
  ⟨data_15_13_s, by decide +kernel⟩

private def data_15_14_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 379, 293202183355⟩) (.splitEnd 331 (.splitEnd 294 (.splitStart 226 (.splitEnd 277 (.leaf ⟨202, 225, 259, 276, 150914348084⟩) (.leaf ⟨203, 225, 277, 293, 223913259963⟩)) (.splitEnd 273 (.splitStart 236 (.splitStart 230 (.leaf ⟨226, 229, 259, 266, 155443143235⟩) (.splitStart 234 (.splitEnd 263 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨233, 233, 263, 263, 78435656227⟩)) (.leaf ⟨234, 235, 261, 262, 78435656225⟩))) (.splitStart 248 (.splitEnd 268 (.splitEnd 267 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨247, 247, 267, 267, 74106081857⟩)) (.leaf ⟨236, 244, 268, 272, 142574953521⟩)) (.splitEnd 270 (.splitEnd 269 (.residual 248 18) (.leaf ⟨249, 249, 269, 269, 73837646115⟩)) (.leaf ⟨250, 251, 270, 271, 73569210657⟩)))) (.splitStart 240 (.leaf ⟨231, 239, 275, 293, 155193618738⟩) (.splitStart 252 (.leaf ⟨240, 245, 273, 283, 215337738804⟩) (.leaf ⟨252, 255, 282, 287, 146635100706⟩))))) (.leaf ⟨202, 255, 294, 330, 284613165635⟩)) (.leaf ⟨202, 255, 331, 435, 288371751867⟩)))

theorem join_15_14_s : Certified 15 14 false :=
  ⟨data_15_14_s, by decide +kernel⟩

private def data_15_16_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 376, 292917101755⟩) (.splitEnd 335 (.splitEnd 296 (.splitStart 228 (.leaf ⟨202, 227, 259, 295, 150914348082⟩) (.splitEnd 275 (.splitStart 238 (.splitEnd 262 (.splitStart 230 (.leaf ⟨228, 229, 259, 260, 78133731907⟩) (.splitStart 235 (.leaf ⟨230, 230, 258, 258, 142574953026⟩) (.leaf ⟨235, 235, 261, 261, 78167220769⟩))) (.splitEnd 267 (.leaf ⟨233, 234, 262, 263, 78435656226⟩) (.leaf ⟨228, 237, 267, 274, 87009993251⟩))) (.splitStart 252 (.splitEnd 269 (.splitEnd 268 (.leaf ⟨243, 243, 257, 257, 77612519697⟩) (.leaf ⟨238, 238, 268, 268, 211294429618⟩)) (.leaf ⟨240, 241, 269, 270, 215304319266⟩)) (.splitStart 254 (.leaf ⟨252, 253, 267, 268, 73301823762⟩) (.splitEnd 269 (.leaf ⟨254, 254, 266, 266, 73300775185⟩) (.leaf ⟨255, 255, 269, 269, 73300840721⟩))))) (.splitStart 239 (.leaf ⟨228, 235, 275, 293, 215574913851⟩) (.leaf ⟨239, 251, 277, 295, 215590454050⟩)))) (.leaf ⟨202, 255, 296, 334, 228475483195⟩)) (.leaf ⟨202, 255, 335, 427, 220508961723⟩)))

theorem join_15_16_s : Certified 15 16 false :=
  ⟨data_15_16_s, by decide +kernel⟩

private def data_15_16_i : Tree :=
(.splitStart 79 (.splitEnd 135 (.splitEnd 90 (.splitStart 25 (.splitEnd 57 (.splitEnd 40 (.splitEnd 31 (.splitEnd 21 (.leaf ⟨0, 2, 18, 20, 210757554449⟩) (.splitEnd 28 (.leaf ⟨3, 3, 21, 21, 150611300625⟩) (.leaf ⟨7, 8, 28, 29, 77865300258⟩))) (.splitStart 12 (.splitStart 5 (.leaf ⟨0, 0, 32, 32, 142038213179⟩) (.leaf ⟨5, 9, 37, 39, 283773116978⟩)) (.splitEnd 32 (.leaf ⟨17, 17, 31, 31, 73301823762⟩) (.splitStart 18 (.leaf ⟨12, 12, 38, 38, 146584838690⟩) (.leaf ⟨18, 18, 32, 32, 73300840722⟩))))) (.splitStart 14 (.leaf ⟨0, 10, 41, 54, 155174711844⟩) (.splitEnd 47 (.leaf ⟨14, 19, 40, 46, 150879736354⟩) (.leaf ⟨16, 23, 47, 50, 146868867602⟩)))) (.leaf ⟨0, 24, 57, 89, 219918050338⟩)) (.splitStart 41 (.splitEnd 67 (.splitEnd 53 (.splitEnd 47 (.splitStart 26 (.leaf ⟨25, 25, 43, 43, 73301823777⟩) (.splitStart 32 (.leaf ⟨26, 26, 44, 44, 142020317458⟩) (.leaf ⟨32, 32, 46, 46, 142288687633⟩))) (.splitEnd 51 (.residual 31 16) (.leaf ⟨28, 29, 51, 52, 142306578721⟩))) (.splitStart 36 (.splitStart 26 (.leaf ⟨25, 25, 65, 65, 150897564459⟩) (.splitStart 35 (.leaf ⟨26, 26, 64, 64, 150896587051⟩) (.leaf ⟨35, 35, 55, 55, 77897797921⟩))) (.splitEnd 57 (.splitStart 39 (.leaf ⟨36, 36, 56, 56, 210757693714⟩) (.leaf ⟨39, 39, 53, 53, 73317617953⟩)) (.splitEnd 66 (.leaf ⟨37, 37, 57, 57, 210740785938⟩) (.leaf ⟨40, 40, 66, 66, 210758611251⟩))))) (.splitEnd 75 (.leaf ⟨27, 39, 67, 74, 215337804593⟩) (.leaf ⟨25, 40, 75, 88, 215589532467⟩))) (.splitStart 53 (.splitEnd 76 (.splitEnd 65 (.splitStart 44 (.leaf ⟨42, 42, 62, 62, 73334337841⟩) (.splitStart 45 (.residual 44 20) (.residual 45 18))) (.splitEnd 68 (.leaf ⟨43, 43, 65, 65, 219330843411⟩) (.splitEnd 75 (.leaf ⟨52, 52, 68, 68, 73569276194⟩) (.leaf ⟨47, 47, 75, 75, 151180616467⟩)))) (.leaf ⟨41, 50, 76, 89, 146619437618⟩)) (.splitEnd 84 (.splitEnd 81 (.splitEnd 70 (.leaf ⟨53, 53, 67, 67, 73300840722⟩) (.leaf ⟨55, 56, 70, 71, 142305464593⟩)) (.splitStart 62 (.leaf ⟨61, 61, 81, 81, 77613638178⟩) (.splitStart 65 (.leaf ⟨62, 62, 82, 82, 142290788914⟩) (.leaf ⟨65, 65, 83, 83, 73317622050⟩)))) (.splitStart 66 (.leaf ⟨53, 56, 84, 87, 142289805867⟩) (.splitStart 70 (.leaf ⟨66, 67, 87, 88, 142289740306⟩) (.leaf ⟨70, 71, 84, 85, 142020317457⟩))))))) (.splitStart 39 (.leaf ⟨0, 38, 90, 134, 219902260411⟩) (.splitEnd 113 (.splitStart 60 (.leaf ⟨39, 59, 91, 110, 219617042995⟩) (.splitEnd 103 (.splitStart 70 (.leaf ⟨60, 69, 90, 99, 142558175778⟩) (.splitStart 71 (.leaf ⟨70, 70, 100, 100, 73839812923⟩) (.splitStart 78 (.leaf ⟨71, 71, 101, 101, 73334465083⟩) (.leaf ⟨78, 78, 96, 96, 73335444242⟩)))) (.leaf ⟨66, 77, 103, 112, 146602603041⟩))) (.leaf ⟨42, 78, 113, 134, 765076906786⟩)))) (.leaf ⟨0, 78, 135, 249, 421799478459⟩)) (.splitStart 128 (.splitEnd 189 (.splitEnd 153 (.splitEnd 135 (.splitEnd 123 (.splitEnd 116 (.splitEnd 106 (.splitStart 84 (.leaf ⟨79, 79, 97, 97, 73336427281⟩) (.leaf ⟨84, 85, 100, 101, 77595808033⟩)) (.leaf ⟨86, 88, 106, 108, 73300844849⟩)) (.splitStart 92 (.leaf ⟨82, 85, 117, 119, 151163834923⟩) (.splitStart 101 (.leaf ⟨92, 93, 121, 122, 760763978274⟩) (.leaf ⟨101, 102, 116, 117, 73301823761⟩)))) (.splitStart 97 (.splitStart 90 (.leaf ⟨79, 81, 125, 133, 163790856747⟩) (.leaf ⟨90, 96, 123, 132, 143128596770⟩)) (.splitStart 109 (.splitEnd 133 (.leaf ⟨103, 103, 127, 127, 78686589201⟩) (.leaf ⟨97, 98, 133, 134, 283755553458⟩)) (.splitStart 111 (.leaf ⟨109, 110, 130, 131, 77596926483⟩) (.leaf ⟨111, 112, 128, 129, 142038082065⟩))))) (.splitStart 107 (.splitStart 90 (.leaf ⟨80, 89, 135, 152, 155191747259⟩) (.leaf ⟨90, 105, 137, 148, 146618262195⟩)) (.splitStart 119 (.leaf ⟨107, 118, 140, 151, 142054924579⟩) (.splitEnd 145 (.leaf ⟨119, 121, 135, 137, 73301823761⟩) (.leaf ⟨122, 126, 145, 152, 142020318241⟩))))) (.splitStart 102 (.leaf ⟨79, 101, 156, 187, 151166008251⟩) (.splitEnd 169 (.leaf ⟨102, 127, 153, 168, 215321027108⟩) (.leaf ⟨102, 124, 169, 188, 289140779819⟩)))) (.leaf ⟨79, 127, 189, 256, 224232881083⟩)) (.splitEnd 222 (.splitEnd 197 (.splitEnd 180 (.splitEnd 165 (.splitEnd 157 (.splitEnd 154 (.splitStart 129 (.leaf ⟨128, 128, 140, 140, 73300775185⟩) (.leaf ⟨129, 130, 141, 142, 73300775185⟩)) (.splitStart 138 (.leaf ⟨128, 128, 154, 154, 77763518770⟩) (.leaf ⟨138, 140, 154, 156, 142037033233⟩))) (.splitStart 139 (.leaf ⟨129, 136, 158, 164, 78150443537⟩) (.leaf ⟨139, 142, 157, 159, 73569276193⟩))) (.splitStart 144 (.splitStart 135 (.leaf ⟨131, 133, 165, 167, 215319917115⟩) (.leaf ⟨135, 143, 171, 175, 151700710178⟩)) (.splitEnd 176 (.splitStart 150 (.leaf ⟨146, 146, 174, 174, 73352155428⟩) (.leaf ⟨150, 151, 169, 170, 73303986449⟩)) (.leaf ⟨144, 148, 176, 179, 348766933282⟩)))) (.splitStart 154 (.splitStart 138 (.leaf ⟨128, 134, 180, 196, 147440417595⟩) (.splitEnd 184 (.leaf ⟨139, 153, 180, 183, 147187778065⟩) (.leaf ⟨138, 149, 184, 196, 150898745899⟩))) (.splitStart 160 (.splitEnd 189 (.leaf ⟨154, 157, 180, 184, 146584965412⟩) (.leaf ⟨154, 159, 189, 196, 215321026859⟩)) (.splitStart 165 (.leaf ⟨160, 162, 188, 194, 146584707602⟩) (.splitStart 168 (.leaf ⟨165, 166, 182, 185, 73587040530⟩) (.splitStart 180 (.leaf ⟨168, 168, 190, 190, 142289736209⟩) (.leaf ⟨180, 180, 196, 196, 73570324770⟩))))))) (.splitStart 168 (.leaf ⟨132, 166, 197, 221, 146869989956⟩) (.splitStart 181 (.leaf ⟨168, 179, 203, 220, 215053640226⟩) (.splitEnd 213 (.splitStart 185 (.splitStart 182 (.leaf ⟨181, 181, 199, 199, 73317622050⟩) (.leaf ⟨182, 183, 197, 198, 73317617938⟩)) (.splitStart 192 (.leaf ⟨185, 185, 201, 201, 215034695985⟩) (.splitStart 200 (.leaf ⟨192, 192, 206, 206, 73317556497⟩) (.leaf ⟨200, 200, 212, 212, 73300775185⟩)))) (.splitStart 199 (.splitStart 186 (.leaf ⟨181, 185, 213, 221, 155458806306⟩) (.leaf ⟨186, 190, 218, 220, 279780135186⟩)) (.splitEnd 215 (.leaf ⟨201, 202, 213, 214, 73300775185⟩) (.splitEnd 216 (.leaf ⟨203, 203, 215, 215, 73300775185⟩) (.splitStart 204 (.leaf ⟨199, 199, 221, 221, 82175922738⟩) (.leaf ⟨204, 204, 216, 216, 73300775185⟩))))))))) (.splitStart 172 (.leaf ⟨128, 171, 222, 256, 219920147131⟩) (.splitStart 197 (.splitEnd 235 (.splitStart 183 (.leaf ⟨175, 182, 222, 233, 219632906795⟩) (.splitStart 189 (.leaf ⟨183, 185, 227, 229, 146610922571⟩) (.splitEnd 224 (.splitStart 196 (.leaf ⟨189, 189, 223, 223, 146618454603⟩) (.leaf ⟨196, 196, 222, 222, 77630542404⟩)) (.leaf ⟨192, 194, 224, 234, 146584846619⟩)))) (.leaf ⟨172, 196, 235, 256, 219634873163⟩)) (.splitStart 216 (.splitEnd 232 (.splitStart 205 (.leaf ⟨197, 201, 227, 230, 77614747939⟩) (.splitStart 209 (.leaf ⟨205, 206, 224, 225, 77612589329⟩) (.leaf ⟨209, 213, 229, 231, 73838698785⟩))) (.splitEnd 240 (.leaf ⟨207, 211, 232, 239, 73587040547⟩) (.leaf ⟨199, 214, 240, 254, 146871095826⟩))) (.splitStart 222 (.splitEnd 250 (.splitStart 220 (.leaf ⟨217, 217, 241, 241, 211277717778⟩) (.leaf ⟨220, 221, 244, 245, 146617340450⟩)) (.leaf ⟨216, 219, 250, 255, 150897566385⟩)) (.splitStart 237 (.splitStart 223 (.leaf ⟨222, 222, 246, 246, 73602896402⟩) (.leaf ⟨223, 226, 247, 248, 77897740594⟩)) (.splitStart 241 (.splitStart 238 (.leaf ⟨237, 237, 253, 253, 73302937875⟩) (.leaf ⟨238, 238, 252, 252, 73317617938⟩)) (.leaf ⟨241, 242, 255, 256, 142288687377⟩))))))))))

theorem join_15_16_i : Certified 15 16 true :=
  ⟨data_15_16_i, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (15 : Fin 17) ≠ b) : Certified 15 b false := by
  have hv : b.val ≠ 15 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_15_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_15_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_15_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_15_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_15_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_15_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_15_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_15_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_15_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_15_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_15_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_15_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_15_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_15_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_15_14_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_15_16_s

theorem interior : Certified 15 (nextLetter 15) true := join_15_16_i
end Tangrams.Certificate.Row15
