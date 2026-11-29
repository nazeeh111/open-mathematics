import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row13
open Tangrams.Boxes

private def data_13_0_s : Tree :=
(.splitStart 201 (.leaf ⟨85, 200, 257, 379, 151452857275⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 226 (.leaf ⟨201, 225, 257, 294, 219902325538⟩) (.splitEnd 277 (.splitStart 240 (.splitEnd 271 (.splitStart 235 (.leaf ⟨226, 232, 258, 260, 146871165474⟩) (.leaf ⟨235, 239, 265, 269, 73302942129⟩)) (.leaf ⟨230, 237, 271, 276, 223660350226⟩)) (.splitStart 246 (.leaf ⟨240, 245, 262, 267, 82160193826⟩) (.splitStart 252 (.splitEnd 268 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨246, 246, 268, 268, 77865226514⟩)) (.leaf ⟨252, 253, 264, 265, 73300775185⟩)))) (.splitStart 244 (.leaf ⟨226, 241, 277, 292, 253993558835⟩) (.splitEnd 282 (.splitStart 252 (.leaf ⟨244, 251, 277, 280, 215339840274⟩) (.leaf ⟨252, 253, 278, 279, 215339831857⟩)) (.leaf ⟨246, 250, 282, 294, 215338918690⟩))))) (.leaf ⟨201, 255, 295, 331, 219901277003⟩)) (.leaf ⟨201, 255, 332, 422, 219888204731⟩)))

theorem join_13_0_s : Certified 13 0 false :=
  ⟨data_13_0_s, by decide +kernel⟩

private def data_13_1_s : Tree :=
(.splitEnd 311 (.splitStart 181 (.leaf ⟨85, 180, 257, 310, 357358615483⟩) (.splitStart 218 (.leaf ⟨181, 215, 257, 310, 219901281323⟩) (.splitEnd 282 (.splitStart 239 (.splitEnd 270 (.splitEnd 264 (.leaf ⟨223, 232, 258, 263, 146871165474⟩) (.leaf ⟨222, 229, 264, 269, 146601616203⟩)) (.leaf ⟨220, 238, 270, 278, 78150640450⟩)) (.splitEnd 271 (.splitStart 249 (.splitStart 247 (.leaf ⟨240, 241, 262, 263, 142288691746⟩) (.splitEnd 268 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨248, 248, 268, 268, 142020256049⟩))) (.leaf ⟨249, 252, 264, 267, 73300775201⟩)) (.splitStart 249 (.leaf ⟨239, 244, 271, 280, 146334164003⟩) (.leaf ⟨249, 255, 273, 281, 279744483857⟩)))) (.leaf ⟨218, 253, 282, 310, 284091884082⟩)))) (.leaf ⟨140, 255, 311, 430, 224215254203⟩))

theorem join_13_1_s : Certified 13 1 false :=
  ⟨data_13_1_s, by decide +kernel⟩

private def data_13_2_s : Tree :=
(.splitStart 203 (.leaf ⟨85, 202, 257, 370, 219922318523⟩) (.splitEnd 332 (.splitEnd 296 (.splitStart 230 (.splitEnd 279 (.leaf ⟨204, 229, 257, 277, 150914343715⟩) (.leaf ⟨203, 229, 279, 295, 224197239739⟩)) (.splitEnd 276 (.splitStart 243 (.splitEnd 266 (.splitStart 240 (.leaf ⟨232, 232, 258, 258, 146333049378⟩) (.leaf ⟨240, 241, 262, 263, 142288691746⟩)) (.leaf ⟨230, 242, 266, 275, 77882077746⟩)) (.splitEnd 270 (.splitEnd 265 (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitStart 251 (.leaf ⟨245, 245, 269, 269, 146333110562⟩) (.leaf ⟨251, 251, 265, 265, 73300775441⟩))) (.leaf ⟨243, 248, 270, 274, 142323298577⟩))) (.splitStart 237 (.leaf ⟨230, 236, 277, 294, 150913557291⟩) (.splitEnd 287 (.splitStart 254 (.leaf ⟨238, 253, 276, 277, 215589396802⟩) (.leaf ⟨254, 255, 278, 279, 283771023892⟩)) (.leaf ⟨237, 251, 287, 295, 490468422243⟩))))) (.leaf ⟨203, 255, 296, 331, 219910718245⟩)) (.leaf ⟨203, 255, 332, 421, 224214629307⟩)))

theorem join_13_2_s : Certified 13 2 false :=
  ⟨data_13_2_s, by decide +kernel⟩

private def data_13_3_s : Tree :=
(.splitEnd 311 (.splitStart 180 (.leaf ⟨85, 179, 257, 310, 146896829371⟩) (.splitStart 219 (.leaf ⟨180, 218, 257, 310, 151182914482⟩) (.splitEnd 284 (.splitStart 232 (.leaf ⟨219, 231, 260, 283, 146871165730⟩) (.splitEnd 269 (.splitStart 243 (.splitStart 240 (.leaf ⟨232, 232, 258, 258, 146333049378⟩) (.leaf ⟨240, 241, 262, 263, 142288691746⟩)) (.splitStart 248 (.splitStart 247 (.leaf ⟨243, 243, 265, 265, 215051473442⟩) (.leaf ⟨247, 247, 261, 261, 73569210642⟩)) (.splitStart 252 (.leaf ⟨248, 248, 266, 266, 73569210641⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)))) (.splitStart 245 (.leaf ⟨232, 244, 269, 283, 146333115171⟩) (.splitEnd 276 (.leaf ⟨250, 251, 270, 271, 146315223314⟩) (.leaf ⟨245, 246, 276, 277, 146334163499⟩))))) (.leaf ⟨220, 254, 284, 310, 215338918450⟩)))) (.leaf ⟨140, 255, 311, 428, 225287816635⟩))

theorem join_13_3_s : Certified 13 3 false :=
  ⟨data_13_3_s, by decide +kernel⟩

private def data_13_4_s : Tree :=
(.splitEnd 310 (.splitStart 181 (.leaf ⟨85, 180, 257, 309, 224214629307⟩) (.splitStart 219 (.leaf ⟨181, 218, 257, 309, 151181800507⟩) (.splitEnd 286 (.splitStart 238 (.splitEnd 270 (.leaf ⟨221, 232, 258, 269, 146871161394⟩) (.leaf ⟨220, 237, 270, 283, 765077893682⟩)) (.splitEnd 271 (.splitStart 248 (.splitStart 243 (.leaf ⟨240, 241, 262, 263, 142288691746⟩) (.splitStart 247 (.leaf ⟨243, 243, 265, 265, 215051473442⟩) (.leaf ⟨247, 247, 261, 261, 73569210642⟩))) (.splitEnd 269 (.splitStart 252 (.leaf ⟨248, 248, 266, 266, 73569210641⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.leaf ⟨250, 251, 269, 270, 142020317457⟩))) (.splitStart 249 (.leaf ⟨238, 246, 272, 277, 280012857874⟩) (.splitEnd 278 (.leaf ⟨249, 253, 271, 273, 146583654929⟩) (.leaf ⟨254, 255, 278, 279, 210778525970⟩))))) (.splitStart 238 (.leaf ⟨219, 235, 286, 309, 285132268475⟩) (.splitEnd 301 (.leaf ⟨240, 253, 287, 300, 150931706658⟩) (.leaf ⟨238, 255, 301, 309, 146869994683⟩)))))) (.leaf ⟨141, 255, 310, 431, 297212857163⟩))

theorem join_13_4_s : Certified 13 4 false :=
  ⟨data_13_4_s, by decide +kernel⟩

private def data_13_5_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨85, 178, 257, 308, 220204874683⟩) (.splitStart 217 (.leaf ⟨179, 216, 257, 308, 151198581547⟩) (.splitEnd 286 (.splitStart 236 (.splitEnd 270 (.leaf ⟨219, 232, 258, 269, 215338979890⟩) (.leaf ⟨217, 235, 270, 285, 215338852907⟩)) (.splitEnd 271 (.splitStart 247 (.splitEnd 268 (.leaf ⟨240, 241, 262, 263, 142288691746⟩) (.leaf ⟨242, 245, 268, 269, 279461503282⟩)) (.splitEnd 265 (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitEnd 270 (.leaf ⟨251, 251, 265, 265, 73300775441⟩) (.leaf ⟨254, 254, 270, 270, 81890709779⟩)))) (.splitStart 249 (.leaf ⟨236, 244, 272, 284, 150897631795⟩) (.splitEnd 278 (.splitEnd 277 (.leaf ⟨253, 253, 271, 271, 74106081556⟩) (.leaf ⟨249, 249, 277, 277, 148999586081⟩)) (.leaf ⟨250, 255, 278, 285, 146601619987⟩))))) (.splitStart 235 (.leaf ⟨217, 234, 286, 308, 149035295419⟩) (.splitEnd 299 (.leaf ⟨243, 255, 287, 297, 146601587235⟩) (.leaf ⟨235, 253, 299, 308, 146620492603⟩)))))) (.leaf ⟨141, 255, 309, 430, 426597627323⟩))

theorem join_13_5_s : Certified 13 5 false :=
  ⟨data_13_5_s, by decide +kernel⟩

private def data_13_6_s : Tree :=
(.splitEnd 308 (.splitStart 181 (.leaf ⟨85, 180, 257, 307, 219919662011⟩) (.splitStart 221 (.leaf ⟨181, 220, 257, 307, 151434580530⟩) (.splitEnd 282 (.splitStart 235 (.splitEnd 269 (.leaf ⟨221, 232, 258, 268, 146871161394⟩) (.leaf ⟨223, 234, 269, 281, 215054688827⟩)) (.splitStart 245 (.splitEnd 271 (.leaf ⟨240, 243, 262, 266, 150626964002⟩) (.leaf ⟨235, 244, 271, 279, 219599348515⟩)) (.splitEnd 273 (.splitEnd 269 (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitStart 251 (.leaf ⟨250, 250, 270, 270, 215034708241⟩) (.leaf ⟨251, 251, 269, 269, 210739729425⟩))) (.splitStart 254 (.splitStart 253 (.leaf ⟨245, 245, 275, 275, 78034112803⟩) (.leaf ⟨253, 253, 277, 277, 77899895076⟩)) (.splitEnd 278 (.residual 255 18) (.residual 254 24)))))) (.splitStart 241 (.leaf ⟨221, 240, 282, 307, 219917919291⟩) (.leaf ⟨241, 255, 282, 305, 155208392995⟩))))) (.leaf ⟨132, 255, 308, 431, 297735050587⟩))

theorem join_13_6_s : Certified 13 6 false :=
  ⟨data_13_6_s, by decide +kernel⟩

private def data_13_7_s : Tree :=
(.splitEnd 310 (.splitStart 180 (.leaf ⟨85, 179, 257, 309, 220188097467⟩) (.splitStart 217 (.leaf ⟨180, 216, 257, 309, 151198581547⟩) (.splitEnd 285 (.splitStart 233 (.splitEnd 273 (.splitEnd 265 (.leaf ⟨222, 232, 258, 264, 146871161394⟩) (.leaf ⟨219, 228, 265, 272, 142306581275⟩)) (.leaf ⟨217, 232, 273, 283, 760781874235⟩)) (.splitEnd 268 (.splitStart 244 (.leaf ⟨240, 243, 262, 265, 215051473442⟩) (.splitStart 247 (.leaf ⟨244, 245, 266, 267, 82160193826⟩) (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)))) (.splitStart 238 (.leaf ⟨233, 237, 268, 271, 73318670891⟩) (.splitStart 251 (.splitStart 250 (.leaf ⟨238, 238, 284, 284, 146620560059⟩) (.leaf ⟨250, 250, 272, 272, 142022353425⟩)) (.splitEnd 269 (.leaf ⟨254, 254, 268, 268, 77595742497⟩) (.splitEnd 275 (.leaf ⟨255, 255, 269, 269, 142288687378⟩) (.leaf ⟨251, 251, 275, 275, 142288818721⟩))))))) (.splitStart 238 (.leaf ⟨217, 236, 288, 307, 151200670395⟩) (.leaf ⟨238, 255, 285, 309, 146620559907⟩))))) (.leaf ⟨136, 255, 310, 429, 237082719307⟩))

theorem join_13_7_s : Certified 13 7 false :=
  ⟨data_13_7_s, by decide +kernel⟩

private def data_13_8_s : Tree :=
(.splitStart 203 (.leaf ⟨85, 202, 257, 375, 219904492731⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 230 (.splitEnd 275 (.leaf ⟨204, 229, 257, 274, 150914343715⟩) (.leaf ⟨203, 229, 275, 294, 155731571531⟩)) (.splitEnd 279 (.splitStart 241 (.splitEnd 268 (.splitStart 232 (.leaf ⟨231, 231, 267, 267, 73872384811⟩) (.splitStart 240 (.leaf ⟨232, 232, 258, 258, 146333049378⟩) (.leaf ⟨240, 240, 262, 262, 77595812385⟩))) (.leaf ⟨230, 239, 268, 278, 147139474193⟩)) (.splitStart 246 (.leaf ⟨241, 245, 263, 271, 73620590882⟩) (.splitEnd 265 (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.splitEnd 272 (.leaf ⟨251, 251, 265, 265, 73300775441⟩) (.leaf ⟨246, 246, 272, 272, 77647122706⟩))))) (.splitStart 241 (.leaf ⟨230, 240, 279, 294, 146603779131⟩) (.splitStart 251 (.leaf ⟨241, 249, 283, 287, 150896522027⟩) (.splitEnd 282 (.leaf ⟨253, 255, 279, 281, 146602660371⟩) (.leaf ⟨251, 254, 282, 293, 215321162260⟩)))))) (.leaf ⟨204, 255, 295, 332, 292933547077⟩)) (.leaf ⟨203, 255, 333, 427, 297499605947⟩)))

theorem join_13_8_s : Certified 13 8 false :=
  ⟨data_13_8_s, by decide +kernel⟩

private def data_13_9_s : Tree :=
(.splitStart 203 (.leaf ⟨85, 202, 257, 381, 288640746683⟩) (.splitEnd 334 (.splitEnd 294 (.splitStart 230 (.splitEnd 276 (.leaf ⟨204, 229, 257, 275, 146871104547⟩) (.leaf ⟨203, 229, 276, 291, 220439126715⟩)) (.splitEnd 278 (.splitStart 245 (.splitEnd 269 (.splitStart 240 (.leaf ⟨232, 232, 258, 258, 146333049378⟩) (.leaf ⟨240, 241, 262, 263, 142288691746⟩)) (.leaf ⟨230, 243, 269, 272, 288335475234⟩)) (.splitEnd 267 (.splitStart 251 (.splitEnd 266 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨250, 250, 266, 266, 73300779281⟩)) (.leaf ⟨251, 252, 264, 265, 73300775201⟩)) (.splitEnd 273 (.leaf ⟨248, 249, 267, 268, 77595742739⟩) (.leaf ⟨245, 246, 273, 274, 150878692114⟩)))) (.splitStart 242 (.leaf ⟨230, 239, 279, 293, 151717618219⟩) (.splitEnd 287 (.splitStart 253 (.splitStart 250 (.leaf ⟨244, 244, 278, 278, 78032020259⟩) (.leaf ⟨250, 250, 284, 284, 147675394578⟩)) (.splitStart 254 (.leaf ⟨253, 253, 279, 279, 147422515474⟩) (.leaf ⟨254, 254, 280, 280, 417187696930⟩))) (.splitStart 251 (.leaf ⟨242, 243, 291, 292, 90771174331⟩) (.leaf ⟨251, 255, 287, 289, 147676541233⟩)))))) (.leaf ⟨203, 255, 294, 333, 366233211698⟩)) (.leaf ⟨203, 255, 334, 423, 219911273403⟩)))

theorem join_13_9_s : Certified 13 9 false :=
  ⟨data_13_9_s, by decide +kernel⟩

private def data_13_10_s : Tree :=
(.splitEnd 309 (.splitStart 179 (.leaf ⟨85, 178, 257, 308, 151191796667⟩) (.splitStart 220 (.leaf ⟨179, 219, 257, 308, 151184417331⟩) (.splitEnd 281 (.splitStart 240 (.splitEnd 268 (.leaf ⟨221, 232, 258, 267, 146871161394⟩) (.leaf ⟨220, 239, 268, 280, 146601616178⟩)) (.splitEnd 269 (.splitStart 244 (.leaf ⟨240, 243, 262, 267, 215051473442⟩) (.splitStart 251 (.splitEnd 268 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨244, 244, 268, 268, 78150504739⟩)) (.leaf ⟨251, 252, 264, 265, 73300775201⟩))) (.splitStart 247 (.splitEnd 276 (.leaf ⟨245, 246, 269, 270, 77613576482⟩) (.leaf ⟨242, 244, 276, 280, 146349892395⟩)) (.splitStart 254 (.leaf ⟨247, 248, 277, 278, 215319978291⟩) (.leaf ⟨254, 255, 272, 273, 73569276433⟩))))) (.splitStart 237 (.leaf ⟨220, 236, 281, 308, 219885482939⟩) (.splitEnd 298 (.splitStart 243 (.leaf ⟨237, 242, 286, 296, 215607292603⟩) (.leaf ⟨243, 255, 281, 297, 150895535154⟩)) (.leaf ⟨237, 254, 298, 305, 211580756667⟩)))))) (.leaf ⟨138, 255, 309, 428, 224231904187⟩))

theorem join_13_10_s : Certified 13 10 false :=
  ⟨data_13_10_s, by decide +kernel⟩

private def data_13_11_s : Tree :=
(.splitEnd 313 (.splitStart 179 (.leaf ⟨85, 178, 257, 312, 151191796667⟩) (.splitStart 217 (.leaf ⟨179, 216, 257, 312, 151184950059⟩) (.splitEnd 286 (.splitStart 236 (.splitEnd 271 (.leaf ⟨217, 232, 258, 269, 146871099954⟩) (.leaf ⟨223, 233, 271, 285, 215322145339⟩)) (.splitEnd 272 (.splitStart 245 (.leaf ⟨240, 243, 262, 266, 150626964002⟩) (.splitStart 247 (.leaf ⟨245, 246, 267, 268, 78133661970⟩) (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)))) (.splitStart 248 (.leaf ⟨236, 242, 277, 283, 146618327851⟩) (.splitEnd 274 (.leaf ⟨248, 249, 272, 273, 77897867793⟩) (.splitEnd 285 (.leaf ⟨250, 250, 274, 274, 142307570209⟩) (.leaf ⟨255, 255, 285, 285, 215052657179⟩)))))) (.leaf ⟨217, 254, 286, 312, 146886894131⟩)))) (.leaf ⟨137, 255, 313, 431, 224199464123⟩))

theorem join_13_11_s : Certified 13 11 false :=
  ⟨data_13_11_s, by decide +kernel⟩

private def data_13_12_s : Tree :=
(.splitEnd 308 (.splitStart 178 (.leaf ⟨85, 177, 257, 307, 151191796667⟩) (.splitStart 215 (.leaf ⟨178, 214, 257, 307, 219633955371⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 268 (.splitStart 226 (.leaf ⟨215, 224, 257, 266, 146870022947⟩) (.leaf ⟨226, 232, 258, 267, 215590642210⟩)) (.leaf ⟨216, 233, 268, 280, 142340076210⟩)) (.splitEnd 272 (.splitStart 248 (.splitEnd 263 (.splitStart 247 (.leaf ⟨240, 240, 262, 262, 77595812385⟩) (.leaf ⟨247, 247, 261, 261, 73569210642⟩)) (.leaf ⟨241, 243, 263, 269, 78417826338⟩)) (.splitEnd 270 (.leaf ⟨251, 252, 264, 265, 73300775201⟩) (.leaf ⟨248, 249, 270, 271, 348178698514⟩))) (.splitStart 244 (.leaf ⟨235, 238, 276, 282, 289139737147⟩) (.splitStart 253 (.leaf ⟨244, 250, 272, 280, 155173667345⟩) (.leaf ⟨253, 255, 275, 281, 78183993619⟩))))) (.splitStart 236 (.leaf ⟨215, 235, 284, 305, 284344591291⟩) (.splitEnd 294 (.leaf ⟨239, 254, 283, 293, 284041687332⟩) (.leaf ⟨236, 255, 294, 307, 219918574100⟩)))))) (.leaf ⟨130, 255, 308, 429, 220491695467⟩))

theorem join_13_12_s : Certified 13 12 false :=
  ⟨data_13_12_s, by decide +kernel⟩

private def data_13_14_s : Tree :=
(.splitStart 203 (.leaf ⟨85, 202, 257, 378, 155513472443⟩) (.splitEnd 334 (.splitEnd 293 (.splitStart 227 (.leaf ⟨203, 226, 257, 292, 147156320834⟩) (.splitEnd 279 (.splitStart 243 (.splitEnd 265 (.splitStart 240 (.leaf ⟨232, 232, 258, 258, 146333049378⟩) (.leaf ⟨240, 241, 262, 263, 142288691746⟩)) (.leaf ⟨227, 239, 265, 275, 146870117185⟩)) (.splitEnd 268 (.splitStart 251 (.splitEnd 267 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨243, 243, 267, 267, 215051473442⟩)) (.leaf ⟨251, 252, 264, 265, 73300775201⟩)) (.splitEnd 273 (.splitStart 248 (.leaf ⟨244, 244, 272, 272, 352492594211⟩) (.leaf ⟨248, 248, 268, 268, 142020256019⟩)) (.leaf ⟨245, 246, 273, 274, 284023726674⟩)))) (.leaf ⟨228, 255, 279, 290, 146603647538⟩))) (.leaf ⟨203, 255, 293, 333, 156015796786⟩)) (.leaf ⟨203, 255, 334, 425, 292666719163⟩)))

theorem join_13_14_s : Certified 13 14 false :=
  ⟨data_13_14_s, by decide +kernel⟩

private def data_13_14_i : Tree :=
(.splitEnd 178 (.splitEnd 130 (.splitEnd 96 (.splitEnd 71 (.splitEnd 53 (.splitEnd 43 (.splitEnd 33 (.splitEnd 26 (.splitEnd 23 (.leaf ⟨0, 0, 14, 14, 142021300513⟩) (.leaf ⟨1, 2, 23, 24, 150879674641⟩)) (.splitStart 4 (.leaf ⟨3, 3, 31, 31, 215322080017⟩) (.splitStart 10 (.leaf ⟨4, 4, 30, 30, 219616060209⟩) (.residual 10 16)))) (.splitStart 8 (.leaf ⟨0, 7, 34, 41, 78167421489⟩) (.splitStart 13 (.leaf ⟨8, 9, 35, 36, 146618327842⟩) (.splitStart 14 (.residual 13 20) (.residual 14 20))))) (.splitStart 20 (.splitStart 17 (.leaf ⟨2, 4, 44, 48, 77915628219⟩) (.leaf ⟨17, 19, 49, 51, 215320957483⟩)) (.splitStart 29 (.splitEnd 48 (.leaf ⟨25, 25, 43, 43, 146315284770⟩) (.leaf ⟨20, 24, 48, 52, 146583728673⟩)) (.splitStart 31 (.leaf ⟨29, 30, 44, 45, 77596791313⟩) (.leaf ⟨31, 32, 46, 47, 73317556498⟩))))) (.splitStart 28 (.splitStart 8 (.leaf ⟨1, 7, 57, 65, 150913426363⟩) (.splitStart 21 (.leaf ⟨8, 15, 59, 70, 146871038907⟩) (.leaf ⟨21, 27, 53, 69, 146871104050⟩))) (.splitStart 38 (.splitEnd 65 (.splitEnd 60 (.leaf ⟨37, 37, 55, 55, 73587036707⟩) (.leaf ⟨30, 36, 60, 64, 146602529570⟩)) (.leaf ⟨28, 32, 65, 68, 151165018907⟩)) (.splitEnd 64 (.splitEnd 61 (.residual 38 16) (.leaf ⟨40, 41, 61, 62, 77864251681⟩)) (.leaf ⟨44, 47, 64, 67, 77864247586⟩))))) (.splitStart 35 (.leaf ⟨0, 34, 71, 95, 146618328139⟩) (.splitStart 52 (.splitEnd 84 (.splitStart 43 (.leaf ⟨35, 41, 73, 75, 146335212075⟩) (.leaf ⟨43, 50, 77, 82, 215304249890⟩)) (.leaf ⟨35, 51, 84, 95, 80297996851⟩)) (.splitStart 61 (.splitEnd 84 (.splitEnd 78 (.leaf ⟨60, 60, 74, 74, 142289735953⟩) (.leaf ⟨56, 57, 78, 79, 142558171426⟩)) (.leaf ⟨52, 56, 84, 94, 219599217218⟩)) (.splitEnd 90 (.splitEnd 83 (.leaf ⟨61, 61, 75, 75, 77612585233⟩) (.splitStart 71 (.leaf ⟨63, 63, 83, 83, 150879678753⟩) (.leaf ⟨71, 71, 89, 89, 142289801746⟩))) (.splitStart 77 (.leaf ⟨73, 76, 90, 95, 73570259473⟩) (.splitEnd 94 (.leaf ⟨77, 77, 91, 91, 73317617953⟩) (.leaf ⟨78, 78, 94, 94, 73301827858⟩)))))))) (.splitStart 49 (.leaf ⟨0, 48, 96, 129, 292899468091⟩) (.splitStart 72 (.splitEnd 111 (.leaf ⟨50, 69, 96, 110, 288871293506⟩) (.leaf ⟨49, 71, 111, 129, 155998007844⟩)) (.splitStart 87 (.splitEnd 111 (.splitEnd 103 (.splitStart 74 (.leaf ⟨72, 72, 98, 98, 77612523826⟩) (.splitStart 79 (.leaf ⟨74, 74, 96, 96, 73570259475⟩) (.leaf ⟨79, 79, 99, 99, 146600497682⟩))) (.splitEnd 105 (.leaf ⟨83, 84, 103, 104, 146584768785⟩) (.leaf ⟨82, 85, 105, 110, 142021374738⟩))) (.leaf ⟨75, 83, 111, 127, 155209319202⟩)) (.splitStart 94 (.splitEnd 125 (.splitEnd 117 (.leaf ⟨87, 87, 109, 109, 77595812897⟩) (.leaf ⟨90, 91, 117, 124, 142560342819⟩)) (.leaf ⟨88, 93, 125, 129, 215052722995⟩)) (.splitStart 102 (.splitStart 100 (.leaf ⟨94, 94, 116, 116, 82160198434⟩) (.splitEnd 119 (.leaf ⟨100, 100, 114, 114, 73300840977⟩) (.leaf ⟨101, 101, 119, 119, 146332066081⟩))) (.splitStart 107 (.leaf ⟨102, 103, 120, 121, 146584707601⟩) (.splitStart 108 (.leaf ⟨107, 107, 123, 123, 73318666770⟩) (.leaf ⟨108, 108, 122, 122, 73570259473⟩))))))))) (.splitStart 70 (.leaf ⟨0, 69, 130, 177, 224198343611⟩) (.splitStart 104 (.leaf ⟨70, 103, 130, 177, 150914409010⟩) (.splitStart 122 (.splitEnd 151 (.splitEnd 138 (.splitStart 117 (.splitStart 115 (.leaf ⟨104, 104, 130, 130, 146601485074⟩) (.splitEnd 136 (.leaf ⟨115, 115, 131, 131, 73334337809⟩) (.leaf ⟨116, 116, 136, 136, 73300906260⟩))) (.splitStart 119 (.leaf ⟨117, 118, 134, 135, 73300783379⟩) (.leaf ⟨119, 120, 132, 133, 73300840721⟩))) (.splitStart 108 (.leaf ⟨104, 107, 140, 148, 82714501667⟩) (.splitStart 114 (.leaf ⟨108, 109, 143, 146, 82729644315⟩) (.splitEnd 147 (.leaf ⟨114, 114, 138, 138, 73302872386⟩) (.leaf ⟨121, 121, 147, 147, 148999573809⟩))))) (.leaf ⟨104, 121, 151, 177, 219617178162⟩)) (.splitEnd 164 (.splitEnd 156 (.splitEnd 146 (.splitStart 126 (.leaf ⟨123, 123, 141, 141, 146852090130⟩) (.leaf ⟨126, 127, 144, 145, 81892938001⟩)) (.splitStart 129 (.splitStart 128 (.leaf ⟨122, 122, 146, 146, 82427580691⟩) (.leaf ⟨128, 128, 150, 150, 146585826066⟩)) (.splitStart 130 (.leaf ⟨129, 129, 149, 149, 77866349329⟩) (.residual 130 18)))) (.splitStart 133 (.leaf ⟨124, 132, 156, 161, 146603586098⟩) (.splitEnd 160 (.leaf ⟨133, 135, 157, 159, 146316333858⟩) (.splitStart 137 (.leaf ⟨134, 134, 160, 160, 146315350819⟩) (.leaf ⟨137, 137, 163, 163, 352759927330⟩))))) (.splitStart 147 (.splitStart 130 (.leaf ⟨127, 129, 167, 169, 348465021483⟩) (.splitStart 136 (.leaf ⟨130, 131, 165, 166, 159219062043⟩) (.splitStart 145 (.leaf ⟨136, 136, 164, 164, 352508269091⟩) (.leaf ⟨145, 145, 169, 169, 146584711459⟩)))) (.splitEnd 170 (.splitStart 149 (.leaf ⟨148, 148, 166, 166, 211009220881⟩) (.leaf ⟨149, 150, 167, 168, 73838698801⟩)) (.splitStart 153 (.splitStart 152 (.leaf ⟨147, 147, 177, 177, 142057018146⟩) (.leaf ⟨152, 152, 174, 174, 77596869138⟩)) (.splitEnd 173 (.leaf ⟨154, 154, 170, 170, 142037098785⟩) (.leaf ⟨153, 153, 173, 173, 142037103121⟩)))))))))) (.splitStart 119 (.leaf ⟨2, 118, 178, 256, 294007362491⟩) (.splitStart 160 (.splitEnd 214 (.splitStart 140 (.leaf ⟨119, 138, 178, 213, 215322276651⟩) (.splitEnd 194 (.splitStart 151 (.leaf ⟨143, 150, 178, 193, 215322272049⟩) (.splitEnd 185 (.leaf ⟨151, 159, 181, 184, 211058565426⟩) (.leaf ⟨152, 157, 185, 192, 81910702884⟩))) (.leaf ⟨140, 159, 194, 213, 215337870003⟩))) (.leaf ⟨119, 159, 214, 256, 220170233019⟩)) (.splitStart 185 (.splitEnd 222 (.splitEnd 202 (.splitStart 168 (.splitEnd 193 (.splitEnd 190 (.leaf ⟨160, 160, 182, 182, 211041788210⟩) (.leaf ⟨163, 164, 190, 191, 146584711714⟩)) (.leaf ⟨165, 167, 193, 195, 73570915105⟩)) (.splitEnd 192 (.splitStart 169 (.leaf ⟨168, 168, 186, 186, 81890710289⟩) (.leaf ⟨169, 170, 187, 188, 81924264211⟩)) (.splitEnd 198 (.leaf ⟨171, 174, 192, 197, 142825627921⟩) (.splitEnd 201 (.leaf ⟨178, 178, 198, 198, 86186737954⟩) (.leaf ⟨179, 179, 201, 201, 142842413345⟩))))) (.splitStart 175 (.leaf ⟨161, 172, 202, 221, 150896583474⟩) (.splitEnd 209 (.splitStart 183 (.leaf ⟨175, 175, 203, 203, 146618913297⟩) (.splitStart 184 (.residual 183 22) (.leaf ⟨184, 184, 206, 206, 215322009891⟩))) (.leaf ⟨176, 181, 209, 216, 146602599201⟩)))) (.leaf ⟨160, 184, 222, 256, 151166067379⟩)) (.splitStart 203 (.splitEnd 232 (.splitEnd 217 (.splitStart 188 (.splitEnd 208 (.leaf ⟨185, 185, 207, 207, 215321026850⟩) (.splitEnd 215 (.residual 186 22) (.leaf ⟨187, 187, 215, 215, 73301963307⟩))) (.splitStart 194 (.splitStart 193 (.leaf ⟨188, 188, 214, 214, 78167290658⟩) (.leaf ⟨193, 193, 213, 213, 73318736434⟩)) (.splitStart 198 (.residual 194 18) (.leaf ⟨198, 198, 216, 216, 77596860706⟩)))) (.splitStart 196 (.leaf ⟨189, 192, 219, 224, 146334229043⟩) (.splitEnd 226 (.leaf ⟨196, 199, 217, 218, 77596860705⟩) (.leaf ⟨201, 202, 226, 227, 146600497697⟩)))) (.leaf ⟨185, 200, 232, 256, 219364401970⟩)) (.splitStart 213 (.splitEnd 238 (.splitEnd 235 (.splitStart 209 (.leaf ⟨203, 203, 225, 225, 146601484578⟩) (.leaf ⟨209, 210, 228, 229, 77596791329⟩)) (.leaf ⟨207, 211, 235, 237, 211043819810⟩)) (.leaf ⟨204, 210, 238, 256, 154924159779⟩)) (.splitEnd 250 (.splitEnd 243 (.splitStart 214 (.leaf ⟨213, 213, 233, 233, 211276734738⟩) (.splitStart 223 (.residual 214 18) (.leaf ⟨223, 223, 241, 241, 77880963362⟩))) (.leaf ⟨218, 221, 243, 246, 77881152034⟩)) (.splitStart 233 (.splitStart 228 (.leaf ⟨213, 222, 252, 255, 154924106019⟩) (.leaf ⟨228, 229, 250, 251, 142070653219⟩)) (.leaf ⟨233, 236, 253, 256, 211008229666⟩)))))))))

theorem join_13_14_i : Certified 13 14 true :=
  ⟨data_13_14_i, by decide +kernel⟩

private def data_13_15_s : Tree :=
(.splitEnd 307 (.splitStart 172 (.leaf ⟨85, 171, 257, 306, 219928050619⟩) (.splitStart 215 (.leaf ⟨172, 214, 257, 306, 219885552699⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 269 (.splitStart 226 (.leaf ⟨215, 223, 257, 265, 146871161403⟩) (.splitEnd 266 (.leaf ⟨226, 232, 258, 260, 146871165474⟩) (.leaf ⟨230, 231, 266, 267, 77882077995⟩))) (.leaf ⟨215, 234, 269, 281, 284026872619⟩)) (.splitEnd 271 (.splitStart 244 (.leaf ⟨240, 243, 262, 268, 77882004258⟩) (.splitEnd 269 (.splitStart 252 (.leaf ⟨247, 247, 261, 261, 73569210642⟩) (.leaf ⟨252, 252, 264, 264, 73300775185⟩)) (.leaf ⟨244, 245, 269, 270, 73334403378⟩))) (.splitStart 246 (.leaf ⟨235, 239, 271, 282, 150627201569⟩) (.splitStart 254 (.splitEnd 280 (.leaf ⟨253, 253, 271, 271, 146315219234⟩) (.leaf ⟨246, 246, 280, 280, 164050837803⟩)) (.leaf ⟨254, 255, 272, 273, 73585987859⟩))))) (.splitStart 237 (.leaf ⟨215, 236, 284, 306, 216413643451⟩) (.leaf ⟨237, 255, 283, 306, 147407970596⟩))))) (.leaf ⟨134, 255, 307, 428, 219920249675⟩))

theorem join_13_15_s : Certified 13 15 false :=
  ⟨data_13_15_s, by decide +kernel⟩

private def data_13_16_s : Tree :=
(.splitEnd 310 (.splitStart 182 (.leaf ⟨85, 181, 257, 309, 219904981947⟩) (.splitStart 218 (.leaf ⟨182, 217, 257, 309, 150898685003⟩) (.splitEnd 286 (.splitStart 235 (.splitEnd 272 (.splitEnd 264 (.leaf ⟨223, 232, 258, 263, 146871165474⟩) (.leaf ⟨222, 229, 264, 271, 142575149899⟩)) (.leaf ⟨218, 233, 272, 284, 283788849979⟩)) (.splitEnd 269 (.splitStart 249 (.splitStart 241 (.leaf ⟨238, 240, 262, 268, 82179138081⟩) (.splitStart 247 (.leaf ⟨241, 241, 263, 263, 142288691746⟩) (.leaf ⟨247, 247, 261, 261, 73569210642⟩))) (.leaf ⟨249, 252, 264, 267, 73300775201⟩)) (.splitStart 245 (.leaf ⟨235, 244, 269, 285, 150880789299⟩) (.splitStart 253 (.leaf ⟨245, 246, 276, 283, 142188094242⟩) (.leaf ⟨253, 255, 281, 285, 215068386066⟩))))) (.splitStart 240 (.leaf ⟨218, 239, 286, 309, 232778834491⟩) (.leaf ⟨240, 255, 286, 309, 151166006066⟩))))) (.leaf ⟨132, 255, 310, 431, 224197359035⟩))

theorem join_13_16_s : Certified 13 16 false :=
  ⟨data_13_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (13 : Fin 17) ≠ b) : Certified 13 b false := by
  have hv : b.val ≠ 13 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_13_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_13_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_13_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_13_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_13_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_13_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_13_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_13_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_13_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_13_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_13_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_13_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_13_12_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_13_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_13_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_13_16_s

theorem interior : Certified 13 (nextLetter 13) true := join_13_14_i
end Tangrams.Certificate.Row13
