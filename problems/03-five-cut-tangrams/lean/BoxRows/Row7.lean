import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row7
open Tangrams.Boxes

private def data_7_0_s : Tree :=
(.splitStart 203 (.leaf ⟨80, 202, 257, 382, 391702074459⟩) (.splitEnd 333 (.splitEnd 296 (.splitStart 230 (.splitEnd 276 (.splitStart 218 (.leaf ⟨203, 217, 259, 275, 164335202859⟩) (.leaf ⟨218, 229, 261, 275, 150913295426⟩)) (.leaf ⟨203, 229, 276, 295, 215340033211⟩)) (.splitEnd 278 (.splitStart 239 (.splitEnd 272 (.splitEnd 260 (.leaf ⟨233, 238, 257, 258, 142558241313⟩) (.leaf ⟨232, 236, 260, 266, 77630480931⟩)) (.leaf ⟨233, 238, 272, 275, 151434439457⟩)) (.splitStart 246 (.splitStart 243 (.leaf ⟨239, 242, 264, 267, 215304249874⟩) (.leaf ⟨243, 245, 265, 269, 142323356194⟩)) (.splitStart 250 (.splitEnd 270 (.leaf ⟨249, 249, 263, 263, 73300775185⟩) (.leaf ⟨246, 246, 270, 270, 146334163235⟩)) (.splitEnd 271 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 245 (.leaf ⟨230, 243, 278, 295, 150897636274⟩) (.leaf ⟨245, 254, 281, 290, 146870055730⟩)))) (.leaf ⟨203, 255, 296, 332, 769407529795⟩)) (.leaf ⟨203, 255, 333, 426, 219904981947⟩)))

theorem join_7_0_s : Certified 7 0 false :=
  ⟨data_7_0_s, by decide +kernel⟩

private def data_7_1_s : Tree :=
(.splitEnd 308 (.splitStart 176 (.leaf ⟨80, 175, 257, 307, 323014605755⟩) (.splitStart 215 (.leaf ⟨176, 214, 257, 306, 159823242027⟩) (.splitEnd 280 (.splitStart 236 (.splitEnd 269 (.leaf ⟨216, 233, 257, 268, 78151557698⟩) (.leaf ⟨218, 235, 269, 279, 211042837307⟩)) (.splitEnd 271 (.splitStart 249 (.splitStart 238 (.leaf ⟨236, 236, 260, 260, 142558241315⟩) (.splitEnd 264 (.leaf ⟨238, 238, 258, 258, 82160194081⟩) (.leaf ⟨242, 242, 264, 264, 77595812385⟩))) (.splitEnd 267 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.leaf ⟨251, 252, 267, 268, 73569210897⟩))) (.splitStart 246 (.leaf ⟨241, 245, 271, 279, 77881090594⟩) (.leaf ⟨246, 255, 274, 277, 142590747153⟩)))) (.splitStart 236 (.leaf ⟨215, 235, 280, 307, 80298980155⟩) (.splitEnd 293 (.leaf ⟨238, 251, 280, 292, 151180682034⟩) (.leaf ⟨236, 255, 293, 307, 159506375467⟩)))))) (.leaf ⟨139, 255, 308, 433, 494496596827⟩))

theorem join_7_1_s : Certified 7 1 false :=
  ⟨data_7_1_s, by decide +kernel⟩

private def data_7_2_s : Tree :=
(.splitEnd 310 (.splitStart 180 (.leaf ⟨80, 179, 257, 309, 288622361531⟩) (.splitStart 216 (.leaf ⟨180, 215, 257, 309, 164067755051⟩) (.splitEnd 284 (.splitStart 237 (.splitEnd 267 (.splitStart 228 (.leaf ⟨216, 225, 259, 266, 78151557691⟩) (.splitStart 233 (.leaf ⟨228, 229, 261, 262, 146349957809⟩) (.leaf ⟨233, 236, 257, 260, 142558241315⟩))) (.leaf ⟨217, 233, 267, 283, 211041792587⟩)) (.splitEnd 272 (.splitStart 241 (.splitEnd 268 (.leaf ⟨237, 238, 258, 267, 142306583073⟩) (.leaf ⟨239, 240, 268, 269, 215304249891⟩)) (.splitStart 249 (.leaf ⟨241, 242, 264, 271, 215304249874⟩) (.leaf ⟨249, 250, 262, 263, 73300775185⟩))) (.splitStart 247 (.leaf ⟨238, 245, 275, 282, 142307172898⟩) (.splitStart 253 (.leaf ⟨247, 252, 272, 279, 142322315793⟩) (.leaf ⟨253, 254, 273, 276, 142305534481⟩))))) (.leaf ⟨216, 255, 284, 309, 284075110948⟩)))) (.leaf ⟨132, 255, 310, 434, 224467297371⟩))

theorem join_7_2_s : Certified 7 2 false :=
  ⟨data_7_2_s, by decide +kernel⟩

private def data_7_3_s : Tree :=
(.splitEnd 308 (.splitStart 176 (.leaf ⟨80, 175, 257, 307, 293050497979⟩) (.splitStart 217 (.leaf ⟨176, 216, 257, 307, 357474447923⟩) (.splitEnd 283 (.splitStart 234 (.splitEnd 268 (.leaf ⟨217, 233, 257, 267, 78151557698⟩) (.leaf ⟨219, 233, 268, 282, 146869990322⟩)) (.splitEnd 268 (.splitStart 242 (.splitEnd 265 (.leaf ⟨236, 238, 258, 260, 142558241313⟩) (.leaf ⟨235, 241, 265, 267, 279727776290⟩)) (.splitStart 250 (.splitStart 249 (.leaf ⟨242, 242, 264, 264, 77595812385⟩) (.leaf ⟨249, 249, 263, 263, 73300775185⟩)) (.splitEnd 266 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 266, 266, 142020251921⟩)))) (.splitStart 239 (.leaf ⟨234, 238, 268, 280, 154923119410⟩) (.splitStart 253 (.leaf ⟨239, 248, 277, 282, 185256190243⟩) (.splitEnd 275 (.leaf ⟨255, 255, 269, 269, 77612519697⟩) (.leaf ⟨253, 253, 275, 275, 77613568289⟩)))))) (.splitStart 235 (.leaf ⟨217, 234, 283, 306, 215606240187⟩) (.splitEnd 296 (.leaf ⟨235, 255, 283, 295, 220152930882⟩) (.leaf ⟨237, 252, 296, 307, 150898156331⟩)))))) (.leaf ⟨133, 255, 308, 435, 391701083227⟩))

theorem join_7_3_s : Certified 7 3 false :=
  ⟨data_7_3_s, by decide +kernel⟩

private def data_7_4_s : Tree :=
(.splitStart 202 (.leaf ⟨80, 201, 257, 376, 288906953659⟩) (.splitEnd 336 (.splitEnd 295 (.splitStart 231 (.splitEnd 278 (.splitStart 217 (.leaf ⟨202, 216, 260, 276, 233054679611⟩) (.leaf ⟨217, 230, 259, 277, 150913295410⟩)) (.leaf ⟨203, 226, 278, 292, 220723327787⟩)) (.splitEnd 277 (.splitStart 242 (.splitEnd 265 (.leaf ⟨233, 238, 257, 260, 142558241313⟩) (.splitStart 235 (.leaf ⟨231, 232, 274, 275, 82445605675⟩) (.leaf ⟨235, 241, 265, 267, 279727776290⟩))) (.splitEnd 271 (.splitStart 250 (.splitStart 249 (.leaf ⟨242, 242, 264, 264, 77595812385⟩) (.leaf ⟨249, 249, 263, 263, 73300775185⟩)) (.splitEnd 266 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 266, 266, 142020251921⟩))) (.splitStart 253 (.splitStart 251 (.leaf ⟨243, 243, 273, 273, 82445476274⟩) (.leaf ⟨251, 251, 271, 271, 77595750673⟩)) (.leaf ⟨253, 254, 272, 275, 82428629267⟩)))) (.splitStart 240 (.leaf ⟨232, 239, 284, 294, 164070961467⟩) (.splitEnd 282 (.leaf ⟨244, 248, 277, 280, 151986049314⟩) (.splitStart 246 (.leaf ⟨240, 241, 288, 293, 215389256475⟩) (.splitStart 255 (.leaf ⟨246, 246, 282, 282, 164067217715⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩))))))) (.leaf ⟨202, 255, 295, 335, 232790312514⟩)) (.leaf ⟨202, 255, 336, 423, 322982099899⟩)))

theorem join_7_4_s : Certified 7 4 false :=
  ⟨data_7_4_s, by decide +kernel⟩

private def data_7_5_s : Tree :=
(.splitStart 202 (.leaf ⟨80, 201, 257, 378, 254278779835⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 230 (.splitEnd 270 (.leaf ⟨203, 229, 259, 269, 147709903649⟩) (.leaf ⟨202, 226, 270, 294, 215606250283⟩)) (.splitEnd 274 (.splitStart 240 (.splitEnd 267 (.leaf ⟨233, 238, 257, 260, 142558241313⟩) (.leaf ⟨231, 239, 267, 273, 215053644322⟩)) (.splitStart 248 (.leaf ⟨240, 244, 264, 271, 82160263713⟩) (.splitEnd 266 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.splitEnd 273 (.leaf ⟨248, 248, 266, 266, 73301823762⟩) (.leaf ⟨253, 253, 273, 273, 142037029394⟩))))) (.splitStart 246 (.leaf ⟨230, 241, 274, 293, 149000758050⟩) (.splitEnd 285 (.splitStart 254 (.leaf ⟨246, 251, 277, 280, 150879805985⟩) (.leaf ⟨254, 255, 275, 276, 77595808033⟩)) (.leaf ⟨247, 253, 285, 293, 215338855186⟩))))) (.leaf ⟨202, 255, 295, 332, 155195220787⟩)) (.leaf ⟨202, 255, 333, 431, 224734723003⟩)))

theorem join_7_5_s : Certified 7 5 false :=
  ⟨data_7_5_s, by decide +kernel⟩

private def data_7_6_s : Tree :=
(.splitStart 204 (.leaf ⟨80, 203, 257, 376, 426346033851⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 228 (.leaf ⟨204, 227, 259, 291, 147709899811⟩) (.splitEnd 275 (.splitStart 240 (.splitEnd 261 (.leaf ⟨233, 238, 257, 260, 142558241313⟩) (.leaf ⟨228, 238, 261, 274, 146349957665⟩)) (.splitStart 247 (.splitEnd 266 (.leaf ⟨241, 242, 264, 265, 142288822817⟩) (.splitStart 246 (.leaf ⟨240, 240, 266, 266, 215303266851⟩) (.leaf ⟨246, 246, 272, 272, 77898846515⟩))) (.splitEnd 271 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.splitStart 255 (.leaf ⟨247, 247, 273, 273, 146333110578⟩) (.residual 255 16))))) (.splitStart 245 (.leaf ⟨228, 244, 275, 294, 284579471924⟩) (.splitEnd 287 (.leaf ⟨248, 254, 279, 286, 146619372066⟩) (.leaf ⟨245, 255, 287, 294, 211177185826⟩))))) (.leaf ⟨204, 255, 295, 331, 156006236723⟩)) (.leaf ⟨204, 255, 332, 425, 224466287547⟩)))

theorem join_7_6_s : Certified 7 6 false :=
  ⟨data_7_6_s, by decide +kernel⟩

private def data_7_8_s : Tree :=
(.splitStart 204 (.leaf ⟨80, 203, 257, 374, 426061870011⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 228 (.leaf ⟨204, 227, 259, 294, 147709903651⟩) (.splitEnd 275 (.splitStart 237 (.splitEnd 269 (.splitStart 233 (.leaf ⟨228, 229, 261, 262, 146349957809⟩) (.leaf ⟨233, 236, 257, 260, 142558241315⟩)) (.leaf ⟨231, 234, 269, 274, 211294433851⟩)) (.splitStart 248 (.splitEnd 267 (.splitEnd 264 (.leaf ⟨238, 238, 258, 258, 82160194081⟩) (.leaf ⟨242, 242, 264, 264, 77595812385⟩)) (.leaf ⟨237, 239, 267, 271, 146349887922⟩)) (.splitEnd 266 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.splitEnd 273 (.leaf ⟨248, 248, 266, 266, 73301823762⟩) (.leaf ⟨253, 253, 273, 273, 146584707345⟩))))) (.splitStart 245 (.leaf ⟨228, 244, 279, 291, 219885544228⟩) (.splitEnd 281 (.leaf ⟨245, 255, 275, 278, 146584834849⟩) (.leaf ⟨247, 252, 281, 288, 215320963857⟩))))) (.leaf ⟨204, 255, 295, 332, 288353887027⟩)) (.leaf ⟨204, 255, 333, 429, 498826197947⟩)))

theorem join_7_8_s : Certified 7 8 false :=
  ⟨data_7_8_s, by decide +kernel⟩

private def data_7_8_i : Tree :=
(.splitEnd 176 (.splitEnd 129 (.splitEnd 93 (.splitEnd 68 (.splitStart 15 (.splitEnd 44 (.splitEnd 34 (.splitEnd 24 (.splitEnd 22 (.leaf ⟨0, 0, 14, 14, 142288687377⟩) (.splitStart 4 (.leaf ⟨3, 3, 23, 23, 215303197457⟩) (.residual 4 18))) (.splitEnd 25 (.leaf ⟨2, 2, 24, 24, 215303197458⟩) (.splitStart 6 (.leaf ⟨1, 1, 25, 25, 146852156179⟩) (.leaf ⟨6, 6, 30, 30, 142323355939⟩)))) (.splitStart 8 (.leaf ⟨0, 7, 34, 42, 155192537634⟩) (.leaf ⟨8, 14, 38, 43, 146635104801⟩))) (.leaf ⟨0, 14, 44, 64, 215322075699⟩)) (.splitStart 28 (.splitEnd 45 (.splitEnd 40 (.splitStart 17 (.leaf ⟨16, 16, 32, 32, 142021304594⟩) (.splitStart 22 (.leaf ⟨17, 17, 33, 33, 77595808274⟩) (.leaf ⟨22, 22, 34, 34, 73300775185⟩))) (.splitStart 20 (.leaf ⟨19, 19, 41, 41, 86454125090⟩) (.splitStart 24 (.leaf ⟨20, 20, 40, 40, 86454125074⟩) (.residual 24 20)))) (.splitEnd 55 (.splitStart 25 (.leaf ⟨16, 16, 54, 54, 77613638075⟩) (.splitEnd 51 (.residual 25 20) (.leaf ⟨27, 27, 51, 51, 146601480738⟩))) (.leaf ⟨15, 25, 55, 65, 77866345003⟩))) (.splitStart 38 (.splitEnd 55 (.leaf ⟨28, 32, 52, 54, 142306583058⟩) (.splitEnd 59 (.leaf ⟨33, 33, 55, 55, 142306583057⟩) (.leaf ⟨28, 37, 59, 66, 77613576739⟩))) (.splitStart 42 (.leaf ⟨38, 40, 60, 62, 77865230626⟩) (.splitStart 45 (.splitEnd 64 (.leaf ⟨43, 43, 57, 57, 77596791313⟩) (.leaf ⟨42, 42, 64, 64, 73570325010⟩)) (.splitStart 52 (.leaf ⟨45, 45, 63, 63, 142037029394⟩) (.leaf ⟨52, 52, 66, 66, 77595808017⟩))))))) (.splitStart 36 (.leaf ⟨0, 35, 68, 91, 151165023267⟩) (.splitStart 52 (.splitEnd 77 (.splitStart 47 (.leaf ⟨36, 46, 68, 76, 146618323490⟩) (.leaf ⟨47, 50, 69, 72, 142288761106⟩)) (.leaf ⟨39, 50, 77, 92, 150932108066⟩)) (.splitStart 62 (.splitEnd 87 (.leaf ⟨55, 57, 79, 83, 211025007123⟩) (.splitStart 53 (.leaf ⟨52, 52, 90, 90, 284040569899⟩) (.splitStart 61 (.leaf ⟨53, 53, 91, 91, 284040569643⟩) (.leaf ⟨61, 61, 87, 87, 142306521618⟩)))) (.splitEnd 88 (.splitEnd 78 (.leaf ⟨63, 63, 77, 77, 73569210641⟩) (.splitEnd 86 (.leaf ⟨64, 64, 78, 78, 73317552401⟩) (.leaf ⟨62, 62, 86, 86, 142306521617⟩))) (.splitStart 68 (.leaf ⟨66, 67, 89, 90, 77612589586⟩) (.splitStart 72 (.leaf ⟨68, 68, 88, 88, 77612589585⟩) (.leaf ⟨72, 72, 92, 92, 146316271906⟩)))))))) (.splitStart 50 (.leaf ⟨0, 49, 93, 127, 219902329643⟩) (.splitStart 73 (.splitEnd 112 (.splitStart 63 (.leaf ⟨51, 60, 93, 109, 284040569921⟩) (.splitEnd 107 (.leaf ⟨63, 71, 95, 105, 146603651363⟩) (.leaf ⟨64, 67, 107, 111, 149016429099⟩))) (.leaf ⟨50, 72, 112, 128, 151199626059⟩)) (.splitStart 85 (.splitEnd 113 (.splitEnd 106 (.leaf ⟨73, 77, 101, 105, 279728694307⟩) (.leaf ⟨74, 80, 106, 110, 292360950338⟩)) (.leaf ⟨73, 84, 113, 128, 220185367075⟩)) (.splitStart 95 (.splitEnd 122 (.splitEnd 111 (.leaf ⟨85, 85, 103, 103, 211276603682⟩) (.splitEnd 119 (.residual 89 22) (.leaf ⟨91, 91, 119, 119, 215858950433⟩))) (.leaf ⟨90, 94, 122, 126, 215591563825⟩)) (.splitStart 100 (.splitEnd 118 (.residual 97 20) (.splitEnd 123 (.residual 98 20) (.leaf ⟨95, 95, 123, 123, 215590507299⟩))) (.splitStart 108 (.splitStart 101 (.leaf ⟨100, 100, 120, 120, 146317324819⟩) (.leaf ⟨101, 101, 121, 121, 146317320483⟩)) (.leaf ⟨108, 113, 127, 128, 73317556753⟩)))))))) (.splitStart 70 (.leaf ⟨0, 69, 129, 175, 219919627195⟩) (.splitStart 107 (.splitEnd 153 (.splitStart 86 (.leaf ⟨71, 84, 130, 150, 211078558795⟩) (.splitEnd 137 (.splitStart 94 (.leaf ⟨86, 92, 132, 134, 219614884539⟩) (.splitStart 95 (.leaf ⟨94, 94, 136, 136, 219884360635⟩) (.splitStart 105 (.leaf ⟨95, 95, 135, 135, 219884360379⟩) (.leaf ⟨105, 105, 131, 131, 142038078498⟩)))) (.leaf ⟨89, 106, 137, 152, 219868636483⟩))) (.leaf ⟨70, 106, 153, 174, 164066669115⟩)) (.splitEnd 157 (.splitStart 120 (.splitEnd 145 (.splitEnd 142 (.splitEnd 130 (.leaf ⟨107, 107, 129, 129, 142038077746⟩) (.splitEnd 141 (.leaf ⟨110, 110, 130, 130, 73569280275⟩) (.leaf ⟨115, 115, 141, 141, 73837777186⟩))) (.leaf ⟨109, 116, 142, 144, 219380003091⟩)) (.leaf ⟨107, 119, 145, 156, 151180808498⟩)) (.splitEnd 147 (.splitEnd 137 (.splitStart 123 (.leaf ⟨122, 122, 134, 134, 73300775185⟩) (.leaf ⟨123, 124, 135, 136, 73300775185⟩)) (.splitEnd 145 (.leaf ⟨125, 125, 137, 137, 73300775185⟩) (.leaf ⟨127, 128, 145, 146, 73317626129⟩))) (.splitStart 126 (.leaf ⟨120, 122, 152, 154, 82192708379⟩) (.splitStart 130 (.splitStart 129 (.leaf ⟨126, 126, 148, 148, 210741899539⟩) (.leaf ⟨129, 129, 147, 147, 210740781841⟩)) (.splitStart 134 (.residual 130 20) (.leaf ⟨134, 134, 154, 154, 77897732642⟩)))))) (.splitStart 130 (.leaf ⟨107, 129, 157, 175, 215040078642⟩) (.splitStart 141 (.splitEnd 169 (.splitStart 135 (.leaf ⟨131, 131, 167, 167, 223909851707⟩) (.leaf ⟨135, 138, 161, 168, 284022813217⟩)) (.leaf ⟨130, 139, 169, 174, 151450097186⟩)) (.splitEnd 165 (.splitEnd 159 (.leaf ⟨142, 142, 158, 158, 73300779569⟩) (.splitEnd 164 (.leaf ⟨141, 141, 159, 159, 73300783889⟩) (.residual 144 20))) (.splitEnd 174 (.splitEnd 173 (.leaf ⟨149, 149, 165, 165, 81890840849⟩) (.leaf ⟨143, 143, 173, 173, 73320833302⟩)) (.leaf ⟨147, 150, 174, 175, 215320048417⟩))))))))) (.splitStart 118 (.leaf ⟨7, 117, 176, 256, 224197305531⟩) (.splitStart 161 (.splitEnd 218 (.splitStart 142 (.leaf ⟨118, 141, 176, 217, 352761099106⟩) (.splitEnd 196 (.splitEnd 181 (.splitStart 148 (.leaf ⟨142, 146, 177, 180, 352743334436⟩) (.splitStart 158 (.leaf ⟨148, 148, 176, 176, 146585891346⟩) (.leaf ⟨158, 159, 179, 180, 142573965585⟩))) (.splitStart 154 (.leaf ⟨144, 151, 181, 184, 284845745202⟩) (.leaf ⟨154, 159, 182, 195, 86457324065⟩))) (.leaf ⟨142, 160, 196, 217, 150896591147⟩))) (.leaf ⟨118, 158, 218, 256, 151182916539⟩)) (.splitEnd 232 (.splitStart 177 (.splitEnd 212 (.splitEnd 199 (.splitStart 165 (.splitEnd 186 (.leaf ⟨164, 164, 184, 184, 74106090001⟩) (.leaf ⟨161, 162, 186, 191, 146366611986⟩)) (.splitEnd 192 (.residual 165 18) (.leaf ⟨170, 171, 192, 193, 77881086225⟩))) (.splitStart 165 (.leaf ⟨162, 164, 204, 206, 77898851131⟩) (.splitStart 173 (.leaf ⟨165, 172, 199, 208, 146869990417⟩) (.splitEnd 207 (.leaf ⟨176, 176, 200, 200, 77613568564⟩) (.leaf ⟨173, 173, 207, 207, 73888051771⟩))))) (.leaf ⟨161, 176, 212, 230, 150915326523⟩)) (.splitEnd 216 (.splitEnd 203 (.splitStart 181 (.splitEnd 196 (.residual 179 16) (.splitEnd 201 (.leaf ⟨180, 180, 196, 196, 77865226770⟩) (.leaf ⟨177, 177, 201, 201, 77613568548⟩))) (.splitStart 182 (.leaf ⟨181, 181, 197, 197, 77612519714⟩) (.splitStart 183 (.leaf ⟨182, 182, 198, 198, 146316333345⟩) (.residual 183 16)))) (.splitEnd 209 (.splitEnd 204 (.residual 185 18) (.splitStart 186 (.leaf ⟨184, 184, 206, 206, 82175996434⟩) (.residual 186 18))) (.splitStart 189 (.leaf ⟨187, 188, 209, 210, 77630411313⟩) (.splitStart 193 (.leaf ⟨189, 189, 211, 211, 73571377443⟩) (.leaf ⟨193, 193, 215, 215, 215035814434⟩))))) (.splitStart 195 (.splitStart 186 (.leaf ⟨177, 179, 216, 229, 142559416875⟩) (.leaf ⟨186, 194, 218, 228, 219600200481⟩)) (.splitStart 204 (.splitEnd 229 (.leaf ⟨195, 195, 217, 217, 82159215138⟩) (.leaf ⟨200, 201, 229, 230, 80281149746⟩)) (.splitStart 207 (.splitStart 205 (.leaf ⟨204, 204, 226, 226, 219631718930⟩) (.leaf ⟨205, 205, 225, 225, 210773283106⟩)) (.splitStart 208 (.residual 207 16) (.residual 208 16))))))) (.splitStart 196 (.leaf ⟨161, 194, 232, 256, 219905405361⟩) (.splitStart 212 (.splitEnd 243 (.splitStart 199 (.leaf ⟨196, 198, 232, 238, 215347237667⟩) (.leaf ⟨199, 207, 237, 241, 146601550514⟩)) (.leaf ⟨200, 211, 243, 256, 146618327595⟩)) (.splitEnd 246 (.splitStart 221 (.splitStart 216 (.leaf ⟨212, 212, 242, 242, 146601550363⟩) (.splitStart 220 (.leaf ⟨216, 216, 236, 236, 142323294739⟩) (.leaf ⟨220, 220, 234, 234, 77595808018⟩))) (.splitEnd 244 (.splitStart 223 (.leaf ⟨221, 221, 235, 235, 77595808017⟩) (.leaf ⟨223, 223, 237, 237, 77612519953⟩)) (.leaf ⟨226, 227, 244, 245, 73585987857⟩))) (.splitStart 225 (.leaf ⟨218, 224, 246, 255, 146602594594⟩) (.splitStart 230 (.leaf ⟨225, 228, 249, 250, 219347563025⟩) (.splitStart 231 (.residual 230 22) (.residual 231 22)))))))))))

theorem join_7_8_i : Certified 7 8 true :=
  ⟨data_7_8_i, by decide +kernel⟩

private def data_7_9_s : Tree :=
(.splitEnd 310 (.splitStart 177 (.leaf ⟨80, 176, 257, 309, 254280448955⟩) (.splitStart 214 (.leaf ⟨177, 213, 257, 309, 430338945851⟩) (.splitEnd 282 (.splitStart 234 (.splitEnd 270 (.splitStart 228 (.leaf ⟨214, 225, 259, 266, 147139469883⟩) (.leaf ⟨228, 233, 257, 268, 142576067138⟩)) (.leaf ⟨220, 233, 270, 281, 352775713355⟩)) (.splitEnd 271 (.splitStart 249 (.splitEnd 264 (.leaf ⟨236, 238, 258, 260, 142558241313⟩) (.leaf ⟨241, 242, 264, 269, 142289805857⟩)) (.splitEnd 267 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.leaf ⟨251, 252, 267, 268, 73569210897⟩))) (.splitStart 243 (.leaf ⟨234, 240, 271, 276, 146603581739⟩) (.splitStart 245 (.leaf ⟨243, 244, 279, 280, 77924995634⟩) (.splitStart 253 (.leaf ⟨245, 245, 281, 281, 417188221474⟩) (.leaf ⟨253, 253, 275, 275, 146617209121⟩)))))) (.splitStart 238 (.leaf ⟨214, 237, 282, 309, 357391606827⟩) (.splitEnd 298 (.splitStart 246 (.leaf ⟨238, 241, 291, 294, 150917494203⟩) (.splitEnd 286 (.leaf ⟨246, 255, 282, 283, 163497452081⟩) (.leaf ⟨246, 248, 286, 296, 146653008427⟩))) (.leaf ⟨242, 254, 298, 309, 357324632891⟩)))))) (.leaf ⟨140, 255, 310, 433, 224217220027⟩))

theorem join_7_9_s : Certified 7 9 false :=
  ⟨data_7_9_s, by decide +kernel⟩

private def data_7_10_s : Tree :=
(.splitStart 202 (.leaf ⟨80, 201, 257, 377, 434651743163⟩) (.splitEnd 333 (.splitEnd 296 (.splitStart 230 (.splitEnd 274 (.leaf ⟨202, 229, 259, 273, 147709903649⟩) (.leaf ⟨206, 229, 274, 295, 150914343867⟩)) (.splitEnd 278 (.splitEnd 268 (.splitStart 241 (.leaf ⟨233, 238, 257, 260, 142558241313⟩) (.splitStart 249 (.leaf ⟨241, 242, 264, 267, 142038147617⟩) (.leaf ⟨249, 250, 262, 263, 73300775185⟩))) (.splitStart 244 (.leaf ⟨232, 240, 268, 276, 78419010339⟩) (.leaf ⟨244, 248, 271, 274, 77882069266⟩))) (.splitStart 241 (.leaf ⟨230, 238, 278, 295, 146871161435⟩) (.splitEnd 287 (.leaf ⟨241, 253, 278, 286, 146600501779⟩) (.leaf ⟨247, 255, 287, 294, 82446524971⟩))))) (.leaf ⟨202, 255, 296, 332, 283823514187⟩)) (.leaf ⟨202, 255, 333, 431, 306078464955⟩)))

theorem join_7_10_s : Certified 7 10 false :=
  ⟨data_7_10_s, by decide +kernel⟩

private def data_7_11_s : Tree :=
(.splitStart 202 (.leaf ⟨80, 201, 257, 375, 426061874363⟩) (.splitEnd 336 (.splitEnd 295 (.splitStart 229 (.splitEnd 280 (.splitStart 216 (.leaf ⟨202, 215, 263, 278, 215390298811⟩) (.leaf ⟨216, 228, 259, 277, 142323425835⟩)) (.leaf ⟨203, 228, 280, 293, 146636155835⟩)) (.splitEnd 273 (.splitStart 239 (.splitEnd 269 (.splitStart 236 (.leaf ⟨229, 233, 257, 261, 142576067138⟩) (.leaf ⟨236, 238, 258, 260, 142558241313⟩)) (.leaf ⟨230, 235, 269, 272, 211294425915⟩)) (.splitStart 249 (.leaf ⟨239, 242, 264, 267, 215303266834⟩) (.splitEnd 269 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.leaf ⟨252, 253, 269, 272, 77865230609⟩)))) (.splitStart 244 (.leaf ⟨229, 240, 279, 294, 146349894443⟩) (.splitEnd 284 (.splitEnd 277 (.leaf ⟨246, 251, 273, 276, 146854253073⟩) (.leaf ⟨249, 255, 277, 283, 142558245666⟩)) (.leaf ⟨244, 250, 284, 292, 146618327595⟩))))) (.leaf ⟨202, 255, 295, 335, 253975868227⟩)) (.leaf ⟨202, 255, 336, 429, 322731490235⟩)))

theorem join_7_11_s : Certified 7 11 false :=
  ⟨data_7_11_s, by decide +kernel⟩

private def data_7_12_s : Tree :=
(.splitStart 203 (.leaf ⟨80, 202, 257, 376, 426061874107⟩) (.splitEnd 334 (.splitEnd 292 (.splitStart 228 (.splitEnd 276 (.leaf ⟨205, 225, 259, 275, 233054679602⟩) (.leaf ⟨204, 227, 276, 291, 150897640891⟩)) (.splitEnd 277 (.splitStart 242 (.splitStart 236 (.leaf ⟨228, 233, 257, 270, 142576067138⟩) (.splitEnd 267 (.leaf ⟨236, 238, 258, 260, 142558241313⟩) (.leaf ⟨237, 241, 267, 269, 215304249890⟩))) (.splitEnd 270 (.splitStart 249 (.leaf ⟨242, 248, 264, 266, 77865226514⟩) (.leaf ⟨249, 250, 262, 263, 73300775185⟩)) (.splitStart 251 (.leaf ⟨246, 247, 274, 275, 149000687906⟩) (.leaf ⟨251, 252, 270, 271, 142020252433⟩)))) (.splitStart 244 (.leaf ⟨228, 243, 278, 289, 146618332219⟩) (.splitEnd 284 (.leaf ⟨245, 255, 277, 283, 142323364386⟩) (.leaf ⟨244, 250, 284, 290, 284024775346⟩))))) (.leaf ⟨203, 255, 292, 333, 361888097075⟩)) (.leaf ⟨203, 255, 334, 431, 293203590075⟩)))

theorem join_7_12_s : Certified 7 12 false :=
  ⟨data_7_12_s, by decide +kernel⟩

private def data_7_13_s : Tree :=
(.splitStart 204 (.leaf ⟨80, 203, 257, 377, 322999366731⟩) (.splitEnd 333 (.splitEnd 296 (.splitStart 229 (.splitEnd 272 (.leaf ⟨205, 228, 259, 271, 147709903650⟩) (.leaf ⟨204, 227, 272, 292, 151181736747⟩)) (.splitEnd 277 (.splitStart 245 (.splitEnd 264 (.splitStart 236 (.leaf ⟨229, 233, 257, 261, 142576067138⟩) (.leaf ⟨236, 238, 258, 260, 142558241313⟩)) (.leaf ⟨239, 244, 264, 273, 77865230898⟩)) (.splitEnd 268 (.splitEnd 266 (.leaf ⟨249, 250, 262, 263, 73300775185⟩) (.leaf ⟨247, 248, 266, 267, 142021300498⟩)) (.splitStart 254 (.leaf ⟨245, 246, 268, 275, 146584703267⟩) (.splitEnd 276 (.leaf ⟨255, 255, 269, 269, 73569210641⟩) (.leaf ⟨254, 254, 276, 276, 142289735985⟩))))) (.splitStart 238 (.leaf ⟨230, 237, 277, 294, 146870571819⟩) (.splitEnd 292 (.splitStart 253 (.leaf ⟨238, 248, 280, 282, 146618389035⟩) (.leaf ⟨253, 255, 277, 289, 146871095571⟩)) (.leaf ⟨241, 252, 292, 295, 151182844699⟩))))) (.leaf ⟨205, 254, 296, 332, 288621740875⟩)) (.leaf ⟨204, 255, 333, 431, 288639138747⟩)))

theorem join_7_13_s : Certified 7 13 false :=
  ⟨data_7_13_s, by decide +kernel⟩

private def data_7_14_s : Tree :=
(.splitEnd 310 (.splitStart 177 (.leaf ⟨80, 176, 257, 309, 254280448955⟩) (.splitStart 217 (.leaf ⟨177, 216, 257, 309, 254011458339⟩) (.splitEnd 283 (.splitStart 235 (.splitEnd 269 (.splitStart 228 (.leaf ⟨217, 225, 259, 266, 78151557691⟩) (.splitEnd 262 (.leaf ⟨229, 233, 257, 261, 142576067138⟩) (.leaf ⟨228, 230, 262, 268, 219632772161⟩))) (.leaf ⟨218, 234, 269, 278, 146349957947⟩)) (.splitEnd 271 (.splitStart 242 (.splitEnd 267 (.leaf ⟨236, 238, 258, 260, 142558241313⟩) (.leaf ⟨235, 241, 267, 269, 86220349986⟩)) (.splitStart 250 (.splitStart 249 (.leaf ⟨242, 242, 264, 264, 77595812385⟩) (.leaf ⟨249, 249, 263, 263, 73300775185⟩)) (.splitEnd 268 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 268, 268, 142037029169⟩)))) (.splitStart 247 (.leaf ⟨239, 246, 273, 281, 146333053475⟩) (.splitEnd 279 (.splitEnd 278 (.leaf ⟨253, 253, 271, 271, 146315284755⟩) (.leaf ⟨248, 248, 278, 278, 146869985579⟩)) (.leaf ⟨247, 254, 279, 282, 215320961554⟩))))) (.splitStart 240 (.leaf ⟨217, 238, 283, 309, 155210359483⟩) (.leaf ⟨240, 255, 283, 309, 146603713075⟩))))) (.leaf ⟨142, 255, 310, 435, 224198407611⟩))

theorem join_7_14_s : Certified 7 14 false :=
  ⟨data_7_14_s, by decide +kernel⟩

private def data_7_15_s : Tree :=
(.splitStart 202 (.leaf ⟨80, 201, 257, 377, 254548320955⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 229 (.splitEnd 274 (.leaf ⟨203, 228, 259, 273, 147693191970⟩) (.leaf ⟨202, 227, 274, 294, 155711645115⟩)) (.splitEnd 276 (.splitStart 240 (.splitEnd 267 (.splitStart 236 (.leaf ⟨229, 233, 257, 261, 142576067138⟩) (.leaf ⟨236, 238, 258, 260, 142558241313⟩)) (.leaf ⟨232, 239, 267, 275, 82160329523⟩)) (.splitEnd 268 (.splitStart 249 (.leaf ⟨241, 242, 264, 265, 142288822817⟩) (.leaf ⟨249, 250, 262, 263, 73300775185⟩)) (.leaf ⟨240, 247, 268, 273, 81925316914⟩))) (.splitStart 246 (.leaf ⟨229, 245, 276, 294, 284294259491⟩) (.leaf ⟨246, 254, 278, 292, 215337865778⟩)))) (.leaf ⟨202, 255, 295, 333, 215640846923⟩)) (.leaf ⟨202, 255, 334, 428, 288655915963⟩)))

theorem join_7_15_s : Certified 7 15 false :=
  ⟨data_7_15_s, by decide +kernel⟩

private def data_7_16_s : Tree :=
(.splitStart 203 (.leaf ⟨80, 202, 257, 376, 297749656507⟩) (.splitEnd 334 (.splitEnd 296 (.splitStart 228 (.splitEnd 274 (.leaf ⟨205, 225, 259, 273, 146752680498⟩) (.leaf ⟨203, 227, 274, 295, 219885554475⟩)) (.splitEnd 277 (.splitStart 242 (.splitEnd 261 (.leaf ⟨233, 238, 257, 260, 142558241313⟩) (.leaf ⟨228, 237, 261, 274, 146349957666⟩)) (.splitStart 250 (.splitEnd 270 (.splitStart 249 (.leaf ⟨242, 242, 264, 264, 77595812385⟩) (.leaf ⟨249, 249, 263, 263, 73300775185⟩)) (.leaf ⟨246, 248, 270, 272, 81891758354⟩)) (.splitEnd 268 (.splitEnd 267 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨251, 251, 267, 267, 73300779281⟩)) (.leaf ⟨254, 255, 268, 269, 77595808017⟩)))) (.splitStart 239 (.leaf ⟨228, 238, 277, 290, 146871099947⟩) (.leaf ⟨239, 253, 277, 295, 215068386098⟩)))) (.leaf ⟨203, 255, 296, 333, 224448951355⟩)) (.leaf ⟨203, 255, 334, 426, 224233503675⟩)))

theorem join_7_16_s : Certified 7 16 false :=
  ⟨data_7_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (7 : Fin 17) ≠ b) : Certified 7 b false := by
  have hv : b.val ≠ 7 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 10 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_7_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_7_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_7_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_7_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_7_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_7_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_7_6_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_7_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_7_9_s
  · have he : b = (10 : Fin 17) := Fin.ext h10
    subst b
    exact join_7_10_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_7_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_7_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_7_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_7_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_7_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_7_16_s

theorem interior : Certified 7 (nextLetter 7) true := join_7_8_i
end Tangrams.Certificate.Row7
