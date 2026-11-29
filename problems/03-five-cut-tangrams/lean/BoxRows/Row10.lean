import BoxCheckData
set_option maxHeartbeats 0
set_option maxRecDepth 32768
set_option exponentiation.threshold 65536
namespace Tangrams.Certificate.Row10
open Tangrams.Boxes

private def data_10_0_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 376, 357343392955⟩) (.splitEnd 333 (.splitEnd 294 (.splitStart 229 (.leaf ⟨202, 228, 258, 293, 146869989942⟩) (.splitEnd 279 (.splitStart 240 (.splitEnd 270 (.splitEnd 266 (.splitStart 239 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨239, 239, 265, 265, 142039130914⟩)) (.leaf ⟨232, 235, 266, 269, 73871266603⟩)) (.leaf ⟨230, 237, 270, 273, 215321620786⟩)) (.splitEnd 267 (.splitStart 246 (.splitStart 245 (.leaf ⟨240, 240, 264, 264, 73854423323⟩) (.leaf ⟨245, 245, 261, 261, 73569211155⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 244 (.leaf ⟨240, 243, 267, 278, 284039459107⟩) (.splitStart 255 (.leaf ⟨244, 244, 268, 268, 78132687138⟩) (.leaf ⟨255, 255, 271, 271, 81890709794⟩))))) (.splitStart 247 (.leaf ⟨229, 246, 279, 293, 150897602866⟩) (.leaf ⟨247, 254, 281, 291, 146870055730⟩)))) (.leaf ⟨202, 255, 294, 332, 150932239171⟩)) (.leaf ⟨202, 255, 333, 425, 219904981947⟩)))

theorem join_10_0_s : Certified 10 0 false :=
  ⟨data_10_0_s, by decide +kernel⟩

private def data_10_1_s : Tree :=
(.splitStart 205 (.leaf ⟨77, 204, 257, 367, 361655153467⟩) (.splitEnd 334 (.splitEnd 299 (.splitStart 229 (.splitEnd 279 (.splitStart 218 (.leaf ⟨205, 217, 263, 277, 150913299131⟩) (.leaf ⟨218, 228, 258, 268, 142575084101⟩)) (.leaf ⟨206, 228, 279, 298, 215590580923⟩)) (.splitEnd 275 (.splitStart 245 (.splitEnd 271 (.splitEnd 264 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨229, 240, 264, 269, 82712928802⟩)) (.leaf ⟨232, 241, 271, 274, 215322077969⟩)) (.splitEnd 267 (.splitEnd 262 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.leaf ⟨248, 250, 262, 266, 73300840721⟩)) (.splitStart 252 (.leaf ⟨247, 251, 267, 269, 142288753169⟩) (.splitEnd 274 (.leaf ⟨252, 252, 268, 268, 73569210897⟩) (.leaf ⟨254, 254, 274, 274, 81891758354⟩))))) (.splitStart 243 (.leaf ⟨229, 242, 275, 295, 219615996706⟩) (.splitEnd 289 (.splitEnd 281 (.leaf ⟨250, 255, 275, 280, 82427646481⟩) (.leaf ⟨244, 251, 281, 288, 146610991649⟩)) (.leaf ⟨243, 249, 289, 298, 151702942251⟩))))) (.leaf ⟨205, 255, 299, 333, 151484936755⟩)) (.leaf ⟨205, 255, 334, 433, 361636805563⟩)))

theorem join_10_1_s : Certified 10 1 false :=
  ⟨data_10_1_s, by decide +kernel⟩

private def data_10_2_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 374, 365948023883⟩) (.splitEnd 337 (.splitEnd 297 (.splitStart 228 (.splitEnd 277 (.leaf ⟨204, 227, 258, 276, 146888860228⟩) (.leaf ⟨203, 227, 277, 296, 284578493371⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 270 (.splitStart 231 (.leaf ⟨228, 228, 260, 260, 82429747779⟩) (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨240, 240, 264, 264, 73854423323⟩))) (.leaf ⟨232, 241, 270, 275, 73871266612⟩)) (.splitEnd 269 (.splitStart 246 (.splitEnd 268 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨242, 242, 268, 268, 760495612465⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 252 (.leaf ⟨243, 244, 269, 274, 116250452514⟩) (.leaf ⟨252, 253, 272, 273, 77865296145⟩)))) (.splitStart 238 (.leaf ⟨228, 237, 276, 288, 219900232267⟩) (.splitEnd 287 (.splitStart 246 (.leaf ⟨238, 239, 277, 280, 253708276267⟩) (.splitEnd 284 (.leaf ⟨254, 254, 276, 276, 142305534481⟩) (.leaf ⟨246, 247, 284, 285, 288587199019⟩))) (.leaf ⟨238, 255, 287, 296, 224197292594⟩))))) (.leaf ⟨204, 254, 297, 336, 215859086411⟩)) (.leaf ⟨203, 255, 337, 434, 288899185595⟩)))

theorem join_10_2_s : Certified 10 2 false :=
  ⟨data_10_2_s, by decide +kernel⟩

private def data_10_3_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 382, 357343450299⟩) (.splitEnd 334 (.splitEnd 295 (.splitStart 230 (.splitEnd 277 (.splitStart 220 (.leaf ⟨203, 218, 262, 272, 219617043643⟩) (.splitEnd 266 (.leaf ⟨223, 228, 258, 261, 82178089539⟩) (.leaf ⟨220, 229, 266, 276, 151416676939⟩))) (.leaf ⟨206, 228, 277, 294, 223912080059⟩)) (.splitEnd 276 (.splitStart 245 (.splitEnd 269 (.splitStart 240 (.leaf ⟨230, 231, 257, 268, 142576001828⟩) (.leaf ⟨240, 241, 264, 265, 73302876945⟩)) (.leaf ⟨231, 237, 269, 275, 223643574804⟩)) (.splitEnd 267 (.splitStart 250 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.splitEnd 266 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 266, 266, 142020251921⟩))) (.splitStart 253 (.leaf ⟨247, 248, 267, 270, 73317556753⟩) (.splitEnd 275 (.leaf ⟨255, 255, 269, 269, 77612519697⟩) (.leaf ⟨253, 253, 275, 275, 77613568289⟩))))) (.splitStart 240 (.leaf ⟨230, 239, 285, 293, 219617174203⟩) (.splitEnd 284 (.leaf ⟨243, 249, 276, 281, 146870051363⟩) (.leaf ⟨240, 255, 284, 294, 146602598946⟩))))) (.leaf ⟨203, 255, 295, 333, 292681855539⟩)) (.leaf ⟨203, 255, 334, 435, 222050368443⟩)))

theorem join_10_3_s : Certified 10 3 false :=
  ⟨data_10_3_s, by decide +kernel⟩

private def data_10_4_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 372, 358147667019⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 229 (.splitEnd 276 (.splitStart 218 (.leaf ⟨203, 217, 263, 273, 215337808571⟩) (.leaf ⟨218, 228, 258, 271, 142575084101⟩)) (.leaf ⟨203, 228, 276, 293, 220690326315⟩)) (.splitEnd 275 (.splitStart 245 (.splitEnd 267 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨240, 241, 264, 265, 73302876945⟩)) (.leaf ⟨229, 239, 267, 274, 223895233042⟩)) (.splitEnd 267 (.splitStart 250 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.splitEnd 266 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 266, 266, 142020251921⟩))) (.splitStart 251 (.leaf ⟨247, 248, 267, 270, 73302872593⟩) (.splitStart 254 (.leaf ⟨251, 251, 271, 271, 77595750673⟩) (.leaf ⟨254, 254, 272, 272, 146853138707⟩))))) (.splitStart 241 (.leaf ⟨229, 237, 275, 294, 220302881571⟩) (.splitEnd 287 (.splitStart 253 (.leaf ⟨244, 249, 276, 281, 220688625939⟩) (.splitEnd 283 (.leaf ⟨253, 253, 275, 275, 219346440497⟩) (.leaf ⟨255, 255, 283, 283, 78973899282⟩))) (.leaf ⟨241, 247, 287, 293, 220707664178⟩))))) (.leaf ⟨203, 255, 295, 331, 215610504755⟩)) (.leaf ⟨203, 255, 332, 425, 220188097467⟩)))

theorem join_10_4_s : Certified 10 4 false :=
  ⟨data_10_4_s, by decide +kernel⟩

private def data_10_5_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 376, 288656467131⟩) (.splitEnd 331 (.splitEnd 295 (.splitStart 229 (.splitEnd 277 (.splitStart 217 (.leaf ⟨206, 216, 264, 276, 219917984955⟩) (.splitStart 225 (.leaf ⟨217, 223, 261, 263, 142575084091⟩) (.leaf ⟨225, 228, 258, 269, 155192533571⟩))) (.leaf ⟨202, 227, 277, 294, 292916769723⟩)) (.splitEnd 276 (.splitStart 242 (.splitEnd 272 (.splitEnd 264 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨239, 240, 264, 271, 215035945746⟩)) (.leaf ⟨230, 237, 272, 275, 292631032114⟩)) (.splitEnd 268 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 253 (.leaf ⟨242, 243, 268, 269, 73854489635⟩) (.leaf ⟨253, 255, 273, 275, 77595808033⟩)))) (.splitStart 244 (.leaf ⟨229, 241, 276, 293, 288622785330⟩) (.splitEnd 289 (.leaf ⟨248, 254, 276, 279, 146635100689⟩) (.leaf ⟨244, 253, 289, 294, 146602664507⟩))))) (.leaf ⟨202, 255, 295, 330, 150915986227⟩)) (.leaf ⟨203, 255, 331, 431, 288889748411⟩)))

theorem join_10_5_s : Certified 10 5 false :=
  ⟨data_10_5_s, by decide +kernel⟩

private def data_10_6_s : Tree :=
(.splitStart 201 (.leaf ⟨77, 200, 257, 372, 365964895675⟩) (.splitEnd 333 (.splitEnd 295 (.splitStart 226 (.leaf ⟨201, 225, 261, 294, 220690785348⟩) (.splitEnd 276 (.splitStart 241 (.splitEnd 264 (.leaf ⟨226, 231, 257, 260, 142590812708⟩) (.splitStart 237 (.leaf ⟨226, 236, 272, 274, 421488898578⟩) (.leaf ⟨237, 240, 264, 271, 150878708498⟩))) (.splitEnd 266 (.splitStart 246 (.splitStart 245 (.leaf ⟨241, 241, 265, 265, 73302876945⟩) (.leaf ⟨245, 245, 261, 261, 73569211155⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 248 (.splitEnd 275 (.leaf ⟨242, 242, 266, 266, 215034704689⟩) (.leaf ⟨243, 243, 275, 275, 163781419363⟩)) (.splitStart 255 (.leaf ⟨248, 248, 270, 270, 142021300500⟩) (.residual 255 16))))) (.splitStart 240 (.leaf ⟨227, 239, 276, 291, 151970296370⟩) (.splitStart 249 (.leaf ⟨240, 248, 282, 293, 155192074772⟩) (.leaf ⟨249, 255, 281, 294, 155208393250⟩))))) (.leaf ⟨201, 255, 295, 332, 159772844859⟩)) (.leaf ⟨201, 255, 333, 425, 224466287547⟩)))

theorem join_10_6_s : Certified 10 6 false :=
  ⟨data_10_6_s, by decide +kernel⟩

private def data_10_7_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 376, 292917957819⟩) (.splitEnd 336 (.splitEnd 298 (.splitStart 228 (.leaf ⟨203, 227, 258, 296, 223912010818⟩) (.splitEnd 278 (.splitStart 243 (.splitEnd 266 (.splitStart 240 (.leaf ⟨228, 231, 257, 260, 142590812708⟩) (.leaf ⟨240, 241, 264, 265, 73302876945⟩)) (.leaf ⟨229, 238, 266, 277, 215337804065⟩)) (.splitEnd 271 (.splitStart 246 (.splitEnd 267 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨243, 243, 267, 267, 215034704163⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 249 (.leaf ⟨247, 248, 272, 277, 215052526113⟩) (.splitStart 255 (.leaf ⟨249, 249, 273, 273, 210741826082⟩) (.leaf ⟨255, 255, 271, 271, 142288687633⟩))))) (.splitStart 242 (.leaf ⟨228, 241, 278, 295, 215589532715⟩) (.leaf ⟨242, 254, 278, 292, 146601619985⟩)))) (.leaf ⟨203, 255, 298, 335, 288370078779⟩)) (.leaf ⟨203, 255, 336, 432, 219928050619⟩)))

theorem join_10_7_s : Certified 10 7 false :=
  ⟨data_10_7_s, by decide +kernel⟩

private def data_10_8_s : Tree :=
(.splitStart 201 (.leaf ⟨77, 200, 257, 379, 292919915963⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 228 (.splitEnd 278 (.leaf ⟨201, 227, 258, 277, 147156247633⟩) (.leaf ⟨201, 223, 278, 295, 224197293243⟩)) (.splitEnd 277 (.splitStart 240 (.splitEnd 273 (.splitEnd 269 (.leaf ⟨228, 231, 257, 260, 142590812708⟩) (.leaf ⟨231, 232, 269, 270, 279495979835⟩)) (.leaf ⟨230, 237, 273, 276, 219868832434⟩)) (.splitStart 246 (.splitEnd 271 (.splitStart 245 (.leaf ⟨240, 240, 264, 264, 73854423323⟩) (.leaf ⟨245, 245, 261, 261, 73569211155⟩)) (.leaf ⟨243, 244, 271, 272, 82159145763⟩)) (.splitEnd 273 (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩)) (.leaf ⟨253, 255, 273, 275, 146585755937⟩)))) (.splitStart 240 (.leaf ⟨228, 239, 277, 296, 151315956530⟩) (.splitStart 250 (.leaf ⟨240, 249, 284, 290, 77648311083⟩) (.leaf ⟨250, 254, 278, 288, 146334097713⟩))))) (.leaf ⟨201, 255, 297, 334, 293167445051⟩)) (.leaf ⟨201, 255, 335, 422, 498826197947⟩)))

theorem join_10_8_s : Certified 10 8 false :=
  ⟨data_10_8_s, by decide +kernel⟩

private def data_10_9_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 380, 361938269259⟩) (.splitEnd 335 (.splitEnd 298 (.splitStart 227 (.leaf ⟨204, 226, 258, 297, 150897566772⟩) (.splitEnd 276 (.splitStart 244 (.splitEnd 269 (.splitStart 231 (.leaf ⟨227, 228, 259, 260, 82429747779⟩) (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨240, 240, 264, 264, 73854423323⟩))) (.leaf ⟨233, 243, 269, 275, 146869981987⟩)) (.splitEnd 267 (.splitEnd 262 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.leaf ⟨248, 250, 262, 266, 73300840721⟩)) (.splitStart 252 (.splitStart 251 (.leaf ⟨244, 244, 274, 274, 146601546267⟩) (.leaf ⟨251, 251, 267, 267, 73300779281⟩)) (.splitEnd 275 (.leaf ⟨252, 252, 268, 268, 73569210897⟩) (.leaf ⟨253, 253, 275, 275, 146617209121⟩))))) (.splitStart 238 (.leaf ⟨227, 237, 276, 296, 220422418747⟩) (.splitEnd 288 (.splitStart 249 (.leaf ⟨239, 248, 279, 284, 82982412834⟩) (.leaf ⟨249, 255, 283, 285, 163497455921⟩)) (.leaf ⟨238, 249, 288, 297, 146604766523⟩))))) (.leaf ⟨203, 255, 298, 334, 284595399475⟩)) (.leaf ⟨203, 255, 335, 433, 219911273403⟩)))

theorem join_10_9_s : Certified 10 9 false :=
  ⟨data_10_9_s, by decide +kernel⟩

private def data_10_11_s : Tree :=
(.splitStart 201 (.leaf ⟨77, 200, 257, 374, 288613475771⟩) (.splitEnd 332 (.splitEnd 295 (.splitStart 228 (.leaf ⟨202, 227, 258, 293, 219885478978⟩) (.splitEnd 273 (.splitStart 243 (.splitStart 233 (.splitEnd 270 (.leaf ⟨228, 231, 257, 260, 142590812708⟩) (.leaf ⟨229, 230, 270, 271, 142608642619⟩)) (.leaf ⟨233, 242, 264, 269, 82159219490⟩)) (.splitEnd 268 (.splitStart 246 (.splitEnd 267 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨243, 243, 267, 267, 82159145779⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.leaf ⟨244, 253, 268, 272, 77865230609⟩))) (.splitStart 243 (.leaf ⟨228, 242, 276, 294, 150930139938⟩) (.splitEnd 288 (.splitStart 251 (.leaf ⟨248, 249, 274, 275, 146853142802⟩) (.splitStart 255 (.leaf ⟨251, 251, 273, 273, 146853138705⟩) (.leaf ⟨255, 255, 277, 277, 211009286433⟩))) (.leaf ⟨243, 250, 288, 293, 146602599211⟩))))) (.leaf ⟨201, 255, 295, 331, 155996791867⟩)) (.leaf ⟨201, 255, 332, 429, 365681163195⟩)))

theorem join_10_11_s : Certified 10 11 false :=
  ⟨data_10_11_s, by decide +kernel⟩

private def data_10_11_i : Tree :=
(.splitStart 79 (.splitEnd 136 (.splitEnd 94 (.splitEnd 68 (.splitStart 17 (.splitEnd 46 (.splitEnd 35 (.splitEnd 26 (.splitStart 11 (.leaf ⟨5, 5, 21, 21, 146583658770⟩) (.leaf ⟨11, 12, 24, 25, 73300775185⟩)) (.leaf ⟨4, 10, 26, 30, 73318670610⟩)) (.splitStart 12 (.leaf ⟨1, 7, 35, 45, 760781869857⟩) (.leaf ⟨12, 16, 41, 44, 77630345762⟩))) (.leaf ⟨0, 15, 46, 67, 149000819250⟩)) (.splitStart 27 (.splitEnd 53 (.splitEnd 40 (.splitStart 18 (.leaf ⟨17, 17, 37, 37, 77630345761⟩) (.leaf ⟨18, 19, 38, 39, 210756641043⟩)) (.splitEnd 42 (.leaf ⟨20, 20, 40, 40, 210756641042⟩) (.splitEnd 52 (.leaf ⟨24, 24, 42, 42, 77629362482⟩) (.leaf ⟨26, 26, 52, 52, 77596795419⟩)))) (.leaf ⟨19, 25, 53, 67, 151166198292⟩)) (.splitStart 34 (.splitEnd 56 (.leaf ⟨31, 33, 47, 49, 142037029393⟩) (.leaf ⟨27, 30, 56, 62, 150628159762⟩)) (.splitStart 40 (.splitEnd 60 (.leaf ⟨35, 35, 51, 51, 73569276178⟩) (.splitStart 39 (.leaf ⟨34, 34, 60, 60, 284056232469⟩) (.leaf ⟨39, 39, 63, 63, 215052596003⟩))) (.splitStart 46 (.splitStart 45 (.leaf ⟨40, 40, 64, 64, 77613642530⟩) (.leaf ⟨45, 45, 65, 65, 73301828146⟩)) (.splitStart 53 (.leaf ⟨46, 46, 66, 66, 73318605361⟩) (.leaf ⟨53, 53, 67, 67, 142020256033⟩))))))) (.splitStart 35 (.leaf ⟨0, 33, 68, 93, 146870119219⟩) (.splitStart 51 (.splitEnd 78 (.splitEnd 73 (.leaf ⟨47, 49, 69, 72, 142021366322⟩) (.leaf ⟨43, 45, 73, 77, 146332066331⟩)) (.leaf ⟨35, 50, 78, 93, 215322137394⟩)) (.splitEnd 80 (.splitStart 57 (.splitEnd 76 (.leaf ⟨54, 54, 68, 68, 77595742738⟩) (.leaf ⟨55, 56, 76, 79, 77613572641⟩)) (.splitStart 64 (.leaf ⟨57, 57, 75, 75, 77595808290⟩) (.leaf ⟨64, 65, 77, 78, 73300775441⟩))) (.splitStart 58 (.leaf ⟨51, 54, 89, 92, 150914409003⟩) (.splitEnd 92 (.leaf ⟨58, 61, 80, 91, 146600497426⟩) (.leaf ⟨68, 69, 92, 93, 73603952945⟩))))))) (.splitStart 39 (.leaf ⟨0, 38, 94, 135, 147241284907⟩) (.splitStart 59 (.splitEnd 115 (.splitEnd 103 (.leaf ⟨39, 56, 94, 102, 146887881394⟩) (.leaf ⟨42, 57, 103, 114, 241092023339⟩)) (.leaf ⟨39, 58, 115, 133, 150913889211⟩)) (.splitEnd 113 (.splitStart 67 (.leaf ⟨59, 65, 96, 111, 146618393141⟩) (.splitEnd 102 (.leaf ⟨76, 78, 94, 97, 73569211410⟩) (.leaf ⟨67, 75, 102, 110, 142306587186⟩))) (.leaf ⟨60, 78, 113, 133, 215359824196⟩))))) (.leaf ⟨0, 78, 136, 256, 301826593883⟩)) (.splitEnd 208 (.splitEnd 171 (.splitEnd 149 (.splitEnd 132 (.splitEnd 122 (.splitEnd 107 (.splitEnd 101 (.splitStart 82 (.leaf ⟨79, 79, 95, 95, 142021300497⟩) (.splitStart 86 (.leaf ⟨82, 82, 100, 100, 77612585250⟩) (.leaf ⟨86, 86, 98, 98, 73300775185⟩))) (.leaf ⟨83, 85, 101, 105, 146315289105⟩)) (.splitEnd 115 (.splitEnd 108 (.leaf ⟨91, 91, 107, 107, 73317617938⟩) (.leaf ⟨90, 92, 108, 110, 77613572370⟩)) (.leaf ⟨87, 93, 115, 121, 352491545121⟩))) (.splitStart 95 (.leaf ⟨79, 94, 122, 130, 289139729442⟩) (.splitEnd 125 (.splitStart 100 (.leaf ⟨98, 98, 124, 124, 76001972754⟩) (.splitStart 101 (.leaf ⟨100, 100, 122, 122, 417988677921⟩) (.leaf ⟨101, 101, 123, 123, 94843769106⟩))) (.splitEnd 129 (.splitStart 99 (.leaf ⟨96, 96, 126, 126, 94843773506⟩) (.leaf ⟨99, 99, 125, 125, 73469600034⟩)) (.leaf ⟨95, 97, 129, 131, 154949198401⟩))))) (.splitStart 109 (.splitStart 92 (.leaf ⟨81, 89, 134, 146, 288401736251⟩) (.splitEnd 140 (.leaf ⟨102, 104, 132, 134, 146583695890⟩) (.leaf ⟨92, 98, 140, 148, 215624081755⟩))) (.splitStart 118 (.splitStart 112 (.leaf ⟨109, 111, 139, 141, 142039232787⟩) (.leaf ⟨112, 117, 138, 145, 73337606434⟩)) (.splitStart 121 (.splitEnd 143 (.leaf ⟨120, 120, 136, 136, 73587040529⟩) (.leaf ⟨118, 119, 143, 144, 142038282514⟩)) (.splitEnd 147 (.splitEnd 146 (.leaf ⟨121, 121, 137, 137, 73318666769⟩) (.leaf ⟨124, 124, 146, 146, 142842339906⟩)) (.leaf ⟨130, 131, 147, 148, 77596856594⟩)))))) (.splitStart 119 (.splitStart 98 (.leaf ⟨79, 97, 149, 170, 288622846651⟩) (.leaf ⟨98, 118, 152, 168, 155745207315⟩)) (.splitStart 132 (.splitEnd 159 (.leaf ⟨122, 129, 149, 155, 142040240419⟩) (.leaf ⟨119, 131, 159, 170, 215337947682⟩)) (.splitStart 144 (.splitEnd 159 (.splitEnd 157 (.leaf ⟨132, 132, 152, 152, 142039130386⟩) (.leaf ⟨134, 135, 157, 158, 279727718673⟩)) (.splitStart 142 (.leaf ⟨132, 133, 165, 168, 280265769250⟩) (.splitEnd 166 (.leaf ⟨143, 143, 159, 159, 210741825810⟩) (.leaf ⟨142, 142, 166, 166, 348715561252⟩)))) (.splitEnd 163 (.splitStart 145 (.leaf ⟨144, 144, 160, 160, 210741825809⟩) (.splitStart 146 (.leaf ⟨145, 145, 161, 161, 81890840849⟩) (.leaf ⟨146, 146, 162, 162, 142557131025⟩))) (.splitEnd 168 (.splitStart 148 (.leaf ⟨147, 147, 163, 163, 77629297425⟩) (.leaf ⟨148, 148, 164, 164, 73571307825⟩)) (.leaf ⟨151, 152, 168, 169, 81908539665⟩))))))) (.splitStart 126 (.leaf ⟨79, 125, 171, 207, 223929914427⟩) (.splitStart 153 (.splitEnd 190 (.splitStart 138 (.leaf ⟨129, 136, 171, 187, 73620788027⟩) (.splitStart 141 (.leaf ⟨138, 140, 172, 177, 210759729451⟩) (.leaf ⟨141, 149, 171, 182, 73620721939⟩))) (.leaf ⟨126, 152, 190, 204, 82998149698⟩)) (.splitStart 165 (.splitEnd 189 (.splitStart 157 (.leaf ⟨153, 156, 185, 188, 78703047458⟩) (.splitStart 158 (.leaf ⟨157, 157, 187, 187, 116804104993⟩) (.splitStart 164 (.leaf ⟨158, 158, 184, 184, 146618258226⟩) (.leaf ⟨164, 164, 182, 182, 146315288850⟩)))) (.splitEnd 205 (.splitStart 160 (.leaf ⟨155, 155, 189, 189, 227920916763⟩) (.leaf ⟨160, 163, 191, 194, 227936645395⟩)) (.leaf ⟨153, 155, 205, 207, 228209273627⟩))) (.splitStart 174 (.splitEnd 201 (.splitEnd 193 (.leaf ⟨165, 165, 183, 183, 77866279185⟩) (.splitStart 173 (.leaf ⟨167, 167, 193, 193, 78199788849⟩) (.leaf ⟨173, 173, 197, 197, 78166168083⟩))) (.leaf ⟨165, 170, 201, 204, 142091559234⟩)) (.splitStart 183 (.splitEnd 199 (.splitStart 178 (.leaf ⟨174, 174, 196, 196, 77612519954⟩) (.leaf ⟨178, 178, 192, 192, 142020251922⟩)) (.leaf ⟨176, 177, 199, 200, 142087364882⟩)) (.splitStart 186 (.splitStart 185 (.leaf ⟨183, 183, 203, 203, 74122859553⟩) (.leaf ⟨185, 185, 205, 205, 142023463189⟩)) (.splitStart 189 (.leaf ⟨186, 186, 206, 206, 142023463188⟩) (.leaf ⟨189, 189, 207, 207, 73317556498⟩))))))))) (.splitStart 149 (.leaf ⟨79, 148, 208, 256, 151215623099⟩) (.splitStart 184 (.splitEnd 233 (.splitStart 167 (.leaf ⟨149, 166, 208, 232, 151182857051⟩) (.splitEnd 219 (.leaf ⟨167, 177, 209, 218, 150946780499⟩) (.leaf ⟨170, 183, 219, 230, 219901273010⟩))) (.leaf ⟨149, 183, 233, 256, 151584387931⟩)) (.splitStart 203 (.splitEnd 231 (.splitStart 194 (.splitEnd 221 (.splitEnd 210 (.leaf ⟨190, 190, 208, 208, 142021304849⟩) (.splitStart 193 (.leaf ⟨188, 188, 210, 210, 142021304851⟩) (.leaf ⟨193, 193, 215, 215, 142305464866⟩))) (.leaf ⟨184, 192, 221, 226, 78419005778⟩)) (.splitEnd 216 (.splitStart 199 (.leaf ⟨197, 197, 211, 211, 142021300498⟩) (.splitStart 200 (.leaf ⟨199, 199, 213, 213, 73569276177⟩) (.leaf ⟨200, 200, 214, 214, 142037033233⟩))) (.splitStart 196 (.leaf ⟨194, 195, 216, 217, 77613568290⟩) (.splitStart 202 (.leaf ⟨196, 196, 218, 218, 77613568289⟩) (.residual 202 18))))) (.leaf ⟨184, 202, 231, 256, 223927743011⟩)) (.splitStart 218 (.splitEnd 240 (.splitEnd 236 (.splitStart 210 (.leaf ⟨203, 203, 229, 229, 146315391250⟩) (.splitStart 211 (.leaf ⟨210, 210, 234, 234, 349253542178⟩) (.residual 211 24))) (.splitStart 209 (.leaf ⟨207, 208, 238, 239, 159251702052⟩) (.leaf ⟨209, 212, 236, 237, 159251571218⟩))) (.splitEnd 247 (.splitStart 206 (.leaf ⟨205, 205, 241, 241, 146650965019⟩) (.splitStart 216 (.leaf ⟨206, 206, 240, 240, 146650964913⟩) (.leaf ⟨216, 216, 242, 242, 146650964513⟩))) (.leaf ⟨203, 210, 247, 256, 150898807986⟩))) (.splitStart 225 (.splitEnd 249 (.splitStart 223 (.leaf ⟨220, 220, 248, 248, 142826676657⟩) (.leaf ⟨223, 224, 244, 245, 142288757523⟩)) (.splitStart 221 (.leaf ⟨218, 219, 249, 250, 142826615218⟩) (.splitStart 222 (.leaf ⟨221, 221, 251, 251, 142826819876⟩) (.leaf ⟨222, 222, 252, 252, 211025020181⟩)))) (.splitStart 233 (.splitStart 228 (.leaf ⟨225, 225, 243, 243, 77596795410⟩) (.leaf ⟨228, 229, 246, 247, 77865296146⟩)) (.splitStart 237 (.leaf ⟨233, 234, 253, 254, 219329667347⟩) (.leaf ⟨237, 238, 255, 256, 150643740961⟩))))))))))

theorem join_10_11_i : Certified 10 11 true :=
  ⟨data_10_11_i, by decide +kernel⟩

private def data_10_12_s : Tree :=
(.splitStart 204 (.leaf ⟨77, 203, 257, 375, 361654170683⟩) (.splitEnd 337 (.splitEnd 297 (.splitStart 228 (.leaf ⟨204, 227, 258, 296, 215858947153⟩) (.splitEnd 279 (.splitStart 245 (.splitEnd 274 (.splitStart 240 (.leaf ⟨228, 231, 257, 260, 142590812708⟩) (.leaf ⟨240, 241, 264, 269, 142020330257⟩)) (.leaf ⟨230, 238, 274, 278, 147405881915⟩)) (.splitEnd 271 (.splitEnd 262 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.splitEnd 270 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 270, 270, 142020256273⟩))) (.splitStart 251 (.leaf ⟨248, 249, 272, 273, 73300779539⟩) (.splitEnd 277 (.leaf ⟨251, 251, 271, 271, 73300783377⟩) (.leaf ⟨255, 255, 277, 277, 142306513186⟩))))) (.splitStart 245 (.leaf ⟨228, 240, 279, 295, 151216407067⟩) (.splitEnd 288 (.splitStart 253 (.leaf ⟨245, 250, 286, 287, 223909979314⟩) (.leaf ⟨253, 254, 279, 282, 150879736099⟩)) (.leaf ⟨246, 252, 288, 296, 151433335729⟩))))) (.leaf ⟨204, 255, 297, 336, 226328007475⟩)) (.leaf ⟨204, 255, 337, 431, 150923361211⟩)))

theorem join_10_12_s : Certified 10 12 false :=
  ⟨data_10_12_s, by decide +kernel⟩

private def data_10_13_s : Tree :=
(.splitStart 202 (.leaf ⟨77, 201, 257, 380, 220203398331⟩) (.splitEnd 330 (.splitEnd 294 (.splitStart 229 (.splitEnd 275 (.leaf ⟨206, 228, 258, 274, 211294560837⟩) (.leaf ⟨202, 228, 275, 293, 215591629499⟩)) (.splitEnd 277 (.splitStart 240 (.splitEnd 270 (.splitEnd 268 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨236, 237, 268, 269, 142573904187⟩)) (.leaf ⟨234, 239, 270, 276, 184986837554⟩)) (.splitEnd 269 (.splitStart 246 (.splitStart 245 (.leaf ⟨240, 240, 264, 264, 73854423323⟩) (.leaf ⟨245, 245, 261, 261, 73569211155⟩)) (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))) (.splitStart 254 (.leaf ⟨243, 244, 273, 274, 77623005986⟩) (.splitEnd 276 (.leaf ⟨255, 255, 269, 269, 73569210641⟩) (.leaf ⟨254, 254, 276, 276, 142289735985⟩))))) (.splitStart 240 (.leaf ⟨229, 238, 277, 290, 150914417211⟩) (.splitEnd 286 (.leaf ⟨247, 253, 277, 285, 215605121809⟩) (.leaf ⟨240, 255, 286, 293, 215322079811⟩))))) (.leaf ⟨202, 254, 294, 328, 215356748628⟩)) (.leaf ⟨202, 255, 330, 431, 288890796987⟩)))

theorem join_10_13_s : Certified 10 13 false :=
  ⟨data_10_13_s, by decide +kernel⟩

private def data_10_14_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 374, 288892409019⟩) (.splitEnd 332 (.splitEnd 294 (.splitStart 229 (.splitEnd 277 (.splitStart 218 (.leaf ⟨203, 217, 263, 276, 150913299131⟩) (.splitEnd 262 (.leaf ⟨223, 228, 258, 261, 82178089539⟩) (.leaf ⟨218, 225, 262, 274, 283788853803⟩))) (.leaf ⟨206, 223, 277, 293, 147155266491⟩)) (.splitEnd 275 (.splitStart 243 (.splitEnd 269 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.leaf ⟨240, 241, 264, 267, 142289806097⟩)) (.leaf ⟨229, 233, 269, 272, 73889034795⟩)) (.splitEnd 269 (.splitEnd 262 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.splitEnd 268 (.leaf ⟨250, 250, 262, 262, 73300775185⟩) (.leaf ⟨252, 252, 268, 268, 142037029169⟩))) (.splitStart 247 (.leaf ⟨243, 244, 273, 274, 142306521627⟩) (.splitStart 253 (.leaf ⟨247, 247, 269, 269, 142039126290⟩) (.leaf ⟨253, 253, 271, 271, 146315284755⟩))))) (.splitStart 248 (.leaf ⟨234, 245, 275, 289, 284024906035⟩) (.splitEnd 287 (.leaf ⟨248, 255, 277, 284, 146635100706⟩) (.leaf ⟨249, 252, 287, 291, 142306583339⟩))))) (.leaf ⟨203, 255, 294, 331, 295046492723⟩)) (.leaf ⟨203, 255, 332, 435, 288371751867⟩)))

theorem join_10_14_s : Certified 10 14 false :=
  ⟨data_10_14_s, by decide +kernel⟩

private def data_10_15_s : Tree :=
(.splitStart 203 (.leaf ⟨77, 202, 257, 372, 288892405179⟩) (.splitEnd 332 (.splitEnd 297 (.splitStart 227 (.splitEnd 279 (.splitStart 215 (.leaf ⟨204, 213, 264, 278, 151182320315⟩) (.splitEnd 267 (.leaf ⟨217, 226, 258, 263, 82178090066⟩) (.leaf ⟨215, 226, 267, 276, 146610991659⟩))) (.leaf ⟨203, 224, 279, 295, 353028418491⟩)) (.splitEnd 279 (.splitStart 239 (.splitEnd 274 (.leaf ⟨227, 232, 257, 270, 142575084067⟩) (.leaf ⟨227, 238, 274, 278, 146583798331⟩)) (.splitStart 243 (.leaf ⟨239, 242, 264, 271, 215035814449⟩) (.splitEnd 262 (.splitStart 246 (.leaf ⟨245, 245, 261, 261, 73569211155⟩) (.leaf ⟨246, 246, 260, 260, 77595746578⟩)) (.splitStart 250 (.leaf ⟨243, 243, 269, 269, 77864313115⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩))))) (.splitStart 242 (.leaf ⟨229, 241, 279, 296, 159771604011⟩) (.leaf ⟨242, 254, 280, 294, 159771599393⟩)))) (.leaf ⟨203, 255, 297, 331, 215590577483⟩)) (.leaf ⟨203, 255, 332, 428, 220204874683⟩)))

theorem join_10_15_s : Certified 10 15 false :=
  ⟨data_10_15_s, by decide +kernel⟩

private def data_10_16_s : Tree :=
(.splitStart 207 (.leaf ⟨77, 206, 257, 383, 219936998475⟩) (.splitEnd 335 (.splitEnd 297 (.splitStart 230 (.splitEnd 275 (.splitStart 219 (.leaf ⟨209, 218, 262, 273, 219382297675⟩) (.splitEnd 266 (.leaf ⟨223, 228, 258, 261, 82178089539⟩) (.leaf ⟨219, 228, 266, 274, 151432475435⟩))) (.leaf ⟨207, 228, 275, 295, 146871100347⟩)) (.splitEnd 277 (.splitStart 246 (.splitEnd 268 (.splitStart 240 (.leaf ⟨231, 231, 257, 257, 760495608115⟩) (.splitStart 245 (.leaf ⟨240, 240, 264, 264, 73854423323⟩) (.leaf ⟨245, 245, 261, 261, 73569211155⟩))) (.splitStart 237 (.leaf ⟨234, 236, 268, 270, 142054925099⟩) (.leaf ⟨237, 244, 269, 276, 215337804579⟩))) (.splitEnd 268 (.splitEnd 266 (.splitStart 250 (.leaf ⟨246, 246, 260, 260, 77595746578⟩) (.leaf ⟨250, 250, 262, 262, 73300775185⟩)) (.leaf ⟨248, 251, 266, 267, 73300779281⟩)) (.splitStart 254 (.leaf ⟨246, 249, 271, 274, 146584768786⟩) (.leaf ⟨254, 255, 268, 269, 77595808017⟩)))) (.splitStart 240 (.leaf ⟨230, 239, 277, 295, 146618397243⟩) (.splitEnd 289 (.splitStart 250 (.leaf ⟨240, 243, 283, 286, 215336821579⟩) (.leaf ⟨250, 253, 277, 288, 215068386098⟩)) (.leaf ⟨244, 249, 289, 294, 150922670379⟩))))) (.leaf ⟨207, 255, 297, 334, 147140620851⟩)) (.leaf ⟨207, 255, 335, 426, 292952980411⟩)))

theorem join_10_16_s : Certified 10 16 false :=
  ⟨data_10_16_s, by decide +kernel⟩

theorem crossing (b : Fin 17) (different : (10 : Fin 17) ≠ b) : Certified 10 b false := by
  have hv : b.val ≠ 10 := fun eq => different (Fin.ext eq).symm
  have parts : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 ∨ b.val = 6 ∨ b.val = 7 ∨ b.val = 8 ∨ b.val = 9 ∨ b.val = 11 ∨ b.val = 12 ∨ b.val = 13 ∨ b.val = 14 ∨ b.val = 15 ∨ b.val = 16 := by omega
  rcases parts with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h11 | h12 | h13 | h14 | h15 | h16
  · have he : b = (0 : Fin 17) := Fin.ext h0
    subst b
    exact join_10_0_s
  · have he : b = (1 : Fin 17) := Fin.ext h1
    subst b
    exact join_10_1_s
  · have he : b = (2 : Fin 17) := Fin.ext h2
    subst b
    exact join_10_2_s
  · have he : b = (3 : Fin 17) := Fin.ext h3
    subst b
    exact join_10_3_s
  · have he : b = (4 : Fin 17) := Fin.ext h4
    subst b
    exact join_10_4_s
  · have he : b = (5 : Fin 17) := Fin.ext h5
    subst b
    exact join_10_5_s
  · have he : b = (6 : Fin 17) := Fin.ext h6
    subst b
    exact join_10_6_s
  · have he : b = (7 : Fin 17) := Fin.ext h7
    subst b
    exact join_10_7_s
  · have he : b = (8 : Fin 17) := Fin.ext h8
    subst b
    exact join_10_8_s
  · have he : b = (9 : Fin 17) := Fin.ext h9
    subst b
    exact join_10_9_s
  · have he : b = (11 : Fin 17) := Fin.ext h11
    subst b
    exact join_10_11_s
  · have he : b = (12 : Fin 17) := Fin.ext h12
    subst b
    exact join_10_12_s
  · have he : b = (13 : Fin 17) := Fin.ext h13
    subst b
    exact join_10_13_s
  · have he : b = (14 : Fin 17) := Fin.ext h14
    subst b
    exact join_10_14_s
  · have he : b = (15 : Fin 17) := Fin.ext h15
    subst b
    exact join_10_15_s
  · have he : b = (16 : Fin 17) := Fin.ext h16
    subst b
    exact join_10_16_s

theorem interior : Certified 10 (nextLetter 10) true := join_10_11_i
end Tangrams.Certificate.Row10
