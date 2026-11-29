/- Assembly: every leaf of `data/bounded.cert` passes `leafCheck 203 9`. -/
import AlbertsonCert.BoundedData
import AlbertsonCert.LeafLib.K203_0
import AlbertsonCert.LeafLib.K203_1
import AlbertsonCert.LeafLib.K203_2
import AlbertsonCert.LeafLib.K203_3
import AlbertsonCert.LeafLib.K203_4
import AlbertsonCert.LeafLib.K203_5
import AlbertsonCert.LeafLib.K203_6
import AlbertsonCert.LeafLib.K203_7
import AlbertsonCert.LeafLib.K203_8
import AlbertsonCert.LeafLib.K203_9
import AlbertsonCert.LeafLib.K203_10
import AlbertsonCert.LeafLib.K203_11
import AlbertsonCert.LeafLib.K203_12
import AlbertsonCert.LeafLib.K203_13
import AlbertsonCert.LeafLib.K203_14
import AlbertsonCert.LeafLib.K203_15
import AlbertsonCert.LeafLib.K203_16
import AlbertsonCert.LeafLib.K203_17
import AlbertsonCert.LeafLib.K203_18
import AlbertsonCert.LeafLib.K203_19
import AlbertsonCert.LeafLib.K203_20
import AlbertsonCert.LeafLib.K203_21
import AlbertsonCert.LeafLib.K203_22
import AlbertsonCert.LeafLib.K203_23
import AlbertsonCert.LeafLib.K203_24
import AlbertsonCert.LeafLib.K203_25
import AlbertsonCert.LeafLib.K203_26
import AlbertsonCert.LeafLib.K203_27
import AlbertsonCert.LeafLib.K203_28
import AlbertsonCert.LeafLib.K203_29
import AlbertsonCert.LeafLib.K203_30
import AlbertsonCert.LeafLib.K203_31
import AlbertsonCert.LeafLib.K203_32
import AlbertsonCert.LeafLib.K203_33
import AlbertsonCert.LeafLib.K203_34
import AlbertsonCert.LeafLib.K203_35
import AlbertsonCert.LeafLib.K203_36
import AlbertsonCert.LeafLib.K203_37
import AlbertsonCert.LeafLib.K203_38
import AlbertsonCert.LeafLib.K203_39
import AlbertsonCert.LeafLib.K203_40
import AlbertsonCert.LeafLib.K203_41
import AlbertsonCert.LeafLib.K203_42
import AlbertsonCert.LeafLib.K203_43
import AlbertsonCert.LeafLib.K203_44
import AlbertsonCert.LeafLib.K203_45
import AlbertsonCert.LeafLib.K203_46
import AlbertsonCert.LeafLib.K203_47
import AlbertsonCert.LeafLib.K203_48
import AlbertsonCert.LeafLib.K203_49

namespace AlbertsonCert

theorem bounded_length : boundedLeaves.length = 463 := by decide +kernel

set_option maxHeartbeats 0 in
theorem bounded_all_index : ∀ i < 463, leafCheck 203 9 (boundedLeaves.getD i dfltLeaf) = true
  | 0, _ => leafCheck_of_eq (by decide +kernel) lk203_0
  | 1, _ => leafCheck_of_eq (by decide +kernel) lk203_1
  | 2, _ => leafCheck_of_eq (by decide +kernel) lk203_2
  | 3, _ => leafCheck_of_eq (by decide +kernel) lk203_3
  | 4, _ => leafCheck_of_eq (by decide +kernel) lk203_4
  | 5, _ => leafCheck_of_eq (by decide +kernel) lk203_5
  | 6, _ => leafCheck_of_eq (by decide +kernel) lk203_6
  | 7, _ => leafCheck_of_eq (by decide +kernel) lk203_7
  | 8, _ => leafCheck_of_eq (by decide +kernel) lk203_8
  | 9, _ => leafCheck_of_eq (by decide +kernel) lk203_9
  | 10, _ => leafCheck_of_eq (by decide +kernel) lk203_10
  | 11, _ => leafCheck_of_eq (by decide +kernel) lk203_11
  | 12, _ => leafCheck_of_eq (by decide +kernel) lk203_12
  | 13, _ => leafCheck_of_eq (by decide +kernel) lk203_13
  | 14, _ => leafCheck_of_eq (by decide +kernel) lk203_14
  | 15, _ => leafCheck_of_eq (by decide +kernel) lk203_15
  | 16, _ => leafCheck_of_eq (by decide +kernel) lk203_16
  | 17, _ => leafCheck_of_eq (by decide +kernel) lk203_17
  | 18, _ => leafCheck_of_eq (by decide +kernel) lk203_18
  | 19, _ => leafCheck_of_eq (by decide +kernel) lk203_19
  | 20, _ => leafCheck_of_eq (by decide +kernel) lk203_20
  | 21, _ => leafCheck_of_eq (by decide +kernel) lk203_21
  | 22, _ => leafCheck_of_eq (by decide +kernel) lk203_22
  | 23, _ => leafCheck_of_eq (by decide +kernel) lk203_23
  | 24, _ => leafCheck_of_eq (by decide +kernel) lk203_24
  | 25, _ => leafCheck_of_eq (by decide +kernel) lk203_25
  | 26, _ => leafCheck_of_eq (by decide +kernel) lk203_26
  | 27, _ => leafCheck_of_eq (by decide +kernel) lk203_27
  | 28, _ => leafCheck_of_eq (by decide +kernel) lk203_28
  | 29, _ => leafCheck_of_eq (by decide +kernel) lk203_29
  | 30, _ => leafCheck_of_eq (by decide +kernel) lk203_30
  | 31, _ => leafCheck_of_eq (by decide +kernel) lk203_31
  | 32, _ => leafCheck_of_eq (by decide +kernel) lk203_32
  | 33, _ => leafCheck_of_eq (by decide +kernel) lk203_33
  | 34, _ => leafCheck_of_eq (by decide +kernel) lk203_34
  | 35, _ => leafCheck_of_eq (by decide +kernel) lk203_35
  | 36, _ => leafCheck_of_eq (by decide +kernel) lk203_36
  | 37, _ => leafCheck_of_eq (by decide +kernel) lk203_37
  | 38, _ => leafCheck_of_eq (by decide +kernel) lk203_38
  | 39, _ => leafCheck_of_eq (by decide +kernel) lk203_39
  | 40, _ => leafCheck_of_eq (by decide +kernel) lk203_40
  | 41, _ => leafCheck_of_eq (by decide +kernel) lk203_41
  | 42, _ => leafCheck_of_eq (by decide +kernel) lk203_42
  | 43, _ => leafCheck_of_eq (by decide +kernel) lk203_43
  | 44, _ => leafCheck_of_eq (by decide +kernel) lk203_44
  | 45, _ => leafCheck_of_eq (by decide +kernel) lk203_45
  | 46, _ => leafCheck_of_eq (by decide +kernel) lk203_46
  | 47, _ => leafCheck_of_eq (by decide +kernel) lk203_47
  | 48, _ => leafCheck_of_eq (by decide +kernel) lk203_48
  | 49, _ => leafCheck_of_eq (by decide +kernel) lk203_49
  | 50, _ => leafCheck_of_eq (by decide +kernel) lk203_50
  | 51, _ => leafCheck_of_eq (by decide +kernel) lk203_51
  | 52, _ => leafCheck_of_eq (by decide +kernel) lk203_52
  | 53, _ => leafCheck_of_eq (by decide +kernel) lk203_53
  | 54, _ => leafCheck_of_eq (by decide +kernel) lk203_54
  | 55, _ => leafCheck_of_eq (by decide +kernel) lk203_55
  | 56, _ => leafCheck_of_eq (by decide +kernel) lk203_56
  | 57, _ => leafCheck_of_eq (by decide +kernel) lk203_57
  | 58, _ => leafCheck_of_eq (by decide +kernel) lk203_58
  | 59, _ => leafCheck_of_eq (by decide +kernel) lk203_59
  | 60, _ => leafCheck_of_eq (by decide +kernel) lk203_60
  | 61, _ => leafCheck_of_eq (by decide +kernel) lk203_61
  | 62, _ => leafCheck_of_eq (by decide +kernel) lk203_62
  | 63, _ => leafCheck_of_eq (by decide +kernel) lk203_63
  | 64, _ => leafCheck_of_eq (by decide +kernel) lk203_64
  | 65, _ => leafCheck_of_eq (by decide +kernel) lk203_65
  | 66, _ => leafCheck_of_eq (by decide +kernel) lk203_66
  | 67, _ => leafCheck_of_eq (by decide +kernel) lk203_67
  | 68, _ => leafCheck_of_eq (by decide +kernel) lk203_68
  | 69, _ => leafCheck_of_eq (by decide +kernel) lk203_69
  | 70, _ => leafCheck_of_eq (by decide +kernel) lk203_70
  | 71, _ => leafCheck_of_eq (by decide +kernel) lk203_71
  | 72, _ => leafCheck_of_eq (by decide +kernel) lk203_72
  | 73, _ => leafCheck_of_eq (by decide +kernel) lk203_73
  | 74, _ => leafCheck_of_eq (by decide +kernel) lk203_74
  | 75, _ => leafCheck_of_eq (by decide +kernel) lk203_75
  | 76, _ => leafCheck_of_eq (by decide +kernel) lk203_76
  | 77, _ => leafCheck_of_eq (by decide +kernel) lk203_77
  | 78, _ => leafCheck_of_eq (by decide +kernel) lk203_78
  | 79, _ => leafCheck_of_eq (by decide +kernel) lk203_79
  | 80, _ => leafCheck_of_eq (by decide +kernel) lk203_80
  | 81, _ => leafCheck_of_eq (by decide +kernel) lk203_81
  | 82, _ => leafCheck_of_eq (by decide +kernel) lk203_82
  | 83, _ => leafCheck_of_eq (by decide +kernel) lk203_83
  | 84, _ => leafCheck_of_eq (by decide +kernel) lk203_84
  | 85, _ => leafCheck_of_eq (by decide +kernel) lk203_85
  | 86, _ => leafCheck_of_eq (by decide +kernel) lk203_86
  | 87, _ => leafCheck_of_eq (by decide +kernel) lk203_87
  | 88, _ => leafCheck_of_eq (by decide +kernel) lk203_88
  | 89, _ => leafCheck_of_eq (by decide +kernel) lk203_89
  | 90, _ => leafCheck_of_eq (by decide +kernel) lk203_90
  | 91, _ => leafCheck_of_eq (by decide +kernel) lk203_91
  | 92, _ => leafCheck_of_eq (by decide +kernel) lk203_92
  | 93, _ => leafCheck_of_eq (by decide +kernel) lk203_93
  | 94, _ => leafCheck_of_eq (by decide +kernel) lk203_94
  | 95, _ => leafCheck_of_eq (by decide +kernel) lk203_95
  | 96, _ => leafCheck_of_eq (by decide +kernel) lk203_96
  | 97, _ => leafCheck_of_eq (by decide +kernel) lk203_97
  | 98, _ => leafCheck_of_eq (by decide +kernel) lk203_98
  | 99, _ => leafCheck_of_eq (by decide +kernel) lk203_99
  | 100, _ => leafCheck_of_eq (by decide +kernel) lk203_100
  | 101, _ => leafCheck_of_eq (by decide +kernel) lk203_101
  | 102, _ => leafCheck_of_eq (by decide +kernel) lk203_102
  | 103, _ => leafCheck_of_eq (by decide +kernel) lk203_103
  | 104, _ => leafCheck_of_eq (by decide +kernel) lk203_104
  | 105, _ => leafCheck_of_eq (by decide +kernel) lk203_105
  | 106, _ => leafCheck_of_eq (by decide +kernel) lk203_106
  | 107, _ => leafCheck_of_eq (by decide +kernel) lk203_107
  | 108, _ => leafCheck_of_eq (by decide +kernel) lk203_108
  | 109, _ => leafCheck_of_eq (by decide +kernel) lk203_109
  | 110, _ => leafCheck_of_eq (by decide +kernel) lk203_110
  | 111, _ => leafCheck_of_eq (by decide +kernel) lk203_111
  | 112, _ => leafCheck_of_eq (by decide +kernel) lk203_112
  | 113, _ => leafCheck_of_eq (by decide +kernel) lk203_113
  | 114, _ => leafCheck_of_eq (by decide +kernel) lk203_114
  | 115, _ => leafCheck_of_eq (by decide +kernel) lk203_115
  | 116, _ => leafCheck_of_eq (by decide +kernel) lk203_116
  | 117, _ => leafCheck_of_eq (by decide +kernel) lk203_117
  | 118, _ => leafCheck_of_eq (by decide +kernel) lk203_118
  | 119, _ => leafCheck_of_eq (by decide +kernel) lk203_119
  | 120, _ => leafCheck_of_eq (by decide +kernel) lk203_120
  | 121, _ => leafCheck_of_eq (by decide +kernel) lk203_121
  | 122, _ => leafCheck_of_eq (by decide +kernel) lk203_122
  | 123, _ => leafCheck_of_eq (by decide +kernel) lk203_123
  | 124, _ => leafCheck_of_eq (by decide +kernel) lk203_124
  | 125, _ => leafCheck_of_eq (by decide +kernel) lk203_125
  | 126, _ => leafCheck_of_eq (by decide +kernel) lk203_126
  | 127, _ => leafCheck_of_eq (by decide +kernel) lk203_127
  | 128, _ => leafCheck_of_eq (by decide +kernel) lk203_128
  | 129, _ => leafCheck_of_eq (by decide +kernel) lk203_129
  | 130, _ => leafCheck_of_eq (by decide +kernel) lk203_130
  | 131, _ => leafCheck_of_eq (by decide +kernel) lk203_131
  | 132, _ => leafCheck_of_eq (by decide +kernel) lk203_132
  | 133, _ => leafCheck_of_eq (by decide +kernel) lk203_133
  | 134, _ => leafCheck_of_eq (by decide +kernel) lk203_134
  | 135, _ => leafCheck_of_eq (by decide +kernel) lk203_135
  | 136, _ => leafCheck_of_eq (by decide +kernel) lk203_136
  | 137, _ => leafCheck_of_eq (by decide +kernel) lk203_137
  | 138, _ => leafCheck_of_eq (by decide +kernel) lk203_138
  | 139, _ => leafCheck_of_eq (by decide +kernel) lk203_139
  | 140, _ => leafCheck_of_eq (by decide +kernel) lk203_140
  | 141, _ => leafCheck_of_eq (by decide +kernel) lk203_141
  | 142, _ => leafCheck_of_eq (by decide +kernel) lk203_142
  | 143, _ => leafCheck_of_eq (by decide +kernel) lk203_143
  | 144, _ => leafCheck_of_eq (by decide +kernel) lk203_144
  | 145, _ => leafCheck_of_eq (by decide +kernel) lk203_145
  | 146, _ => leafCheck_of_eq (by decide +kernel) lk203_146
  | 147, _ => leafCheck_of_eq (by decide +kernel) lk203_147
  | 148, _ => leafCheck_of_eq (by decide +kernel) lk203_148
  | 149, _ => leafCheck_of_eq (by decide +kernel) lk203_149
  | 150, _ => leafCheck_of_eq (by decide +kernel) lk203_150
  | 151, _ => leafCheck_of_eq (by decide +kernel) lk203_151
  | 152, _ => leafCheck_of_eq (by decide +kernel) lk203_152
  | 153, _ => leafCheck_of_eq (by decide +kernel) lk203_153
  | 154, _ => leafCheck_of_eq (by decide +kernel) lk203_154
  | 155, _ => leafCheck_of_eq (by decide +kernel) lk203_155
  | 156, _ => leafCheck_of_eq (by decide +kernel) lk203_156
  | 157, _ => leafCheck_of_eq (by decide +kernel) lk203_157
  | 158, _ => leafCheck_of_eq (by decide +kernel) lk203_158
  | 159, _ => leafCheck_of_eq (by decide +kernel) lk203_159
  | 160, _ => leafCheck_of_eq (by decide +kernel) lk203_160
  | 161, _ => leafCheck_of_eq (by decide +kernel) lk203_161
  | 162, _ => leafCheck_of_eq (by decide +kernel) lk203_162
  | 163, _ => leafCheck_of_eq (by decide +kernel) lk203_163
  | 164, _ => leafCheck_of_eq (by decide +kernel) lk203_164
  | 165, _ => leafCheck_of_eq (by decide +kernel) lk203_165
  | 166, _ => leafCheck_of_eq (by decide +kernel) lk203_166
  | 167, _ => leafCheck_of_eq (by decide +kernel) lk203_167
  | 168, _ => leafCheck_of_eq (by decide +kernel) lk203_168
  | 169, _ => leafCheck_of_eq (by decide +kernel) lk203_169
  | 170, _ => leafCheck_of_eq (by decide +kernel) lk203_170
  | 171, _ => leafCheck_of_eq (by decide +kernel) lk203_171
  | 172, _ => leafCheck_of_eq (by decide +kernel) lk203_172
  | 173, _ => leafCheck_of_eq (by decide +kernel) lk203_173
  | 174, _ => leafCheck_of_eq (by decide +kernel) lk203_174
  | 175, _ => leafCheck_of_eq (by decide +kernel) lk203_175
  | 176, _ => leafCheck_of_eq (by decide +kernel) lk203_176
  | 177, _ => leafCheck_of_eq (by decide +kernel) lk203_177
  | 178, _ => leafCheck_of_eq (by decide +kernel) lk203_178
  | 179, _ => leafCheck_of_eq (by decide +kernel) lk203_179
  | 180, _ => leafCheck_of_eq (by decide +kernel) lk203_180
  | 181, _ => leafCheck_of_eq (by decide +kernel) lk203_181
  | 182, _ => leafCheck_of_eq (by decide +kernel) lk203_182
  | 183, _ => leafCheck_of_eq (by decide +kernel) lk203_183
  | 184, _ => leafCheck_of_eq (by decide +kernel) lk203_184
  | 185, _ => leafCheck_of_eq (by decide +kernel) lk203_185
  | 186, _ => leafCheck_of_eq (by decide +kernel) lk203_186
  | 187, _ => leafCheck_of_eq (by decide +kernel) lk203_187
  | 188, _ => leafCheck_of_eq (by decide +kernel) lk203_188
  | 189, _ => leafCheck_of_eq (by decide +kernel) lk203_189
  | 190, _ => leafCheck_of_eq (by decide +kernel) lk203_190
  | 191, _ => leafCheck_of_eq (by decide +kernel) lk203_191
  | 192, _ => leafCheck_of_eq (by decide +kernel) lk203_192
  | 193, _ => leafCheck_of_eq (by decide +kernel) lk203_193
  | 194, _ => leafCheck_of_eq (by decide +kernel) lk203_194
  | 195, _ => leafCheck_of_eq (by decide +kernel) lk203_195
  | 196, _ => leafCheck_of_eq (by decide +kernel) lk203_196
  | 197, _ => leafCheck_of_eq (by decide +kernel) lk203_197
  | 198, _ => leafCheck_of_eq (by decide +kernel) lk203_198
  | 199, _ => leafCheck_of_eq (by decide +kernel) lk203_199
  | 200, _ => leafCheck_of_eq (by decide +kernel) lk203_200
  | 201, _ => leafCheck_of_eq (by decide +kernel) lk203_201
  | 202, _ => leafCheck_of_eq (by decide +kernel) lk203_202
  | 203, _ => leafCheck_of_eq (by decide +kernel) lk203_203
  | 204, _ => leafCheck_of_eq (by decide +kernel) lk203_204
  | 205, _ => leafCheck_of_eq (by decide +kernel) lk203_205
  | 206, _ => leafCheck_of_eq (by decide +kernel) lk203_206
  | 207, _ => leafCheck_of_eq (by decide +kernel) lk203_207
  | 208, _ => leafCheck_of_eq (by decide +kernel) lk203_208
  | 209, _ => leafCheck_of_eq (by decide +kernel) lk203_209
  | 210, _ => leafCheck_of_eq (by decide +kernel) lk203_210
  | 211, _ => leafCheck_of_eq (by decide +kernel) lk203_211
  | 212, _ => leafCheck_of_eq (by decide +kernel) lk203_212
  | 213, _ => leafCheck_of_eq (by decide +kernel) lk203_213
  | 214, _ => leafCheck_of_eq (by decide +kernel) lk203_214
  | 215, _ => leafCheck_of_eq (by decide +kernel) lk203_215
  | 216, _ => leafCheck_of_eq (by decide +kernel) lk203_216
  | 217, _ => leafCheck_of_eq (by decide +kernel) lk203_217
  | 218, _ => leafCheck_of_eq (by decide +kernel) lk203_218
  | 219, _ => leafCheck_of_eq (by decide +kernel) lk203_219
  | 220, _ => leafCheck_of_eq (by decide +kernel) lk203_220
  | 221, _ => leafCheck_of_eq (by decide +kernel) lk203_221
  | 222, _ => leafCheck_of_eq (by decide +kernel) lk203_222
  | 223, _ => leafCheck_of_eq (by decide +kernel) lk203_223
  | 224, _ => leafCheck_of_eq (by decide +kernel) lk203_224
  | 225, _ => leafCheck_of_eq (by decide +kernel) lk203_225
  | 226, _ => leafCheck_of_eq (by decide +kernel) lk203_226
  | 227, _ => leafCheck_of_eq (by decide +kernel) lk203_227
  | 228, _ => leafCheck_of_eq (by decide +kernel) lk203_228
  | 229, _ => leafCheck_of_eq (by decide +kernel) lk203_229
  | 230, _ => leafCheck_of_eq (by decide +kernel) lk203_230
  | 231, _ => leafCheck_of_eq (by decide +kernel) lk203_231
  | 232, _ => leafCheck_of_eq (by decide +kernel) lk203_232
  | 233, _ => leafCheck_of_eq (by decide +kernel) lk203_233
  | 234, _ => leafCheck_of_eq (by decide +kernel) lk203_234
  | 235, _ => leafCheck_of_eq (by decide +kernel) lk203_235
  | 236, _ => leafCheck_of_eq (by decide +kernel) lk203_236
  | 237, _ => leafCheck_of_eq (by decide +kernel) lk203_237
  | 238, _ => leafCheck_of_eq (by decide +kernel) lk203_238
  | 239, _ => leafCheck_of_eq (by decide +kernel) lk203_239
  | 240, _ => leafCheck_of_eq (by decide +kernel) lk203_240
  | 241, _ => leafCheck_of_eq (by decide +kernel) lk203_241
  | 242, _ => leafCheck_of_eq (by decide +kernel) lk203_242
  | 243, _ => leafCheck_of_eq (by decide +kernel) lk203_243
  | 244, _ => leafCheck_of_eq (by decide +kernel) lk203_244
  | 245, _ => leafCheck_of_eq (by decide +kernel) lk203_245
  | 246, _ => leafCheck_of_eq (by decide +kernel) lk203_246
  | 247, _ => leafCheck_of_eq (by decide +kernel) lk203_247
  | 248, _ => leafCheck_of_eq (by decide +kernel) lk203_248
  | 249, _ => leafCheck_of_eq (by decide +kernel) lk203_249
  | 250, _ => leafCheck_of_eq (by decide +kernel) lk203_250
  | 251, _ => leafCheck_of_eq (by decide +kernel) lk203_251
  | 252, _ => leafCheck_of_eq (by decide +kernel) lk203_252
  | 253, _ => leafCheck_of_eq (by decide +kernel) lk203_253
  | 254, _ => leafCheck_of_eq (by decide +kernel) lk203_254
  | 255, _ => leafCheck_of_eq (by decide +kernel) lk203_255
  | 256, _ => leafCheck_of_eq (by decide +kernel) lk203_256
  | 257, _ => leafCheck_of_eq (by decide +kernel) lk203_257
  | 258, _ => leafCheck_of_eq (by decide +kernel) lk203_258
  | 259, _ => leafCheck_of_eq (by decide +kernel) lk203_259
  | 260, _ => leafCheck_of_eq (by decide +kernel) lk203_260
  | 261, _ => leafCheck_of_eq (by decide +kernel) lk203_261
  | 262, _ => leafCheck_of_eq (by decide +kernel) lk203_262
  | 263, _ => leafCheck_of_eq (by decide +kernel) lk203_263
  | 264, _ => leafCheck_of_eq (by decide +kernel) lk203_264
  | 265, _ => leafCheck_of_eq (by decide +kernel) lk203_265
  | 266, _ => leafCheck_of_eq (by decide +kernel) lk203_266
  | 267, _ => leafCheck_of_eq (by decide +kernel) lk203_267
  | 268, _ => leafCheck_of_eq (by decide +kernel) lk203_268
  | 269, _ => leafCheck_of_eq (by decide +kernel) lk203_269
  | 270, _ => leafCheck_of_eq (by decide +kernel) lk203_270
  | 271, _ => leafCheck_of_eq (by decide +kernel) lk203_271
  | 272, _ => leafCheck_of_eq (by decide +kernel) lk203_272
  | 273, _ => leafCheck_of_eq (by decide +kernel) lk203_273
  | 274, _ => leafCheck_of_eq (by decide +kernel) lk203_274
  | 275, _ => leafCheck_of_eq (by decide +kernel) lk203_275
  | 276, _ => leafCheck_of_eq (by decide +kernel) lk203_276
  | 277, _ => leafCheck_of_eq (by decide +kernel) lk203_277
  | 278, _ => leafCheck_of_eq (by decide +kernel) lk203_278
  | 279, _ => leafCheck_of_eq (by decide +kernel) lk203_279
  | 280, _ => leafCheck_of_eq (by decide +kernel) lk203_280
  | 281, _ => leafCheck_of_eq (by decide +kernel) lk203_281
  | 282, _ => leafCheck_of_eq (by decide +kernel) lk203_282
  | 283, _ => leafCheck_of_eq (by decide +kernel) lk203_283
  | 284, _ => leafCheck_of_eq (by decide +kernel) lk203_284
  | 285, _ => leafCheck_of_eq (by decide +kernel) lk203_285
  | 286, _ => leafCheck_of_eq (by decide +kernel) lk203_286
  | 287, _ => leafCheck_of_eq (by decide +kernel) lk203_287
  | 288, _ => leafCheck_of_eq (by decide +kernel) lk203_288
  | 289, _ => leafCheck_of_eq (by decide +kernel) lk203_289
  | 290, _ => leafCheck_of_eq (by decide +kernel) lk203_290
  | 291, _ => leafCheck_of_eq (by decide +kernel) lk203_291
  | 292, _ => leafCheck_of_eq (by decide +kernel) lk203_292
  | 293, _ => leafCheck_of_eq (by decide +kernel) lk203_293
  | 294, _ => leafCheck_of_eq (by decide +kernel) lk203_294
  | 295, _ => leafCheck_of_eq (by decide +kernel) lk203_295
  | 296, _ => leafCheck_of_eq (by decide +kernel) lk203_296
  | 297, _ => leafCheck_of_eq (by decide +kernel) lk203_297
  | 298, _ => leafCheck_of_eq (by decide +kernel) lk203_298
  | 299, _ => leafCheck_of_eq (by decide +kernel) lk203_299
  | 300, _ => leafCheck_of_eq (by decide +kernel) lk203_300
  | 301, _ => leafCheck_of_eq (by decide +kernel) lk203_301
  | 302, _ => leafCheck_of_eq (by decide +kernel) lk203_302
  | 303, _ => leafCheck_of_eq (by decide +kernel) lk203_303
  | 304, _ => leafCheck_of_eq (by decide +kernel) lk203_304
  | 305, _ => leafCheck_of_eq (by decide +kernel) lk203_305
  | 306, _ => leafCheck_of_eq (by decide +kernel) lk203_306
  | 307, _ => leafCheck_of_eq (by decide +kernel) lk203_307
  | 308, _ => leafCheck_of_eq (by decide +kernel) lk203_308
  | 309, _ => leafCheck_of_eq (by decide +kernel) lk203_309
  | 310, _ => leafCheck_of_eq (by decide +kernel) lk203_310
  | 311, _ => leafCheck_of_eq (by decide +kernel) lk203_311
  | 312, _ => leafCheck_of_eq (by decide +kernel) lk203_312
  | 313, _ => leafCheck_of_eq (by decide +kernel) lk203_313
  | 314, _ => leafCheck_of_eq (by decide +kernel) lk203_314
  | 315, _ => leafCheck_of_eq (by decide +kernel) lk203_315
  | 316, _ => leafCheck_of_eq (by decide +kernel) lk203_316
  | 317, _ => leafCheck_of_eq (by decide +kernel) lk203_317
  | 318, _ => leafCheck_of_eq (by decide +kernel) lk203_318
  | 319, _ => leafCheck_of_eq (by decide +kernel) lk203_319
  | 320, _ => leafCheck_of_eq (by decide +kernel) lk203_320
  | 321, _ => leafCheck_of_eq (by decide +kernel) lk203_321
  | 322, _ => leafCheck_of_eq (by decide +kernel) lk203_322
  | 323, _ => leafCheck_of_eq (by decide +kernel) lk203_323
  | 324, _ => leafCheck_of_eq (by decide +kernel) lk203_324
  | 325, _ => leafCheck_of_eq (by decide +kernel) lk203_325
  | 326, _ => leafCheck_of_eq (by decide +kernel) lk203_326
  | 327, _ => leafCheck_of_eq (by decide +kernel) lk203_327
  | 328, _ => leafCheck_of_eq (by decide +kernel) lk203_328
  | 329, _ => leafCheck_of_eq (by decide +kernel) lk203_329
  | 330, _ => leafCheck_of_eq (by decide +kernel) lk203_330
  | 331, _ => leafCheck_of_eq (by decide +kernel) lk203_331
  | 332, _ => leafCheck_of_eq (by decide +kernel) lk203_332
  | 333, _ => leafCheck_of_eq (by decide +kernel) lk203_333
  | 334, _ => leafCheck_of_eq (by decide +kernel) lk203_334
  | 335, _ => leafCheck_of_eq (by decide +kernel) lk203_335
  | 336, _ => leafCheck_of_eq (by decide +kernel) lk203_336
  | 337, _ => leafCheck_of_eq (by decide +kernel) lk203_337
  | 338, _ => leafCheck_of_eq (by decide +kernel) lk203_338
  | 339, _ => leafCheck_of_eq (by decide +kernel) lk203_339
  | 340, _ => leafCheck_of_eq (by decide +kernel) lk203_340
  | 341, _ => leafCheck_of_eq (by decide +kernel) lk203_341
  | 342, _ => leafCheck_of_eq (by decide +kernel) lk203_342
  | 343, _ => leafCheck_of_eq (by decide +kernel) lk203_343
  | 344, _ => leafCheck_of_eq (by decide +kernel) lk203_344
  | 345, _ => leafCheck_of_eq (by decide +kernel) lk203_345
  | 346, _ => leafCheck_of_eq (by decide +kernel) lk203_346
  | 347, _ => leafCheck_of_eq (by decide +kernel) lk203_347
  | 348, _ => leafCheck_of_eq (by decide +kernel) lk203_348
  | 349, _ => leafCheck_of_eq (by decide +kernel) lk203_349
  | 350, _ => leafCheck_of_eq (by decide +kernel) lk203_350
  | 351, _ => leafCheck_of_eq (by decide +kernel) lk203_351
  | 352, _ => leafCheck_of_eq (by decide +kernel) lk203_352
  | 353, _ => leafCheck_of_eq (by decide +kernel) lk203_353
  | 354, _ => leafCheck_of_eq (by decide +kernel) lk203_354
  | 355, _ => leafCheck_of_eq (by decide +kernel) lk203_355
  | 356, _ => leafCheck_of_eq (by decide +kernel) lk203_356
  | 357, _ => leafCheck_of_eq (by decide +kernel) lk203_357
  | 358, _ => leafCheck_of_eq (by decide +kernel) lk203_358
  | 359, _ => leafCheck_of_eq (by decide +kernel) lk203_359
  | 360, _ => leafCheck_of_eq (by decide +kernel) lk203_360
  | 361, _ => leafCheck_of_eq (by decide +kernel) lk203_361
  | 362, _ => leafCheck_of_eq (by decide +kernel) lk203_362
  | 363, _ => leafCheck_of_eq (by decide +kernel) lk203_363
  | 364, _ => leafCheck_of_eq (by decide +kernel) lk203_364
  | 365, _ => leafCheck_of_eq (by decide +kernel) lk203_365
  | 366, _ => leafCheck_of_eq (by decide +kernel) lk203_366
  | 367, _ => leafCheck_of_eq (by decide +kernel) lk203_367
  | 368, _ => leafCheck_of_eq (by decide +kernel) lk203_368
  | 369, _ => leafCheck_of_eq (by decide +kernel) lk203_369
  | 370, _ => leafCheck_of_eq (by decide +kernel) lk203_370
  | 371, _ => leafCheck_of_eq (by decide +kernel) lk203_371
  | 372, _ => leafCheck_of_eq (by decide +kernel) lk203_372
  | 373, _ => leafCheck_of_eq (by decide +kernel) lk203_373
  | 374, _ => leafCheck_of_eq (by decide +kernel) lk203_374
  | 375, _ => leafCheck_of_eq (by decide +kernel) lk203_375
  | 376, _ => leafCheck_of_eq (by decide +kernel) lk203_376
  | 377, _ => leafCheck_of_eq (by decide +kernel) lk203_377
  | 378, _ => leafCheck_of_eq (by decide +kernel) lk203_378
  | 379, _ => leafCheck_of_eq (by decide +kernel) lk203_379
  | 380, _ => leafCheck_of_eq (by decide +kernel) lk203_380
  | 381, _ => leafCheck_of_eq (by decide +kernel) lk203_381
  | 382, _ => leafCheck_of_eq (by decide +kernel) lk203_382
  | 383, _ => leafCheck_of_eq (by decide +kernel) lk203_383
  | 384, _ => leafCheck_of_eq (by decide +kernel) lk203_384
  | 385, _ => leafCheck_of_eq (by decide +kernel) lk203_385
  | 386, _ => leafCheck_of_eq (by decide +kernel) lk203_386
  | 387, _ => leafCheck_of_eq (by decide +kernel) lk203_387
  | 388, _ => leafCheck_of_eq (by decide +kernel) lk203_388
  | 389, _ => leafCheck_of_eq (by decide +kernel) lk203_389
  | 390, _ => leafCheck_of_eq (by decide +kernel) lk203_390
  | 391, _ => leafCheck_of_eq (by decide +kernel) lk203_391
  | 392, _ => leafCheck_of_eq (by decide +kernel) lk203_392
  | 393, _ => leafCheck_of_eq (by decide +kernel) lk203_393
  | 394, _ => leafCheck_of_eq (by decide +kernel) lk203_394
  | 395, _ => leafCheck_of_eq (by decide +kernel) lk203_395
  | 396, _ => leafCheck_of_eq (by decide +kernel) lk203_396
  | 397, _ => leafCheck_of_eq (by decide +kernel) lk203_397
  | 398, _ => leafCheck_of_eq (by decide +kernel) lk203_398
  | 399, _ => leafCheck_of_eq (by decide +kernel) lk203_399
  | 400, _ => leafCheck_of_eq (by decide +kernel) lk203_400
  | 401, _ => leafCheck_of_eq (by decide +kernel) lk203_401
  | 402, _ => leafCheck_of_eq (by decide +kernel) lk203_402
  | 403, _ => leafCheck_of_eq (by decide +kernel) lk203_403
  | 404, _ => leafCheck_of_eq (by decide +kernel) lk203_404
  | 405, _ => leafCheck_of_eq (by decide +kernel) lk203_405
  | 406, _ => leafCheck_of_eq (by decide +kernel) lk203_406
  | 407, _ => leafCheck_of_eq (by decide +kernel) lk203_407
  | 408, _ => leafCheck_of_eq (by decide +kernel) lk203_408
  | 409, _ => leafCheck_of_eq (by decide +kernel) lk203_409
  | 410, _ => leafCheck_of_eq (by decide +kernel) lk203_410
  | 411, _ => leafCheck_of_eq (by decide +kernel) lk203_411
  | 412, _ => leafCheck_of_eq (by decide +kernel) lk203_412
  | 413, _ => leafCheck_of_eq (by decide +kernel) lk203_413
  | 414, _ => leafCheck_of_eq (by decide +kernel) lk203_414
  | 415, _ => leafCheck_of_eq (by decide +kernel) lk203_415
  | 416, _ => leafCheck_of_eq (by decide +kernel) lk203_416
  | 417, _ => leafCheck_of_eq (by decide +kernel) lk203_417
  | 418, _ => leafCheck_of_eq (by decide +kernel) lk203_418
  | 419, _ => leafCheck_of_eq (by decide +kernel) lk203_419
  | 420, _ => leafCheck_of_eq (by decide +kernel) lk203_420
  | 421, _ => leafCheck_of_eq (by decide +kernel) lk203_421
  | 422, _ => leafCheck_of_eq (by decide +kernel) lk203_422
  | 423, _ => leafCheck_of_eq (by decide +kernel) lk203_423
  | 424, _ => leafCheck_of_eq (by decide +kernel) lk203_424
  | 425, _ => leafCheck_of_eq (by decide +kernel) lk203_425
  | 426, _ => leafCheck_of_eq (by decide +kernel) lk203_426
  | 427, _ => leafCheck_of_eq (by decide +kernel) lk203_427
  | 428, _ => leafCheck_of_eq (by decide +kernel) lk203_428
  | 429, _ => leafCheck_of_eq (by decide +kernel) lk203_429
  | 430, _ => leafCheck_of_eq (by decide +kernel) lk203_430
  | 431, _ => leafCheck_of_eq (by decide +kernel) lk203_431
  | 432, _ => leafCheck_of_eq (by decide +kernel) lk203_432
  | 433, _ => leafCheck_of_eq (by decide +kernel) lk203_433
  | 434, _ => leafCheck_of_eq (by decide +kernel) lk203_434
  | 435, _ => leafCheck_of_eq (by decide +kernel) lk203_435
  | 436, _ => leafCheck_of_eq (by decide +kernel) lk203_436
  | 437, _ => leafCheck_of_eq (by decide +kernel) lk203_437
  | 438, _ => leafCheck_of_eq (by decide +kernel) lk203_438
  | 439, _ => leafCheck_of_eq (by decide +kernel) lk203_439
  | 440, _ => leafCheck_of_eq (by decide +kernel) lk203_440
  | 441, _ => leafCheck_of_eq (by decide +kernel) lk203_441
  | 442, _ => leafCheck_of_eq (by decide +kernel) lk203_442
  | 443, _ => leafCheck_of_eq (by decide +kernel) lk203_443
  | 444, _ => leafCheck_of_eq (by decide +kernel) lk203_444
  | 445, _ => leafCheck_of_eq (by decide +kernel) lk203_445
  | 446, _ => leafCheck_of_eq (by decide +kernel) lk203_446
  | 447, _ => leafCheck_of_eq (by decide +kernel) lk203_447
  | 448, _ => leafCheck_of_eq (by decide +kernel) lk203_448
  | 449, _ => leafCheck_of_eq (by decide +kernel) lk203_449
  | 450, _ => leafCheck_of_eq (by decide +kernel) lk203_450
  | 451, _ => leafCheck_of_eq (by decide +kernel) lk203_451
  | 452, _ => leafCheck_of_eq (by decide +kernel) lk203_452
  | 453, _ => leafCheck_of_eq (by decide +kernel) lk203_453
  | 454, _ => leafCheck_of_eq (by decide +kernel) lk203_454
  | 455, _ => leafCheck_of_eq (by decide +kernel) lk203_455
  | 456, _ => leafCheck_of_eq (by decide +kernel) lk203_456
  | 457, _ => leafCheck_of_eq (by decide +kernel) lk203_457
  | 458, _ => leafCheck_of_eq (by decide +kernel) lk203_458
  | 459, _ => leafCheck_of_eq (by decide +kernel) lk203_459
  | 460, _ => leafCheck_of_eq (by decide +kernel) lk203_460
  | 461, _ => leafCheck_of_eq (by decide +kernel) lk203_461
  | 462, _ => leafCheck_of_eq (by decide +kernel) lk203_462
  | k + 463, h => absurd h (by omega)

theorem bounded_all : boundedLeaves.all (leafCheck 203 9) = true :=
  all_of_index _ _ 463 (by rw [bounded_length]) bounded_all_index

end AlbertsonCert
