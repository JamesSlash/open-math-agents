/- Assembly: every leaf of `data/bounded_noKS.cert` passes `leafCheckNK 203 9`. -/
import AlbertsonCert.NoKSData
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

theorem noKS_length : noKSLeaves.length = 489 := by decide +kernel

set_option maxHeartbeats 0 in
theorem noKS_all_index : ∀ i < 489, leafCheckNK 203 9 (noKSLeaves.getD i dfltLeaf) = true
  | 0, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_0
  | 1, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_1
  | 2, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_2
  | 3, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_3
  | 4, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_4
  | 5, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_5
  | 6, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_6
  | 7, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_7
  | 8, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_8
  | 9, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_9
  | 10, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_10
  | 11, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_11
  | 12, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_12
  | 13, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_13
  | 14, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_14
  | 15, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_15
  | 16, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_16
  | 17, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_17
  | 18, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_18
  | 19, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_19
  | 20, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_20
  | 21, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_21
  | 22, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_22
  | 23, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_23
  | 24, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_24
  | 25, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_25
  | 26, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_26
  | 27, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_27
  | 28, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_28
  | 29, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_29
  | 30, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_30
  | 31, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_31
  | 32, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_32
  | 33, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_33
  | 34, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_34
  | 35, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_35
  | 36, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_36
  | 37, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_37
  | 38, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_38
  | 39, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_39
  | 40, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_40
  | 41, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_41
  | 42, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_42
  | 43, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_43
  | 44, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_44
  | 45, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_45
  | 46, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_46
  | 47, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_47
  | 48, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_48
  | 49, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_49
  | 50, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_50
  | 51, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_51
  | 52, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_52
  | 53, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_53
  | 54, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_54
  | 55, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_55
  | 56, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_56
  | 57, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_57
  | 58, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_58
  | 59, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_59
  | 60, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_60
  | 61, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_61
  | 62, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_62
  | 63, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_63
  | 64, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_64
  | 65, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_65
  | 66, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_66
  | 67, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_67
  | 68, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_68
  | 69, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_69
  | 70, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_70
  | 71, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_71
  | 72, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_72
  | 73, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_73
  | 74, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_74
  | 75, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_75
  | 76, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_76
  | 77, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_77
  | 78, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_78
  | 79, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_79
  | 80, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_80
  | 81, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_81
  | 82, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_82
  | 83, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_83
  | 84, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_84
  | 85, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_85
  | 86, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_86
  | 87, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_87
  | 88, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_88
  | 89, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_89
  | 90, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_90
  | 91, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_91
  | 92, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_92
  | 93, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_93
  | 94, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_94
  | 95, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_95
  | 96, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_96
  | 97, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_97
  | 98, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_98
  | 99, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_99
  | 100, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_100
  | 101, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_101
  | 102, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_102
  | 103, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_103
  | 104, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_104
  | 105, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_105
  | 106, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_106
  | 107, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_107
  | 108, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_108
  | 109, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_109
  | 110, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_110
  | 111, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_111
  | 112, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_112
  | 113, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_113
  | 114, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_114
  | 115, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_115
  | 116, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_116
  | 117, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_117
  | 118, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_118
  | 119, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_119
  | 120, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_120
  | 121, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_121
  | 122, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_122
  | 123, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_123
  | 124, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_124
  | 125, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_125
  | 126, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_126
  | 127, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_127
  | 128, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_128
  | 129, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_129
  | 130, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_130
  | 131, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_131
  | 132, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_132
  | 133, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_133
  | 134, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_134
  | 135, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_135
  | 136, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_136
  | 137, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_137
  | 138, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_138
  | 139, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_139
  | 140, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_140
  | 141, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_141
  | 142, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_142
  | 143, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_143
  | 144, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_144
  | 145, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_145
  | 146, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_146
  | 147, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_147
  | 148, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_148
  | 149, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_149
  | 150, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_150
  | 151, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_151
  | 152, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_152
  | 153, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_153
  | 154, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_154
  | 155, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_155
  | 156, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_156
  | 157, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_157
  | 158, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_158
  | 159, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_159
  | 160, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_160
  | 161, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_161
  | 162, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_162
  | 163, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_163
  | 164, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_164
  | 165, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_165
  | 166, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_166
  | 167, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_167
  | 168, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_168
  | 169, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_169
  | 170, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_170
  | 171, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_171
  | 172, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_172
  | 173, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_173
  | 174, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_174
  | 175, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_175
  | 176, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_176
  | 177, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_177
  | 178, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_178
  | 179, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_179
  | 180, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_180
  | 181, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_181
  | 182, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_182
  | 183, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_183
  | 184, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_184
  | 185, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_185
  | 186, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_186
  | 187, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_187
  | 188, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_188
  | 189, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_189
  | 190, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_190
  | 191, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_191
  | 192, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_192
  | 193, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_193
  | 194, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_194
  | 195, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_195
  | 196, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_196
  | 197, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_463
  | 198, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_464
  | 199, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_465
  | 200, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_466
  | 201, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_467
  | 202, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_468
  | 203, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_469
  | 204, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_470
  | 205, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_471
  | 206, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_472
  | 207, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_473
  | 208, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_198
  | 209, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_199
  | 210, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_200
  | 211, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_201
  | 212, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_202
  | 213, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_203
  | 214, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_204
  | 215, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_205
  | 216, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_206
  | 217, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_207
  | 218, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_208
  | 219, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_209
  | 220, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_210
  | 221, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_211
  | 222, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_212
  | 223, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_213
  | 224, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_214
  | 225, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_215
  | 226, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_216
  | 227, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_217
  | 228, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_218
  | 229, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_219
  | 230, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_220
  | 231, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_221
  | 232, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_222
  | 233, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_223
  | 234, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_224
  | 235, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_225
  | 236, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_226
  | 237, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_474
  | 238, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_475
  | 239, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_476
  | 240, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_477
  | 241, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_478
  | 242, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_479
  | 243, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_480
  | 244, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_481
  | 245, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_482
  | 246, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_483
  | 247, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_484
  | 248, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_485
  | 249, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_486
  | 250, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_487
  | 251, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_488
  | 252, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_489
  | 253, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_490
  | 254, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_228
  | 255, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_229
  | 256, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_230
  | 257, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_231
  | 258, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_232
  | 259, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_233
  | 260, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_234
  | 261, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_235
  | 262, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_236
  | 263, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_237
  | 264, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_238
  | 265, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_239
  | 266, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_240
  | 267, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_241
  | 268, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_242
  | 269, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_243
  | 270, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_244
  | 271, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_245
  | 272, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_246
  | 273, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_247
  | 274, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_248
  | 275, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_249
  | 276, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_250
  | 277, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_251
  | 278, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_252
  | 279, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_253
  | 280, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_254
  | 281, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_255
  | 282, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_256
  | 283, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_257
  | 284, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_258
  | 285, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_259
  | 286, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_260
  | 287, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_261
  | 288, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_262
  | 289, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_263
  | 290, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_264
  | 291, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_265
  | 292, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_266
  | 293, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_267
  | 294, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_268
  | 295, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_269
  | 296, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_270
  | 297, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_271
  | 298, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_272
  | 299, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_273
  | 300, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_274
  | 301, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_275
  | 302, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_276
  | 303, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_277
  | 304, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_278
  | 305, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_279
  | 306, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_280
  | 307, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_281
  | 308, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_282
  | 309, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_283
  | 310, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_284
  | 311, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_285
  | 312, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_286
  | 313, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_287
  | 314, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_288
  | 315, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_289
  | 316, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_290
  | 317, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_291
  | 318, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_491
  | 319, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_293
  | 320, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_294
  | 321, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_295
  | 322, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_296
  | 323, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_297
  | 324, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_298
  | 325, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_299
  | 326, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_300
  | 327, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_301
  | 328, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_302
  | 329, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_303
  | 330, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_304
  | 331, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_305
  | 332, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_306
  | 333, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_307
  | 334, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_308
  | 335, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_309
  | 336, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_310
  | 337, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_311
  | 338, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_312
  | 339, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_313
  | 340, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_314
  | 341, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_315
  | 342, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_316
  | 343, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_317
  | 344, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_318
  | 345, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_319
  | 346, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_320
  | 347, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_321
  | 348, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_322
  | 349, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_323
  | 350, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_324
  | 351, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_325
  | 352, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_326
  | 353, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_327
  | 354, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_328
  | 355, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_329
  | 356, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_330
  | 357, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_331
  | 358, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_332
  | 359, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_333
  | 360, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_334
  | 361, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_335
  | 362, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_336
  | 363, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_337
  | 364, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_338
  | 365, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_339
  | 366, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_340
  | 367, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_341
  | 368, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_342
  | 369, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_343
  | 370, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_344
  | 371, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_345
  | 372, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_346
  | 373, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_347
  | 374, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_348
  | 375, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_349
  | 376, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_350
  | 377, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_351
  | 378, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_352
  | 379, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_353
  | 380, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_354
  | 381, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_355
  | 382, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_356
  | 383, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_357
  | 384, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_358
  | 385, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_359
  | 386, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_360
  | 387, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_361
  | 388, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_362
  | 389, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_363
  | 390, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_364
  | 391, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_365
  | 392, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_366
  | 393, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_367
  | 394, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_368
  | 395, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_369
  | 396, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_370
  | 397, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_371
  | 398, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_372
  | 399, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_373
  | 400, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_374
  | 401, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_375
  | 402, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_376
  | 403, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_377
  | 404, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_378
  | 405, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_379
  | 406, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_380
  | 407, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_381
  | 408, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_382
  | 409, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_383
  | 410, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_384
  | 411, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_385
  | 412, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_386
  | 413, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_387
  | 414, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_388
  | 415, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_389
  | 416, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_390
  | 417, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_391
  | 418, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_392
  | 419, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_393
  | 420, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_394
  | 421, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_395
  | 422, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_396
  | 423, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_397
  | 424, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_398
  | 425, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_399
  | 426, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_400
  | 427, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_401
  | 428, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_402
  | 429, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_403
  | 430, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_404
  | 431, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_405
  | 432, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_406
  | 433, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_407
  | 434, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_408
  | 435, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_409
  | 436, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_410
  | 437, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_411
  | 438, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_412
  | 439, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_413
  | 440, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_414
  | 441, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_415
  | 442, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_416
  | 443, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_417
  | 444, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_418
  | 445, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_419
  | 446, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_420
  | 447, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_421
  | 448, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_422
  | 449, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_423
  | 450, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_424
  | 451, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_425
  | 452, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_426
  | 453, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_427
  | 454, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_428
  | 455, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_429
  | 456, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_430
  | 457, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_431
  | 458, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_432
  | 459, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_433
  | 460, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_434
  | 461, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_435
  | 462, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_436
  | 463, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_437
  | 464, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_438
  | 465, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_439
  | 466, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_440
  | 467, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_441
  | 468, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_442
  | 469, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_443
  | 470, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_444
  | 471, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_445
  | 472, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_446
  | 473, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_447
  | 474, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_448
  | 475, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_449
  | 476, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_450
  | 477, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_451
  | 478, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_452
  | 479, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_453
  | 480, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_454
  | 481, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_455
  | 482, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_456
  | 483, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_457
  | 484, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_458
  | 485, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_459
  | 486, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_460
  | 487, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_461
  | 488, _ => leafCheckNK_of_eq (by decide +kernel) (by decide +kernel) lk203_462
  | k + 489, h => absurd h (by omega)

theorem noKS_all : noKSLeaves.all (leafCheckNK 203 9) = true :=
  all_of_index _ _ 489 (by rw [noKS_length]) noKS_all_index

end AlbertsonCert
