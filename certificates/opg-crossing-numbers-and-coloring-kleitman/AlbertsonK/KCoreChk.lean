import AlbertsonK.KCC0
import AlbertsonK.KCC1
import AlbertsonK.KCC2
import AlbertsonK.KCC3

/-! # The K_{5,6} core finite check, assembled from the per-rotation `decide +kernel` checks
in `KCC0`–`KCC3` (split so that each kernel run fits in memory). -/
open AlbertsonK.KTab
namespace AlbertsonK
theorem coreOK_all : (F24.all coreOK) = true := by
  refine List.all_eq_true.2 fun r _ => ?_
  fin_cases r
  exacts [coreOK_0, coreOK_1, coreOK_2, coreOK_3, coreOK_4, coreOK_5, coreOK_6, coreOK_7, coreOK_8, coreOK_9, coreOK_10, coreOK_11, coreOK_12, coreOK_13, coreOK_14, coreOK_15, coreOK_16, coreOK_17, coreOK_18, coreOK_19, coreOK_20, coreOK_21, coreOK_22, coreOK_23]
end AlbertsonK
