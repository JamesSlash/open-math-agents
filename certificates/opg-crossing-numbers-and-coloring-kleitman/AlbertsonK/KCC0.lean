import AlbertsonK.KCoreDef
open AlbertsonK.KTab
namespace AlbertsonK
set_option maxRecDepth 100000
theorem coreOK_0 : coreOK (0 : Fin 24) = true := by decide +kernel
theorem coreOK_1 : coreOK (1 : Fin 24) = true := by decide +kernel
theorem coreOK_2 : coreOK (2 : Fin 24) = true := by decide +kernel
theorem coreOK_3 : coreOK (3 : Fin 24) = true := by decide +kernel
theorem coreOK_4 : coreOK (4 : Fin 24) = true := by decide +kernel
theorem coreOK_5 : coreOK (5 : Fin 24) = true := by decide +kernel
end AlbertsonK
