import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard263 : cover leaf 82861562632926 splits3 41430781327085 36418 := by decide +kernel
private theorem shard264 : cover leaf 82861562632926 splits3 41430781333897 36418 := by decide +kernel
private theorem shard265 : cover leaf 82861562632926 splits3 41430781340709 36418 := by decide +kernel
private theorem shard266 : cover leaf 82861562632926 splits3 41430781317915 36418 := by decide +kernel
private theorem shard267 : cover leaf 82861562632926 splits3 41430781345163 36418 := by decide +kernel
private theorem shard268 : cover leaf 82861562632926 splits3 41430781326823 36418 := by decide +kernel
private theorem shard269 : cover leaf 82861562632926 splits3 41430781326561 36418 := by decide +kernel
private theorem shard270 : cover leaf 82861562632926 splits3 41430781346997 36418 := by decide +kernel
private theorem shard271 : cover leaf 82861562632926 splits3 41430781346735 36418 := by decide +kernel
private theorem shard272 : cover leaf 82861562632926 splits3 41430781319225 36418 := by decide +kernel
private theorem shard273 : cover leaf 82861562632926 splits3 41430781326037 36418 := by decide +kernel
private theorem shard274 : cover leaf 82861562632926 splits3 41430781332849 36418 := by decide +kernel
private theorem shard275 : cover leaf 82861562632926 splits3 41430781346473 36418 := by decide +kernel
private theorem shard276 : cover leaf 82861562632926 splits3 41430781330491 36418 := by decide +kernel
private theorem shard277 : cover leaf 82861562632926 splits3 41430781337041 36418 := by decide +kernel
private theorem shard278 : cover leaf 82861562632926 splits3 41430781318701 36418 := by decide +kernel
private theorem shard279 : cover leaf 82861562632926 splits3 41430781323155 36418 := by decide +kernel
private theorem shard280 : cover leaf 82861562632926 splits3 41430781329967 36418 := by decide +kernel
private theorem shard281 : cover leaf 82861562632926 splits3 41430781336779 36418 := by decide +kernel
private theorem shard282 : cover leaf 82861562632926 splits3 41430781332063 36418 := by decide +kernel
private theorem shard283 : cover leaf 82861562632926 splits3 41430781322893 36418 := by decide +kernel
private theorem shard284 : cover leaf 82861562632926 splits3 41430781350141 36418 := by decide +kernel
private theorem shard285 : cover leaf 82861562632926 splits3 41430781347783 36418 := by decide +kernel
private theorem shard286 : cover leaf 82861562632926 splits3 41430781324989 36418 := by decide +kernel
private theorem shard287 : cover leaf 82861562632926 splits3 41430781338613 36418 := by decide +kernel
theorem coverFrom114Prefix10 : cover leaf 82861562632926 splits2 41430781316605 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781327085 36418 && (cover leaf 82861562632926 splits3 41430781333897 36418 && (cover leaf 82861562632926 splits3 41430781340709 36418 && (cover leaf 82861562632926 splits3 41430781317915 36418 && (cover leaf 82861562632926 splits3 41430781345163 36418 && (cover leaf 82861562632926 splits3 41430781326823 36418 && (cover leaf 82861562632926 splits3 41430781326561 36418 && (cover leaf 82861562632926 splits3 41430781346997 36418 && (cover leaf 82861562632926 splits3 41430781346735 36418 && (cover leaf 82861562632926 splits3 41430781319225 36418 && (cover leaf 82861562632926 splits3 41430781326037 36418 && (cover leaf 82861562632926 splits3 41430781332849 36418 && (cover leaf 82861562632926 splits3 41430781346473 36418 && (cover leaf 82861562632926 splits3 41430781330491 36418 && (cover leaf 82861562632926 splits3 41430781337041 36418 && (cover leaf 82861562632926 splits3 41430781318701 36418 && (cover leaf 82861562632926 splits3 41430781323155 36418 && (cover leaf 82861562632926 splits3 41430781329967 36418 && (cover leaf 82861562632926 splits3 41430781336779 36418 && (cover leaf 82861562632926 splits3 41430781332063 36418 && (cover leaf 82861562632926 splits3 41430781322893 36418 && (cover leaf 82861562632926 splits3 41430781350141 36418 && (cover leaf 82861562632926 splits3 41430781347783 36418 && (cover leaf 82861562632926 splits3 41430781324989 36418 && (cover leaf 82861562632926 splits3 41430781338613 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard263, shard264, shard265, shard266, shard267, shard268, shard269, shard270, shard271, shard272, shard273, shard274, shard275, shard276, shard277, shard278, shard279, shard280, shard281, shard282, shard283, shard284, shard285, shard286, shard287⟩
#print axioms coverFrom114Prefix10
end Sieve
