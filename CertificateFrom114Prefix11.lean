import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard289 : cover leaf 82861562632926 splits3 41430781336259 36418 := by decide +kernel
private theorem shard290 : cover leaf 82861562632926 splits3 41430781343071 36418 := by decide +kernel
private theorem shard291 : cover leaf 82861562632926 splits3 41430781349883 36418 := by decide +kernel
private theorem shard292 : cover leaf 82861562632926 splits3 41430781327089 36418 := by decide +kernel
private theorem shard293 : cover leaf 82861562632926 splits3 41430781317919 36418 := by decide +kernel
private theorem shard294 : cover leaf 82861562632926 splits3 41430781335997 36418 := by decide +kernel
private theorem shard295 : cover leaf 82861562632926 splits3 41430781335735 36418 := by decide +kernel
private theorem shard296 : cover leaf 82861562632926 splits3 41430781319753 36418 := by decide +kernel
private theorem shard297 : cover leaf 82861562632926 splits3 41430781319491 36418 := by decide +kernel
private theorem shard298 : cover leaf 82861562632926 splits3 41430781328399 36418 := by decide +kernel
private theorem shard299 : cover leaf 82861562632926 splits3 41430781335211 36418 := by decide +kernel
private theorem shard300 : cover leaf 82861562632926 splits3 41430781342023 36418 := by decide +kernel
private theorem shard301 : cover leaf 82861562632926 splits3 41430781319229 36418 := by decide +kernel
private theorem shard302 : cover leaf 82861562632926 splits3 41430781339665 36418 := by decide +kernel
private theorem shard303 : cover leaf 82861562632926 splits3 41430781346215 36418 := by decide +kernel
private theorem shard304 : cover leaf 82861562632926 splits3 41430781327875 36418 := by decide +kernel
private theorem shard305 : cover leaf 82861562632926 splits3 41430781332329 36418 := by decide +kernel
private theorem shard306 : cover leaf 82861562632926 splits3 41430781339141 36418 := by decide +kernel
private theorem shard307 : cover leaf 82861562632926 splits3 41430781345953 36418 := by decide +kernel
private theorem shard308 : cover leaf 82861562632926 splits3 41430781341237 36418 := by decide +kernel
private theorem shard309 : cover leaf 82861562632926 splits3 41430781332067 36418 := by decide +kernel
private theorem shard310 : cover leaf 82861562632926 splits3 41430781322897 36418 := by decide +kernel
private theorem shard311 : cover leaf 82861562632926 splits3 41430781320539 36418 := by decide +kernel
private theorem shard312 : cover leaf 82861562632926 splits3 41430781334163 36418 := by decide +kernel
private theorem shard313 : cover leaf 82861562632926 splits3 41430781347787 36418 := by decide +kernel
theorem coverFrom114Prefix11 : cover leaf 82861562632926 splits2 41430781316609 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781336259 36418 && (cover leaf 82861562632926 splits3 41430781343071 36418 && (cover leaf 82861562632926 splits3 41430781349883 36418 && (cover leaf 82861562632926 splits3 41430781327089 36418 && (cover leaf 82861562632926 splits3 41430781317919 36418 && (cover leaf 82861562632926 splits3 41430781335997 36418 && (cover leaf 82861562632926 splits3 41430781335735 36418 && (cover leaf 82861562632926 splits3 41430781319753 36418 && (cover leaf 82861562632926 splits3 41430781319491 36418 && (cover leaf 82861562632926 splits3 41430781328399 36418 && (cover leaf 82861562632926 splits3 41430781335211 36418 && (cover leaf 82861562632926 splits3 41430781342023 36418 && (cover leaf 82861562632926 splits3 41430781319229 36418 && (cover leaf 82861562632926 splits3 41430781339665 36418 && (cover leaf 82861562632926 splits3 41430781346215 36418 && (cover leaf 82861562632926 splits3 41430781327875 36418 && (cover leaf 82861562632926 splits3 41430781332329 36418 && (cover leaf 82861562632926 splits3 41430781339141 36418 && (cover leaf 82861562632926 splits3 41430781345953 36418 && (cover leaf 82861562632926 splits3 41430781341237 36418 && (cover leaf 82861562632926 splits3 41430781332067 36418 && (cover leaf 82861562632926 splits3 41430781322897 36418 && (cover leaf 82861562632926 splits3 41430781320539 36418 && (cover leaf 82861562632926 splits3 41430781334163 36418 && (cover leaf 82861562632926 splits3 41430781347787 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard289, shard290, shard291, shard292, shard293, shard294, shard295, shard296, shard297, shard298, shard299, shard300, shard301, shard302, shard303, shard304, shard305, shard306, shard307, shard308, shard309, shard310, shard311, shard312, shard313⟩
#print axioms coverFrom114Prefix11
end Sieve
