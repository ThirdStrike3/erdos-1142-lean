import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard367 : cover leaf 82861562632926 splits3 41430781336537 36418 := by decide +kernel
private theorem shard368 : cover leaf 82861562632926 splits3 41430781343349 36418 := by decide +kernel
private theorem shard369 : cover leaf 82861562632926 splits3 41430781350161 36418 := by decide +kernel
private theorem shard370 : cover leaf 82861562632926 splits3 41430781327367 36418 := by decide +kernel
private theorem shard371 : cover leaf 82861562632926 splits3 41430781318197 36418 := by decide +kernel
private theorem shard372 : cover leaf 82861562632926 splits3 41430781336275 36418 := by decide +kernel
private theorem shard373 : cover leaf 82861562632926 splits3 41430781336013 36418 := by decide +kernel
private theorem shard374 : cover leaf 82861562632926 splits3 41430781320031 36418 := by decide +kernel
private theorem shard375 : cover leaf 82861562632926 splits3 41430781319769 36418 := by decide +kernel
private theorem shard376 : cover leaf 82861562632926 splits3 41430781328677 36418 := by decide +kernel
private theorem shard377 : cover leaf 82861562632926 splits3 41430781335489 36418 := by decide +kernel
private theorem shard378 : cover leaf 82861562632926 splits3 41430781342301 36418 := by decide +kernel
private theorem shard379 : cover leaf 82861562632926 splits3 41430781319507 36418 := by decide +kernel
private theorem shard380 : cover leaf 82861562632926 splits3 41430781339943 36418 := by decide +kernel
private theorem shard381 : cover leaf 82861562632926 splits3 41430781346493 36418 := by decide +kernel
private theorem shard382 : cover leaf 82861562632926 splits3 41430781328153 36418 := by decide +kernel
private theorem shard383 : cover leaf 82861562632926 splits3 41430781332607 36418 := by decide +kernel
private theorem shard384 : cover leaf 82861562632926 splits3 41430781339419 36418 := by decide +kernel
private theorem shard385 : cover leaf 82861562632926 splits3 41430781346231 36418 := by decide +kernel
private theorem shard386 : cover leaf 82861562632926 splits3 41430781341515 36418 := by decide +kernel
private theorem shard387 : cover leaf 82861562632926 splits3 41430781332345 36418 := by decide +kernel
private theorem shard388 : cover leaf 82861562632926 splits3 41430781323175 36418 := by decide +kernel
private theorem shard389 : cover leaf 82861562632926 splits3 41430781320817 36418 := by decide +kernel
private theorem shard390 : cover leaf 82861562632926 splits3 41430781334441 36418 := by decide +kernel
private theorem shard391 : cover leaf 82861562632926 splits3 41430781348065 36418 := by decide +kernel
theorem coverFrom114Prefix14 : cover leaf 82861562632926 splits2 41430781316625 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781336537 36418 && (cover leaf 82861562632926 splits3 41430781343349 36418 && (cover leaf 82861562632926 splits3 41430781350161 36418 && (cover leaf 82861562632926 splits3 41430781327367 36418 && (cover leaf 82861562632926 splits3 41430781318197 36418 && (cover leaf 82861562632926 splits3 41430781336275 36418 && (cover leaf 82861562632926 splits3 41430781336013 36418 && (cover leaf 82861562632926 splits3 41430781320031 36418 && (cover leaf 82861562632926 splits3 41430781319769 36418 && (cover leaf 82861562632926 splits3 41430781328677 36418 && (cover leaf 82861562632926 splits3 41430781335489 36418 && (cover leaf 82861562632926 splits3 41430781342301 36418 && (cover leaf 82861562632926 splits3 41430781319507 36418 && (cover leaf 82861562632926 splits3 41430781339943 36418 && (cover leaf 82861562632926 splits3 41430781346493 36418 && (cover leaf 82861562632926 splits3 41430781328153 36418 && (cover leaf 82861562632926 splits3 41430781332607 36418 && (cover leaf 82861562632926 splits3 41430781339419 36418 && (cover leaf 82861562632926 splits3 41430781346231 36418 && (cover leaf 82861562632926 splits3 41430781341515 36418 && (cover leaf 82861562632926 splits3 41430781332345 36418 && (cover leaf 82861562632926 splits3 41430781323175 36418 && (cover leaf 82861562632926 splits3 41430781320817 36418 && (cover leaf 82861562632926 splits3 41430781334441 36418 && (cover leaf 82861562632926 splits3 41430781348065 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard367, shard368, shard369, shard370, shard371, shard372, shard373, shard374, shard375, shard376, shard377, shard378, shard379, shard380, shard381, shard382, shard383, shard384, shard385, shard386, shard387, shard388, shard389, shard390, shard391⟩
#print axioms coverFrom114Prefix14
end Sieve
