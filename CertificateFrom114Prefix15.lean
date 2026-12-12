import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard393 : cover leaf 82861562632926 splits3 41430781343487 36418 := by decide +kernel
private theorem shard394 : cover leaf 82861562632926 splits3 41430781350299 36418 := by decide +kernel
private theorem shard395 : cover leaf 82861562632926 splits3 41430781320693 36418 := by decide +kernel
private theorem shard396 : cover leaf 82861562632926 splits3 41430781334317 36418 := by decide +kernel
private theorem shard397 : cover leaf 82861562632926 splits3 41430781325147 36418 := by decide +kernel
private theorem shard398 : cover leaf 82861562632926 splits3 41430781343225 36418 := by decide +kernel
private theorem shard399 : cover leaf 82861562632926 splits3 41430781342963 36418 := by decide +kernel
private theorem shard400 : cover leaf 82861562632926 splits3 41430781326981 36418 := by decide +kernel
private theorem shard401 : cover leaf 82861562632926 splits3 41430781326719 36418 := by decide +kernel
private theorem shard402 : cover leaf 82861562632926 splits3 41430781335627 36418 := by decide +kernel
private theorem shard403 : cover leaf 82861562632926 splits3 41430781342439 36418 := by decide +kernel
private theorem shard404 : cover leaf 82861562632926 splits3 41430781349251 36418 := by decide +kernel
private theorem shard405 : cover leaf 82861562632926 splits3 41430781326457 36418 := by decide +kernel
private theorem shard406 : cover leaf 82861562632926 splits3 41430781346893 36418 := by decide +kernel
private theorem shard407 : cover leaf 82861562632926 splits3 41430781317025 36418 := by decide +kernel
private theorem shard408 : cover leaf 82861562632926 splits3 41430781335103 36418 := by decide +kernel
private theorem shard409 : cover leaf 82861562632926 splits3 41430781339557 36418 := by decide +kernel
private theorem shard410 : cover leaf 82861562632926 splits3 41430781346369 36418 := by decide +kernel
private theorem shard411 : cover leaf 82861562632926 splits3 41430781316763 36418 := by decide +kernel
private theorem shard412 : cover leaf 82861562632926 splits3 41430781348465 36418 := by decide +kernel
private theorem shard413 : cover leaf 82861562632926 splits3 41430781339295 36418 := by decide +kernel
private theorem shard414 : cover leaf 82861562632926 splits3 41430781330125 36418 := by decide +kernel
private theorem shard415 : cover leaf 82861562632926 splits3 41430781327767 36418 := by decide +kernel
private theorem shard416 : cover leaf 82861562632926 splits3 41430781341391 36418 := by decide +kernel
private theorem shard417 : cover leaf 82861562632926 splits3 41430781318597 36418 := by decide +kernel
theorem coverFrom114Prefix15 : cover leaf 82861562632926 splits2 41430781316501 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781343487 36418 && (cover leaf 82861562632926 splits3 41430781350299 36418 && (cover leaf 82861562632926 splits3 41430781320693 36418 && (cover leaf 82861562632926 splits3 41430781334317 36418 && (cover leaf 82861562632926 splits3 41430781325147 36418 && (cover leaf 82861562632926 splits3 41430781343225 36418 && (cover leaf 82861562632926 splits3 41430781342963 36418 && (cover leaf 82861562632926 splits3 41430781326981 36418 && (cover leaf 82861562632926 splits3 41430781326719 36418 && (cover leaf 82861562632926 splits3 41430781335627 36418 && (cover leaf 82861562632926 splits3 41430781342439 36418 && (cover leaf 82861562632926 splits3 41430781349251 36418 && (cover leaf 82861562632926 splits3 41430781326457 36418 && (cover leaf 82861562632926 splits3 41430781346893 36418 && (cover leaf 82861562632926 splits3 41430781317025 36418 && (cover leaf 82861562632926 splits3 41430781335103 36418 && (cover leaf 82861562632926 splits3 41430781339557 36418 && (cover leaf 82861562632926 splits3 41430781346369 36418 && (cover leaf 82861562632926 splits3 41430781316763 36418 && (cover leaf 82861562632926 splits3 41430781348465 36418 && (cover leaf 82861562632926 splits3 41430781339295 36418 && (cover leaf 82861562632926 splits3 41430781330125 36418 && (cover leaf 82861562632926 splits3 41430781327767 36418 && (cover leaf 82861562632926 splits3 41430781341391 36418 && (cover leaf 82861562632926 splits3 41430781318597 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard393, shard394, shard395, shard396, shard397, shard398, shard399, shard400, shard401, shard402, shard403, shard404, shard405, shard406, shard407, shard408, shard409, shard410, shard411, shard412, shard413, shard414, shard415, shard416, shard417⟩
#print axioms coverFrom114Prefix15
end Sieve
