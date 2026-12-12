import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard341 : cover leaf 82861562632926 splits3 41430781320413 36418 := by decide +kernel
private theorem shard342 : cover leaf 82861562632926 splits3 41430781327225 36418 := by decide +kernel
private theorem shard343 : cover leaf 82861562632926 splits3 41430781334037 36418 := by decide +kernel
private theorem shard344 : cover leaf 82861562632926 splits3 41430781347661 36418 := by decide +kernel
private theorem shard345 : cover leaf 82861562632926 splits3 41430781338491 36418 := by decide +kernel
private theorem shard346 : cover leaf 82861562632926 splits3 41430781320151 36418 := by decide +kernel
private theorem shard347 : cover leaf 82861562632926 splits3 41430781319889 36418 := by decide +kernel
private theorem shard348 : cover leaf 82861562632926 splits3 41430781340325 36418 := by decide +kernel
private theorem shard349 : cover leaf 82861562632926 splits3 41430781340063 36418 := by decide +kernel
private theorem shard350 : cover leaf 82861562632926 splits3 41430781348971 36418 := by decide +kernel
private theorem shard351 : cover leaf 82861562632926 splits3 41430781319365 36418 := by decide +kernel
private theorem shard352 : cover leaf 82861562632926 splits3 41430781326177 36418 := by decide +kernel
private theorem shard353 : cover leaf 82861562632926 splits3 41430781339801 36418 := by decide +kernel
private theorem shard354 : cover leaf 82861562632926 splits3 41430781323819 36418 := by decide +kernel
private theorem shard355 : cover leaf 82861562632926 splits3 41430781330369 36418 := by decide +kernel
private theorem shard356 : cover leaf 82861562632926 splits3 41430781348447 36418 := by decide +kernel
private theorem shard357 : cover leaf 82861562632926 splits3 41430781316483 36418 := by decide +kernel
private theorem shard358 : cover leaf 82861562632926 splits3 41430781323295 36418 := by decide +kernel
private theorem shard359 : cover leaf 82861562632926 splits3 41430781330107 36418 := by decide +kernel
private theorem shard360 : cover leaf 82861562632926 splits3 41430781325391 36418 := by decide +kernel
private theorem shard361 : cover leaf 82861562632926 splits3 41430781352639 36418 := by decide +kernel
private theorem shard362 : cover leaf 82861562632926 splits3 41430781343469 36418 := by decide +kernel
private theorem shard363 : cover leaf 82861562632926 splits3 41430781341111 36418 := by decide +kernel
private theorem shard364 : cover leaf 82861562632926 splits3 41430781318317 36418 := by decide +kernel
private theorem shard365 : cover leaf 82861562632926 splits3 41430781331941 36418 := by decide +kernel
theorem coverFrom114Prefix13 : cover leaf 82861562632926 splits2 41430781316483 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781320413 36418 && (cover leaf 82861562632926 splits3 41430781327225 36418 && (cover leaf 82861562632926 splits3 41430781334037 36418 && (cover leaf 82861562632926 splits3 41430781347661 36418 && (cover leaf 82861562632926 splits3 41430781338491 36418 && (cover leaf 82861562632926 splits3 41430781320151 36418 && (cover leaf 82861562632926 splits3 41430781319889 36418 && (cover leaf 82861562632926 splits3 41430781340325 36418 && (cover leaf 82861562632926 splits3 41430781340063 36418 && (cover leaf 82861562632926 splits3 41430781348971 36418 && (cover leaf 82861562632926 splits3 41430781319365 36418 && (cover leaf 82861562632926 splits3 41430781326177 36418 && (cover leaf 82861562632926 splits3 41430781339801 36418 && (cover leaf 82861562632926 splits3 41430781323819 36418 && (cover leaf 82861562632926 splits3 41430781330369 36418 && (cover leaf 82861562632926 splits3 41430781348447 36418 && (cover leaf 82861562632926 splits3 41430781316483 36418 && (cover leaf 82861562632926 splits3 41430781323295 36418 && (cover leaf 82861562632926 splits3 41430781330107 36418 && (cover leaf 82861562632926 splits3 41430781325391 36418 && (cover leaf 82861562632926 splits3 41430781352639 36418 && (cover leaf 82861562632926 splits3 41430781343469 36418 && (cover leaf 82861562632926 splits3 41430781341111 36418 && (cover leaf 82861562632926 splits3 41430781318317 36418 && (cover leaf 82861562632926 splits3 41430781331941 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard341, shard342, shard343, shard344, shard345, shard346, shard347, shard348, shard349, shard350, shard351, shard352, shard353, shard354, shard355, shard356, shard357, shard358, shard359, shard360, shard361, shard362, shard363, shard364, shard365⟩
#print axioms coverFrom114Prefix13
end Sieve
