import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard419 : cover leaf 82861562632926 splits3 41430781323193 36418 := by decide +kernel
private theorem shard420 : cover leaf 82861562632926 splits3 41430781330005 36418 := by decide +kernel
private theorem shard421 : cover leaf 82861562632926 splits3 41430781336817 36418 := by decide +kernel
private theorem shard422 : cover leaf 82861562632926 splits3 41430781350441 36418 := by decide +kernel
private theorem shard423 : cover leaf 82861562632926 splits3 41430781341271 36418 := by decide +kernel
private theorem shard424 : cover leaf 82861562632926 splits3 41430781322931 36418 := by decide +kernel
private theorem shard425 : cover leaf 82861562632926 splits3 41430781322669 36418 := by decide +kernel
private theorem shard426 : cover leaf 82861562632926 splits3 41430781343105 36418 := by decide +kernel
private theorem shard427 : cover leaf 82861562632926 splits3 41430781342843 36418 := by decide +kernel
private theorem shard428 : cover leaf 82861562632926 splits3 41430781351751 36418 := by decide +kernel
private theorem shard429 : cover leaf 82861562632926 splits3 41430781322145 36418 := by decide +kernel
private theorem shard430 : cover leaf 82861562632926 splits3 41430781328957 36418 := by decide +kernel
private theorem shard431 : cover leaf 82861562632926 splits3 41430781342581 36418 := by decide +kernel
private theorem shard432 : cover leaf 82861562632926 splits3 41430781326599 36418 := by decide +kernel
private theorem shard433 : cover leaf 82861562632926 splits3 41430781333149 36418 := by decide +kernel
private theorem shard434 : cover leaf 82861562632926 splits3 41430781351227 36418 := by decide +kernel
private theorem shard435 : cover leaf 82861562632926 splits3 41430781319263 36418 := by decide +kernel
private theorem shard436 : cover leaf 82861562632926 splits3 41430781326075 36418 := by decide +kernel
private theorem shard437 : cover leaf 82861562632926 splits3 41430781332887 36418 := by decide +kernel
private theorem shard438 : cover leaf 82861562632926 splits3 41430781328171 36418 := by decide +kernel
private theorem shard439 : cover leaf 82861562632926 splits3 41430781319001 36418 := by decide +kernel
private theorem shard440 : cover leaf 82861562632926 splits3 41430781346249 36418 := by decide +kernel
private theorem shard441 : cover leaf 82861562632926 splits3 41430781343891 36418 := by decide +kernel
private theorem shard442 : cover leaf 82861562632926 splits3 41430781321097 36418 := by decide +kernel
private theorem shard443 : cover leaf 82861562632926 splits3 41430781334721 36418 := by decide +kernel
theorem coverFrom114Prefix16 : cover leaf 82861562632926 splits2 41430781316643 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781323193 36418 && (cover leaf 82861562632926 splits3 41430781330005 36418 && (cover leaf 82861562632926 splits3 41430781336817 36418 && (cover leaf 82861562632926 splits3 41430781350441 36418 && (cover leaf 82861562632926 splits3 41430781341271 36418 && (cover leaf 82861562632926 splits3 41430781322931 36418 && (cover leaf 82861562632926 splits3 41430781322669 36418 && (cover leaf 82861562632926 splits3 41430781343105 36418 && (cover leaf 82861562632926 splits3 41430781342843 36418 && (cover leaf 82861562632926 splits3 41430781351751 36418 && (cover leaf 82861562632926 splits3 41430781322145 36418 && (cover leaf 82861562632926 splits3 41430781328957 36418 && (cover leaf 82861562632926 splits3 41430781342581 36418 && (cover leaf 82861562632926 splits3 41430781326599 36418 && (cover leaf 82861562632926 splits3 41430781333149 36418 && (cover leaf 82861562632926 splits3 41430781351227 36418 && (cover leaf 82861562632926 splits3 41430781319263 36418 && (cover leaf 82861562632926 splits3 41430781326075 36418 && (cover leaf 82861562632926 splits3 41430781332887 36418 && (cover leaf 82861562632926 splits3 41430781328171 36418 && (cover leaf 82861562632926 splits3 41430781319001 36418 && (cover leaf 82861562632926 splits3 41430781346249 36418 && (cover leaf 82861562632926 splits3 41430781343891 36418 && (cover leaf 82861562632926 splits3 41430781321097 36418 && (cover leaf 82861562632926 splits3 41430781334721 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard419, shard420, shard421, shard422, shard423, shard424, shard425, shard426, shard427, shard428, shard429, shard430, shard431, shard432, shard433, shard434, shard435, shard436, shard437, shard438, shard439, shard440, shard441, shard442, shard443⟩
#print axioms coverFrom114Prefix16
end Sieve
