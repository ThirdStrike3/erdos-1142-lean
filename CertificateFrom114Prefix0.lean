import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard3 : cover leaf 82861562632926 splits3 41430781339317 36418 := by decide +kernel
private theorem shard4 : cover leaf 82861562632926 splits3 41430781346129 36418 := by decide +kernel
private theorem shard5 : cover leaf 82861562632926 splits3 41430781316523 36418 := by decide +kernel
private theorem shard6 : cover leaf 82861562632926 splits3 41430781330147 36418 := by decide +kernel
private theorem shard7 : cover leaf 82861562632926 splits3 41430781320977 36418 := by decide +kernel
private theorem shard8 : cover leaf 82861562632926 splits3 41430781339055 36418 := by decide +kernel
private theorem shard9 : cover leaf 82861562632926 splits3 41430781338793 36418 := by decide +kernel
private theorem shard10 : cover leaf 82861562632926 splits3 41430781322811 36418 := by decide +kernel
private theorem shard11 : cover leaf 82861562632926 splits3 41430781322549 36418 := by decide +kernel
private theorem shard12 : cover leaf 82861562632926 splits3 41430781331457 36418 := by decide +kernel
private theorem shard13 : cover leaf 82861562632926 splits3 41430781338269 36418 := by decide +kernel
private theorem shard14 : cover leaf 82861562632926 splits3 41430781345081 36418 := by decide +kernel
private theorem shard15 : cover leaf 82861562632926 splits3 41430781322287 36418 := by decide +kernel
private theorem shard16 : cover leaf 82861562632926 splits3 41430781342723 36418 := by decide +kernel
private theorem shard17 : cover leaf 82861562632926 splits3 41430781349273 36418 := by decide +kernel
private theorem shard18 : cover leaf 82861562632926 splits3 41430781330933 36418 := by decide +kernel
private theorem shard19 : cover leaf 82861562632926 splits3 41430781335387 36418 := by decide +kernel
private theorem shard20 : cover leaf 82861562632926 splits3 41430781342199 36418 := by decide +kernel
private theorem shard21 : cover leaf 82861562632926 splits3 41430781349011 36418 := by decide +kernel
private theorem shard22 : cover leaf 82861562632926 splits3 41430781344295 36418 := by decide +kernel
private theorem shard23 : cover leaf 82861562632926 splits3 41430781335125 36418 := by decide +kernel
private theorem shard24 : cover leaf 82861562632926 splits3 41430781325955 36418 := by decide +kernel
private theorem shard25 : cover leaf 82861562632926 splits3 41430781323597 36418 := by decide +kernel
private theorem shard26 : cover leaf 82861562632926 splits3 41430781337221 36418 := by decide +kernel
private theorem shard27 : cover leaf 82861562632926 splits3 41430781350845 36418 := by decide +kernel
theorem coverFrom114Prefix0 : cover leaf 82861562632926 splits2 41430781316523 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781339317 36418 && (cover leaf 82861562632926 splits3 41430781346129 36418 && (cover leaf 82861562632926 splits3 41430781316523 36418 && (cover leaf 82861562632926 splits3 41430781330147 36418 && (cover leaf 82861562632926 splits3 41430781320977 36418 && (cover leaf 82861562632926 splits3 41430781339055 36418 && (cover leaf 82861562632926 splits3 41430781338793 36418 && (cover leaf 82861562632926 splits3 41430781322811 36418 && (cover leaf 82861562632926 splits3 41430781322549 36418 && (cover leaf 82861562632926 splits3 41430781331457 36418 && (cover leaf 82861562632926 splits3 41430781338269 36418 && (cover leaf 82861562632926 splits3 41430781345081 36418 && (cover leaf 82861562632926 splits3 41430781322287 36418 && (cover leaf 82861562632926 splits3 41430781342723 36418 && (cover leaf 82861562632926 splits3 41430781349273 36418 && (cover leaf 82861562632926 splits3 41430781330933 36418 && (cover leaf 82861562632926 splits3 41430781335387 36418 && (cover leaf 82861562632926 splits3 41430781342199 36418 && (cover leaf 82861562632926 splits3 41430781349011 36418 && (cover leaf 82861562632926 splits3 41430781344295 36418 && (cover leaf 82861562632926 splits3 41430781335125 36418 && (cover leaf 82861562632926 splits3 41430781325955 36418 && (cover leaf 82861562632926 splits3 41430781323597 36418 && (cover leaf 82861562632926 splits3 41430781337221 36418 && (cover leaf 82861562632926 splits3 41430781350845 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard3, shard4, shard5, shard6, shard7, shard8, shard9, shard10, shard11, shard12, shard13, shard14, shard15, shard16, shard17, shard18, shard19, shard20, shard21, shard22, shard23, shard24, shard25, shard26, shard27⟩
#print axioms coverFrom114Prefix0
end Sieve
