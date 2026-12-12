import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard55 : cover leaf 82861562632926 splits3 41430781317077 36418 := by decide +kernel
private theorem shard56 : cover leaf 82861562632926 splits3 41430781323889 36418 := by decide +kernel
private theorem shard57 : cover leaf 82861562632926 splits3 41430781330701 36418 := by decide +kernel
private theorem shard58 : cover leaf 82861562632926 splits3 41430781344325 36418 := by decide +kernel
private theorem shard59 : cover leaf 82861562632926 splits3 41430781335155 36418 := by decide +kernel
private theorem shard60 : cover leaf 82861562632926 splits3 41430781316815 36418 := by decide +kernel
private theorem shard61 : cover leaf 82861562632926 splits3 41430781316553 36418 := by decide +kernel
private theorem shard62 : cover leaf 82861562632926 splits3 41430781336989 36418 := by decide +kernel
private theorem shard63 : cover leaf 82861562632926 splits3 41430781336727 36418 := by decide +kernel
private theorem shard64 : cover leaf 82861562632926 splits3 41430781345635 36418 := by decide +kernel
private theorem shard65 : cover leaf 82861562632926 splits3 41430781352447 36418 := by decide +kernel
private theorem shard66 : cover leaf 82861562632926 splits3 41430781322841 36418 := by decide +kernel
private theorem shard67 : cover leaf 82861562632926 splits3 41430781336465 36418 := by decide +kernel
private theorem shard68 : cover leaf 82861562632926 splits3 41430781320483 36418 := by decide +kernel
private theorem shard69 : cover leaf 82861562632926 splits3 41430781327033 36418 := by decide +kernel
private theorem shard70 : cover leaf 82861562632926 splits3 41430781345111 36418 := by decide +kernel
private theorem shard71 : cover leaf 82861562632926 splits3 41430781349565 36418 := by decide +kernel
private theorem shard72 : cover leaf 82861562632926 splits3 41430781319959 36418 := by decide +kernel
private theorem shard73 : cover leaf 82861562632926 splits3 41430781326771 36418 := by decide +kernel
private theorem shard74 : cover leaf 82861562632926 splits3 41430781322055 36418 := by decide +kernel
private theorem shard75 : cover leaf 82861562632926 splits3 41430781349303 36418 := by decide +kernel
private theorem shard76 : cover leaf 82861562632926 splits3 41430781340133 36418 := by decide +kernel
private theorem shard77 : cover leaf 82861562632926 splits3 41430781337775 36418 := by decide +kernel
private theorem shard78 : cover leaf 82861562632926 splits3 41430781351399 36418 := by decide +kernel
private theorem shard79 : cover leaf 82861562632926 splits3 41430781328605 36418 := by decide +kernel
theorem coverFrom114Prefix2 : cover leaf 82861562632926 splits2 41430781316553 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781317077 36418 && (cover leaf 82861562632926 splits3 41430781323889 36418 && (cover leaf 82861562632926 splits3 41430781330701 36418 && (cover leaf 82861562632926 splits3 41430781344325 36418 && (cover leaf 82861562632926 splits3 41430781335155 36418 && (cover leaf 82861562632926 splits3 41430781316815 36418 && (cover leaf 82861562632926 splits3 41430781316553 36418 && (cover leaf 82861562632926 splits3 41430781336989 36418 && (cover leaf 82861562632926 splits3 41430781336727 36418 && (cover leaf 82861562632926 splits3 41430781345635 36418 && (cover leaf 82861562632926 splits3 41430781352447 36418 && (cover leaf 82861562632926 splits3 41430781322841 36418 && (cover leaf 82861562632926 splits3 41430781336465 36418 && (cover leaf 82861562632926 splits3 41430781320483 36418 && (cover leaf 82861562632926 splits3 41430781327033 36418 && (cover leaf 82861562632926 splits3 41430781345111 36418 && (cover leaf 82861562632926 splits3 41430781349565 36418 && (cover leaf 82861562632926 splits3 41430781319959 36418 && (cover leaf 82861562632926 splits3 41430781326771 36418 && (cover leaf 82861562632926 splits3 41430781322055 36418 && (cover leaf 82861562632926 splits3 41430781349303 36418 && (cover leaf 82861562632926 splits3 41430781340133 36418 && (cover leaf 82861562632926 splits3 41430781337775 36418 && (cover leaf 82861562632926 splits3 41430781351399 36418 && (cover leaf 82861562632926 splits3 41430781328605 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard55, shard56, shard57, shard58, shard59, shard60, shard61, shard62, shard63, shard64, shard65, shard66, shard67, shard68, shard69, shard70, shard71, shard72, shard73, shard74, shard75, shard76, shard77, shard78, shard79⟩
#print axioms coverFrom114Prefix2
end Sieve
