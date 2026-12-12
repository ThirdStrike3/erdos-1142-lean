import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard81 : cover leaf 82861562632926 splits3 41430781351271 36418 := by decide +kernel
private theorem shard82 : cover leaf 82861562632926 splits3 41430781321665 36418 := by decide +kernel
private theorem shard83 : cover leaf 82861562632926 splits3 41430781328477 36418 := by decide +kernel
private theorem shard84 : cover leaf 82861562632926 splits3 41430781342101 36418 := by decide +kernel
private theorem shard85 : cover leaf 82861562632926 splits3 41430781332931 36418 := by decide +kernel
private theorem shard86 : cover leaf 82861562632926 splits3 41430781351009 36418 := by decide +kernel
private theorem shard87 : cover leaf 82861562632926 splits3 41430781350747 36418 := by decide +kernel
private theorem shard88 : cover leaf 82861562632926 splits3 41430781334765 36418 := by decide +kernel
private theorem shard89 : cover leaf 82861562632926 splits3 41430781334503 36418 := by decide +kernel
private theorem shard90 : cover leaf 82861562632926 splits3 41430781343411 36418 := by decide +kernel
private theorem shard91 : cover leaf 82861562632926 splits3 41430781350223 36418 := by decide +kernel
private theorem shard92 : cover leaf 82861562632926 splits3 41430781320617 36418 := by decide +kernel
private theorem shard93 : cover leaf 82861562632926 splits3 41430781334241 36418 := by decide +kernel
private theorem shard94 : cover leaf 82861562632926 splits3 41430781318259 36418 := by decide +kernel
private theorem shard95 : cover leaf 82861562632926 splits3 41430781324809 36418 := by decide +kernel
private theorem shard96 : cover leaf 82861562632926 splits3 41430781342887 36418 := by decide +kernel
private theorem shard97 : cover leaf 82861562632926 splits3 41430781347341 36418 := by decide +kernel
private theorem shard98 : cover leaf 82861562632926 splits3 41430781317735 36418 := by decide +kernel
private theorem shard99 : cover leaf 82861562632926 splits3 41430781324547 36418 := by decide +kernel
private theorem shard100 : cover leaf 82861562632926 splits3 41430781319831 36418 := by decide +kernel
private theorem shard101 : cover leaf 82861562632926 splits3 41430781347079 36418 := by decide +kernel
private theorem shard102 : cover leaf 82861562632926 splits3 41430781337909 36418 := by decide +kernel
private theorem shard103 : cover leaf 82861562632926 splits3 41430781335551 36418 := by decide +kernel
private theorem shard104 : cover leaf 82861562632926 splits3 41430781349175 36418 := by decide +kernel
private theorem shard105 : cover leaf 82861562632926 splits3 41430781326381 36418 := by decide +kernel
theorem coverFrom114Prefix3 : cover leaf 82861562632926 splits2 41430781316687 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781351271 36418 && (cover leaf 82861562632926 splits3 41430781321665 36418 && (cover leaf 82861562632926 splits3 41430781328477 36418 && (cover leaf 82861562632926 splits3 41430781342101 36418 && (cover leaf 82861562632926 splits3 41430781332931 36418 && (cover leaf 82861562632926 splits3 41430781351009 36418 && (cover leaf 82861562632926 splits3 41430781350747 36418 && (cover leaf 82861562632926 splits3 41430781334765 36418 && (cover leaf 82861562632926 splits3 41430781334503 36418 && (cover leaf 82861562632926 splits3 41430781343411 36418 && (cover leaf 82861562632926 splits3 41430781350223 36418 && (cover leaf 82861562632926 splits3 41430781320617 36418 && (cover leaf 82861562632926 splits3 41430781334241 36418 && (cover leaf 82861562632926 splits3 41430781318259 36418 && (cover leaf 82861562632926 splits3 41430781324809 36418 && (cover leaf 82861562632926 splits3 41430781342887 36418 && (cover leaf 82861562632926 splits3 41430781347341 36418 && (cover leaf 82861562632926 splits3 41430781317735 36418 && (cover leaf 82861562632926 splits3 41430781324547 36418 && (cover leaf 82861562632926 splits3 41430781319831 36418 && (cover leaf 82861562632926 splits3 41430781347079 36418 && (cover leaf 82861562632926 splits3 41430781337909 36418 && (cover leaf 82861562632926 splits3 41430781335551 36418 && (cover leaf 82861562632926 splits3 41430781349175 36418 && (cover leaf 82861562632926 splits3 41430781326381 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard81, shard82, shard83, shard84, shard85, shard86, shard87, shard88, shard89, shard90, shard91, shard92, shard93, shard94, shard95, shard96, shard97, shard98, shard99, shard100, shard101, shard102, shard103, shard104, shard105⟩
#print axioms coverFrom114Prefix3
end Sieve
