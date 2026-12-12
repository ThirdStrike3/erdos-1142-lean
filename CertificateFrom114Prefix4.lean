import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard107 : cover leaf 82861562632926 splits3 41430781333201 36418 := by decide +kernel
private theorem shard108 : cover leaf 82861562632926 splits3 41430781340013 36418 := by decide +kernel
private theorem shard109 : cover leaf 82861562632926 splits3 41430781346825 36418 := by decide +kernel
private theorem shard110 : cover leaf 82861562632926 splits3 41430781324031 36418 := by decide +kernel
private theorem shard111 : cover leaf 82861562632926 splits3 41430781351279 36418 := by decide +kernel
private theorem shard112 : cover leaf 82861562632926 splits3 41430781332939 36418 := by decide +kernel
private theorem shard113 : cover leaf 82861562632926 splits3 41430781332677 36418 := by decide +kernel
private theorem shard114 : cover leaf 82861562632926 splits3 41430781316695 36418 := by decide +kernel
private theorem shard115 : cover leaf 82861562632926 splits3 41430781352851 36418 := by decide +kernel
private theorem shard116 : cover leaf 82861562632926 splits3 41430781325341 36418 := by decide +kernel
private theorem shard117 : cover leaf 82861562632926 splits3 41430781332153 36418 := by decide +kernel
private theorem shard118 : cover leaf 82861562632926 splits3 41430781338965 36418 := by decide +kernel
private theorem shard119 : cover leaf 82861562632926 splits3 41430781352589 36418 := by decide +kernel
private theorem shard120 : cover leaf 82861562632926 splits3 41430781336607 36418 := by decide +kernel
private theorem shard121 : cover leaf 82861562632926 splits3 41430781343157 36418 := by decide +kernel
private theorem shard122 : cover leaf 82861562632926 splits3 41430781324817 36418 := by decide +kernel
private theorem shard123 : cover leaf 82861562632926 splits3 41430781329271 36418 := by decide +kernel
private theorem shard124 : cover leaf 82861562632926 splits3 41430781336083 36418 := by decide +kernel
private theorem shard125 : cover leaf 82861562632926 splits3 41430781342895 36418 := by decide +kernel
private theorem shard126 : cover leaf 82861562632926 splits3 41430781338179 36418 := by decide +kernel
private theorem shard127 : cover leaf 82861562632926 splits3 41430781329009 36418 := by decide +kernel
private theorem shard128 : cover leaf 82861562632926 splits3 41430781319839 36418 := by decide +kernel
private theorem shard129 : cover leaf 82861562632926 splits3 41430781317481 36418 := by decide +kernel
private theorem shard130 : cover leaf 82861562632926 splits3 41430781331105 36418 := by decide +kernel
private theorem shard131 : cover leaf 82861562632926 splits3 41430781344729 36418 := by decide +kernel
theorem coverFrom114Prefix4 : cover leaf 82861562632926 splits2 41430781316695 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781333201 36418 && (cover leaf 82861562632926 splits3 41430781340013 36418 && (cover leaf 82861562632926 splits3 41430781346825 36418 && (cover leaf 82861562632926 splits3 41430781324031 36418 && (cover leaf 82861562632926 splits3 41430781351279 36418 && (cover leaf 82861562632926 splits3 41430781332939 36418 && (cover leaf 82861562632926 splits3 41430781332677 36418 && (cover leaf 82861562632926 splits3 41430781316695 36418 && (cover leaf 82861562632926 splits3 41430781352851 36418 && (cover leaf 82861562632926 splits3 41430781325341 36418 && (cover leaf 82861562632926 splits3 41430781332153 36418 && (cover leaf 82861562632926 splits3 41430781338965 36418 && (cover leaf 82861562632926 splits3 41430781352589 36418 && (cover leaf 82861562632926 splits3 41430781336607 36418 && (cover leaf 82861562632926 splits3 41430781343157 36418 && (cover leaf 82861562632926 splits3 41430781324817 36418 && (cover leaf 82861562632926 splits3 41430781329271 36418 && (cover leaf 82861562632926 splits3 41430781336083 36418 && (cover leaf 82861562632926 splits3 41430781342895 36418 && (cover leaf 82861562632926 splits3 41430781338179 36418 && (cover leaf 82861562632926 splits3 41430781329009 36418 && (cover leaf 82861562632926 splits3 41430781319839 36418 && (cover leaf 82861562632926 splits3 41430781317481 36418 && (cover leaf 82861562632926 splits3 41430781331105 36418 && (cover leaf 82861562632926 splits3 41430781344729 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard107, shard108, shard109, shard110, shard111, shard112, shard113, shard114, shard115, shard116, shard117, shard118, shard119, shard120, shard121, shard122, shard123, shard124, shard125, shard126, shard127, shard128, shard129, shard130, shard131⟩
#print axioms coverFrom114Prefix4
end Sieve
