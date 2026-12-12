import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard133 : cover leaf 82861562632926 splits3 41430781319579 36418 := by decide +kernel
private theorem shard134 : cover leaf 82861562632926 splits3 41430781326391 36418 := by decide +kernel
private theorem shard135 : cover leaf 82861562632926 splits3 41430781333203 36418 := by decide +kernel
private theorem shard136 : cover leaf 82861562632926 splits3 41430781346827 36418 := by decide +kernel
private theorem shard137 : cover leaf 82861562632926 splits3 41430781337657 36418 := by decide +kernel
private theorem shard138 : cover leaf 82861562632926 splits3 41430781319317 36418 := by decide +kernel
private theorem shard139 : cover leaf 82861562632926 splits3 41430781319055 36418 := by decide +kernel
private theorem shard140 : cover leaf 82861562632926 splits3 41430781339491 36418 := by decide +kernel
private theorem shard141 : cover leaf 82861562632926 splits3 41430781339229 36418 := by decide +kernel
private theorem shard142 : cover leaf 82861562632926 splits3 41430781348137 36418 := by decide +kernel
private theorem shard143 : cover leaf 82861562632926 splits3 41430781318531 36418 := by decide +kernel
private theorem shard144 : cover leaf 82861562632926 splits3 41430781325343 36418 := by decide +kernel
private theorem shard145 : cover leaf 82861562632926 splits3 41430781338967 36418 := by decide +kernel
private theorem shard146 : cover leaf 82861562632926 splits3 41430781322985 36418 := by decide +kernel
private theorem shard147 : cover leaf 82861562632926 splits3 41430781329535 36418 := by decide +kernel
private theorem shard148 : cover leaf 82861562632926 splits3 41430781347613 36418 := by decide +kernel
private theorem shard149 : cover leaf 82861562632926 splits3 41430781352067 36418 := by decide +kernel
private theorem shard150 : cover leaf 82861562632926 splits3 41430781322461 36418 := by decide +kernel
private theorem shard151 : cover leaf 82861562632926 splits3 41430781329273 36418 := by decide +kernel
private theorem shard152 : cover leaf 82861562632926 splits3 41430781324557 36418 := by decide +kernel
private theorem shard153 : cover leaf 82861562632926 splits3 41430781351805 36418 := by decide +kernel
private theorem shard154 : cover leaf 82861562632926 splits3 41430781342635 36418 := by decide +kernel
private theorem shard155 : cover leaf 82861562632926 splits3 41430781340277 36418 := by decide +kernel
private theorem shard156 : cover leaf 82861562632926 splits3 41430781317483 36418 := by decide +kernel
private theorem shard157 : cover leaf 82861562632926 splits3 41430781331107 36418 := by decide +kernel
theorem coverFrom114Prefix5 : cover leaf 82861562632926 splits2 41430781316697 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781319579 36418 && (cover leaf 82861562632926 splits3 41430781326391 36418 && (cover leaf 82861562632926 splits3 41430781333203 36418 && (cover leaf 82861562632926 splits3 41430781346827 36418 && (cover leaf 82861562632926 splits3 41430781337657 36418 && (cover leaf 82861562632926 splits3 41430781319317 36418 && (cover leaf 82861562632926 splits3 41430781319055 36418 && (cover leaf 82861562632926 splits3 41430781339491 36418 && (cover leaf 82861562632926 splits3 41430781339229 36418 && (cover leaf 82861562632926 splits3 41430781348137 36418 && (cover leaf 82861562632926 splits3 41430781318531 36418 && (cover leaf 82861562632926 splits3 41430781325343 36418 && (cover leaf 82861562632926 splits3 41430781338967 36418 && (cover leaf 82861562632926 splits3 41430781322985 36418 && (cover leaf 82861562632926 splits3 41430781329535 36418 && (cover leaf 82861562632926 splits3 41430781347613 36418 && (cover leaf 82861562632926 splits3 41430781352067 36418 && (cover leaf 82861562632926 splits3 41430781322461 36418 && (cover leaf 82861562632926 splits3 41430781329273 36418 && (cover leaf 82861562632926 splits3 41430781324557 36418 && (cover leaf 82861562632926 splits3 41430781351805 36418 && (cover leaf 82861562632926 splits3 41430781342635 36418 && (cover leaf 82861562632926 splits3 41430781340277 36418 && (cover leaf 82861562632926 splits3 41430781317483 36418 && (cover leaf 82861562632926 splits3 41430781331107 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard133, shard134, shard135, shard136, shard137, shard138, shard139, shard140, shard141, shard142, shard143, shard144, shard145, shard146, shard147, shard148, shard149, shard150, shard151, shard152, shard153, shard154, shard155, shard156, shard157⟩
#print axioms coverFrom114Prefix5
end Sieve
