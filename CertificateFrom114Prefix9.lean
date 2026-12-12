import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard237 : cover leaf 82861562632926 splits3 41430781333757 36418 := by decide +kernel
private theorem shard238 : cover leaf 82861562632926 splits3 41430781340569 36418 := by decide +kernel
private theorem shard239 : cover leaf 82861562632926 splits3 41430781347381 36418 := by decide +kernel
private theorem shard240 : cover leaf 82861562632926 splits3 41430781324587 36418 := by decide +kernel
private theorem shard241 : cover leaf 82861562632926 splits3 41430781351835 36418 := by decide +kernel
private theorem shard242 : cover leaf 82861562632926 splits3 41430781333495 36418 := by decide +kernel
private theorem shard243 : cover leaf 82861562632926 splits3 41430781333233 36418 := by decide +kernel
private theorem shard244 : cover leaf 82861562632926 splits3 41430781317251 36418 := by decide +kernel
private theorem shard245 : cover leaf 82861562632926 splits3 41430781316989 36418 := by decide +kernel
private theorem shard246 : cover leaf 82861562632926 splits3 41430781325897 36418 := by decide +kernel
private theorem shard247 : cover leaf 82861562632926 splits3 41430781332709 36418 := by decide +kernel
private theorem shard248 : cover leaf 82861562632926 splits3 41430781339521 36418 := by decide +kernel
private theorem shard249 : cover leaf 82861562632926 splits3 41430781316727 36418 := by decide +kernel
private theorem shard250 : cover leaf 82861562632926 splits3 41430781337163 36418 := by decide +kernel
private theorem shard251 : cover leaf 82861562632926 splits3 41430781343713 36418 := by decide +kernel
private theorem shard252 : cover leaf 82861562632926 splits3 41430781325373 36418 := by decide +kernel
private theorem shard253 : cover leaf 82861562632926 splits3 41430781329827 36418 := by decide +kernel
private theorem shard254 : cover leaf 82861562632926 splits3 41430781336639 36418 := by decide +kernel
private theorem shard255 : cover leaf 82861562632926 splits3 41430781343451 36418 := by decide +kernel
private theorem shard256 : cover leaf 82861562632926 splits3 41430781338735 36418 := by decide +kernel
private theorem shard257 : cover leaf 82861562632926 splits3 41430781329565 36418 := by decide +kernel
private theorem shard258 : cover leaf 82861562632926 splits3 41430781320395 36418 := by decide +kernel
private theorem shard259 : cover leaf 82861562632926 splits3 41430781318037 36418 := by decide +kernel
private theorem shard260 : cover leaf 82861562632926 splits3 41430781331661 36418 := by decide +kernel
private theorem shard261 : cover leaf 82861562632926 splits3 41430781345285 36418 := by decide +kernel
theorem coverFrom114Prefix9 : cover leaf 82861562632926 splits2 41430781316465 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781333757 36418 && (cover leaf 82861562632926 splits3 41430781340569 36418 && (cover leaf 82861562632926 splits3 41430781347381 36418 && (cover leaf 82861562632926 splits3 41430781324587 36418 && (cover leaf 82861562632926 splits3 41430781351835 36418 && (cover leaf 82861562632926 splits3 41430781333495 36418 && (cover leaf 82861562632926 splits3 41430781333233 36418 && (cover leaf 82861562632926 splits3 41430781317251 36418 && (cover leaf 82861562632926 splits3 41430781316989 36418 && (cover leaf 82861562632926 splits3 41430781325897 36418 && (cover leaf 82861562632926 splits3 41430781332709 36418 && (cover leaf 82861562632926 splits3 41430781339521 36418 && (cover leaf 82861562632926 splits3 41430781316727 36418 && (cover leaf 82861562632926 splits3 41430781337163 36418 && (cover leaf 82861562632926 splits3 41430781343713 36418 && (cover leaf 82861562632926 splits3 41430781325373 36418 && (cover leaf 82861562632926 splits3 41430781329827 36418 && (cover leaf 82861562632926 splits3 41430781336639 36418 && (cover leaf 82861562632926 splits3 41430781343451 36418 && (cover leaf 82861562632926 splits3 41430781338735 36418 && (cover leaf 82861562632926 splits3 41430781329565 36418 && (cover leaf 82861562632926 splits3 41430781320395 36418 && (cover leaf 82861562632926 splits3 41430781318037 36418 && (cover leaf 82861562632926 splits3 41430781331661 36418 && (cover leaf 82861562632926 splits3 41430781345285 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard237, shard238, shard239, shard240, shard241, shard242, shard243, shard244, shard245, shard246, shard247, shard248, shard249, shard250, shard251, shard252, shard253, shard254, shard255, shard256, shard257, shard258, shard259, shard260, shard261⟩
#print axioms coverFrom114Prefix9
end Sieve
