import CertificateFrom114Data
namespace Sieve
open Sieve.CertificateData114
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false

private theorem shard315 : cover leaf 82861562632926 splits3 41430781347657 36418 := by decide +kernel
private theorem shard316 : cover leaf 82861562632926 splits3 41430781318051 36418 := by decide +kernel
private theorem shard317 : cover leaf 82861562632926 splits3 41430781324863 36418 := by decide +kernel
private theorem shard318 : cover leaf 82861562632926 splits3 41430781338487 36418 := by decide +kernel
private theorem shard319 : cover leaf 82861562632926 splits3 41430781329317 36418 := by decide +kernel
private theorem shard320 : cover leaf 82861562632926 splits3 41430781347395 36418 := by decide +kernel
private theorem shard321 : cover leaf 82861562632926 splits3 41430781347133 36418 := by decide +kernel
private theorem shard322 : cover leaf 82861562632926 splits3 41430781331151 36418 := by decide +kernel
private theorem shard323 : cover leaf 82861562632926 splits3 41430781330889 36418 := by decide +kernel
private theorem shard324 : cover leaf 82861562632926 splits3 41430781339797 36418 := by decide +kernel
private theorem shard325 : cover leaf 82861562632926 splits3 41430781346609 36418 := by decide +kernel
private theorem shard326 : cover leaf 82861562632926 splits3 41430781317003 36418 := by decide +kernel
private theorem shard327 : cover leaf 82861562632926 splits3 41430781330627 36418 := by decide +kernel
private theorem shard328 : cover leaf 82861562632926 splits3 41430781351063 36418 := by decide +kernel
private theorem shard329 : cover leaf 82861562632926 splits3 41430781321195 36418 := by decide +kernel
private theorem shard330 : cover leaf 82861562632926 splits3 41430781339273 36418 := by decide +kernel
private theorem shard331 : cover leaf 82861562632926 splits3 41430781343727 36418 := by decide +kernel
private theorem shard332 : cover leaf 82861562632926 splits3 41430781350539 36418 := by decide +kernel
private theorem shard333 : cover leaf 82861562632926 splits3 41430781320933 36418 := by decide +kernel
private theorem shard334 : cover leaf 82861562632926 splits3 41430781352635 36418 := by decide +kernel
private theorem shard335 : cover leaf 82861562632926 splits3 41430781343465 36418 := by decide +kernel
private theorem shard336 : cover leaf 82861562632926 splits3 41430781334295 36418 := by decide +kernel
private theorem shard337 : cover leaf 82861562632926 splits3 41430781331937 36418 := by decide +kernel
private theorem shard338 : cover leaf 82861562632926 splits3 41430781345561 36418 := by decide +kernel
private theorem shard339 : cover leaf 82861562632926 splits3 41430781322767 36418 := by decide +kernel
theorem coverFrom114Prefix12 : cover leaf 82861562632926 splits2 41430781316479 262 := by
  apply cover_children
  change (cover leaf 82861562632926 splits3 41430781347657 36418 && (cover leaf 82861562632926 splits3 41430781318051 36418 && (cover leaf 82861562632926 splits3 41430781324863 36418 && (cover leaf 82861562632926 splits3 41430781338487 36418 && (cover leaf 82861562632926 splits3 41430781329317 36418 && (cover leaf 82861562632926 splits3 41430781347395 36418 && (cover leaf 82861562632926 splits3 41430781347133 36418 && (cover leaf 82861562632926 splits3 41430781331151 36418 && (cover leaf 82861562632926 splits3 41430781330889 36418 && (cover leaf 82861562632926 splits3 41430781339797 36418 && (cover leaf 82861562632926 splits3 41430781346609 36418 && (cover leaf 82861562632926 splits3 41430781317003 36418 && (cover leaf 82861562632926 splits3 41430781330627 36418 && (cover leaf 82861562632926 splits3 41430781351063 36418 && (cover leaf 82861562632926 splits3 41430781321195 36418 && (cover leaf 82861562632926 splits3 41430781339273 36418 && (cover leaf 82861562632926 splits3 41430781343727 36418 && (cover leaf 82861562632926 splits3 41430781350539 36418 && (cover leaf 82861562632926 splits3 41430781320933 36418 && (cover leaf 82861562632926 splits3 41430781352635 36418 && (cover leaf 82861562632926 splits3 41430781343465 36418 && (cover leaf 82861562632926 splits3 41430781334295 36418 && (cover leaf 82861562632926 splits3 41430781331937 36418 && (cover leaf 82861562632926 splits3 41430781345561 36418 && (cover leaf 82861562632926 splits3 41430781322767 36418 && true))))))))))))))))))))))))) = true
  simp only [Bool.and_eq_true, and_true]
  exact ⟨shard315, shard316, shard317, shard318, shard319, shard320, shard321, shard322, shard323, shard324, shard325, shard326, shard327, shard328, shard329, shard330, shard331, shard332, shard333, shard334, shard335, shard336, shard337, shard338, shard339⟩
#print axioms coverFrom114Prefix12
end Sieve
